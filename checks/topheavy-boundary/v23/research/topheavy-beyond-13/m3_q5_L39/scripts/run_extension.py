#!/usr/bin/env python3
"""Resumable bounded exact search extension for cell (q,|L|)=(5,39).

Reads the read-only prior package chunk inputs and baseline .out files, runs
the pinned exact search_v7 engine on residual chunks in ascending chunk-id
order with at most WORKERS parallel processes, and writes completed outputs
atomically into THIS directory's search_extension/ (never into the prior
package).  Every completed .out is strict-parsed before atomic rename; a
chunk whose runtime exceeds --chunk-timeout is killed and left residual
(timeouts are logged; a chunk is skipped by later runs once its logged total
timeout reaches --max-total-timeout).

The combined exact wall (baseline + extension) is maintained incrementally
with exact integer arithmetic: only O(1) work plus the new chunk's short
canonical line per completion; canonical SHA-256 is updated incrementally in
chunk-id order.  extension_wall.json is rewritten after every completion;
combined_canonical_partial.txt every --flush-every completions and at exit.
Elapsed seconds are used only for the operational budget and logs, never in
a certificate or assertion.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

HERE = os.path.dirname(os.path.abspath(__file__))
MY = os.path.abspath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
import verify_d3 as vd

CH = vd.CH
EXT = vd.EXT
MANIFEST = {}
for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
    tok = ln.split(); i = int(tok[0]); vals = dict(x.split('=') for x in tok[1:])
    MANIFEST[i] = (int(vals['start']), int(vals['end']), int(vals['rows']), vals['sha256'])
NCH = len(MANIFEST)
TOTAL_ROWS = sum(v[2] for v in MANIFEST.values())
SEARCH = os.path.join(vd.PRIOR, 'scripts', 'search_v7')
OUT_RE = re.compile(r'^chunk_(\d+)\.out$')
DONE_PREFIX = re.compile(r'^DONE ')


def has_done_line(path):
    try:
        for line in open(path):
            if DONE_PREFIX.match(line):
                return True
    except OSError:
        return False
    return False


def scan_done_dir(d):
    out = {}
    if not os.path.isdir(d):
        return out
    for fn in os.listdir(d):
        m = OUT_RE.match(fn)
        if not m:
            continue
        i = int(m.group(1))
        if i in MANIFEST and fn == f'chunk_{i:04d}.out' and has_done_line(os.path.join(d, fn)):
            out[i] = os.path.join(d, fn)
    return out


def parse_done_dict(d, tag):
    out = {}
    for i, p in scan_done_dir(d).items():
        st, en, nr, h = MANIFEST[i]
        nodes, canon = vd.chunk_canonical_lines(p, st, nr, f'{tag} {i}')
        out[i] = (nodes, canon)
    return out


class WallTracker:
    """Incremental exact combined-wall tracker (baseline fixed, extension appends)."""
    def __init__(self, base_parsed, ext_parsed):
        assert not (set(base_parsed) & set(ext_parsed))
        self.base = base_parsed
        self.ext = ext_parsed
        ids = sorted(set(base_parsed) | set(ext_parsed))
        self.completed_chunks = len(ids)
        self.completed_rows = sum(MANIFEST[i][2] for i in ids)
        self.nodes = sum((base_parsed.get(i) or ext_parsed[i])[0] for i in ids)
        self.parts = [''.join((base_parsed.get(i) or ext_parsed[i])[1]) for i in ids]
        self.sha = hashlib.sha256()
        for part in self.parts:
            self.sha.update(part.encode())
        self.ext_ids = sorted(ext_parsed)
        self.ext_rows = sum(MANIFEST[i][2] for i in self.ext_ids)
        self.ext_nodes = sum(ext_parsed[i][0] for i in self.ext_ids)
        self.ext_ids_sha = hashlib.sha256()
        for i in self.ext_ids:
            self.ext_ids_sha.update(f'{i}\n'.encode())

    def _rebuild(self):
        ids = sorted(set(self.base) | set(self.ext))
        self.completed_chunks = len(ids)
        self.completed_rows = sum(MANIFEST[i][2] for i in ids)
        self.nodes = sum((self.base.get(i) or self.ext[i])[0] for i in ids)
        self.parts = [''.join((self.base.get(i) or self.ext[i])[1]) for i in ids]
        self.sha = hashlib.sha256()
        for part in self.parts:
            self.sha.update(part.encode())
        self.ext_ids = sorted(self.ext)
        self.ext_rows = sum(MANIFEST[i][2] for i in self.ext_ids)
        self.ext_nodes = sum(self.ext[i][0] for i in self.ext_ids)
        self.ext_ids_sha = hashlib.sha256()
        for i in self.ext_ids:
            self.ext_ids_sha.update(f'{i}\n'.encode())

    def append_ext_done(self, i, nodes, canon):
        assert i not in self.base and i not in self.ext
        if self.ext_ids and i < self.ext_ids[-1]:
            # rare out-of-order retry below an already completed extension chunk
            self.ext[i] = (nodes, canon)
            self._rebuild()
            return
        self.ext[i] = (nodes, canon)
        self.ext_ids.append(i)
        self.ext_rows += MANIFEST[i][2]
        self.ext_nodes += nodes
        part = ''.join(canon)
        self.parts.append(part)
        self.sha.update(part.encode())
        self.ext_ids_sha.update(f'{i}\n'.encode())
        self.completed_chunks += 1
        self.completed_rows += MANIFEST[i][2]
        self.nodes += nodes

    def wall(self):
        return dict(extension_chunks=len(self.ext_ids), extension_rows=self.ext_rows,
                    extension_nodes=self.ext_nodes, total_chunks=NCH,
                    completed_chunks=self.completed_chunks,
                    completed_rows=self.completed_rows,
                    nodes=self.nodes, leaves=0, valid=0, found=0,
                    residual_chunks=NCH - self.completed_chunks,
                    residual_rows=TOTAL_ROWS - self.completed_rows,
                    canonical_partial_sha256=self.sha.hexdigest(),
                    total_width_feasible_rows=39212,
                    extension_chunk_ids_sha256=self.ext_ids_sha.hexdigest())

    def write_json(self):
        wall = self.wall()
        with open(os.path.join(EXT, 'extension_wall.json'), 'w') as f:
            json.dump(wall, f, indent=2, sort_keys=True)
        return wall

    def flush_canonical(self):
        with open(os.path.join(EXT, 'combined_canonical_partial.txt'), 'w') as f:
            f.write(''.join(self.parts))


def parse_done_summary(path):
    lines = open(path).read().splitlines()
    assert lines and lines[-1].startswith('DONE ')
    md = vd.DONE_RE.match(lines[-1])
    assert md is not None, lines[-1]
    return tuple(int(md.group(j)) for j in range(1, 6))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds', type=int, default=900,
                    help='stop launching new chunks after this many elapsed seconds (0=no limit)')
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--chunk-timeout', type=int, default=120,
                    help='kill a single chunk after this many seconds (0=none)')
    ap.add_argument('--max-total-timeout', type=int, default=600,
                    help='skip a chunk in later runs once its logged timeout total reaches this')
    ap.add_argument('--max-chunks', type=int, default=0, help='0=no limit')
    ap.add_argument('--flush-every', type=int, default=50)
    ap.add_argument('--dry-run', action='store_true')
    ap.add_argument('--reset-timeouts', action='store_true',
                    help='clear timeout totals before scheduling')
    args = ap.parse_args()
    if args.workers < 1 or args.workers > 2:
        raise SystemExit('workers must be 1 or 2')
    os.makedirs(EXT, exist_ok=True)
    timeouts_path = os.path.join(EXT, 'timeouts.json')
    if args.reset_timeouts and os.path.exists(timeouts_path):
        timeouts = {}
        with open(timeouts_path, 'w') as f:
            json.dump({}, f)
    else:
        timeouts = json.load(open(timeouts_path)) if os.path.exists(timeouts_path) else {}
    skipped = {int(i) for i, info in timeouts.items()
               if info.get('total_seconds', 0) >= args.max_total_timeout}
    baseline = scan_done_dir(CH)
    ext = scan_done_dir(EXT)
    for fn in list(os.listdir(EXT)):
        if '.out.tmp.' in fn:
            try: os.remove(os.path.join(EXT, fn))
            except OSError: pass
    done = set(baseline) | set(ext)
    candidates = [i for i in range(NCH) if i not in done and i not in skipped]
    log_path = os.path.join(EXT, 'run.log')
    logf = open(log_path, 'a')

    def log(msg):
        logf.write(msg + '\n')

    base_parsed = parse_done_dict(CH, 'baseline')
    ext_parsed = parse_done_dict(EXT, 'ext')
    tracker = WallTracker(base_parsed, ext_parsed)
    wall0 = tracker.write_json()
    tracker.flush_canonical()
    log(f'# run_extension start baseline={len(baseline)} ext={len(ext)} candidates={len(candidates)} '
        f'workers={args.workers} seconds={args.seconds} chunk_timeout={args.chunk_timeout}')
    print(f'START baseline={len(baseline)} ext={len(ext)} candidates={len(candidates)} '
          f'wall={wall0["completed_chunks"]}/{NCH} rows={wall0["completed_rows"]} nodes={wall0["nodes"]}')
    if args.dry_run:
        print('NEXT', candidates[:20])
        return 0

    t0 = time.monotonic()
    deadline = t0 + args.seconds if args.seconds > 0 else None

    def run_chunk(i):
        st, en, nr, h = MANIFEST[i]
        txt = os.path.join(CH, f'chunk_{i:04d}.txt')
        out = os.path.join(EXT, f'chunk_{i:04d}.out')
        tmp = os.path.join(EXT, f'chunk_{i:04d}.out.tmp.{os.getpid()}')
        if os.path.exists(out):
            return ('skip', i, None, 0)
        env = os.environ.copy()
        env['OMP_NUM_THREADS'] = '1'
        t_start = time.monotonic()
        try:
            with open(tmp, 'wb') as fo:
                p = subprocess.run([SEARCH, '5', txt], stdout=fo, stderr=subprocess.PIPE,
                                   env=env, timeout=(args.chunk_timeout if args.chunk_timeout > 0 else None))
            el = int(time.monotonic() - t_start)
            if p.returncode != 0:
                try: os.remove(tmp)
                except OSError: pass
                return ('error', i, p.stderr.decode()[-200:], el)
            try:
                nodes, canon = vd.chunk_canonical_lines(tmp, st, nr, f'run ext {i}')
                assert len(canon) == nr
            except Exception as e:
                bad = tmp + '.bad'
                try: os.replace(tmp, bad)
                except OSError: pass
                return ('bad', i, str(e), el)
            os.replace(tmp, out)
            summary = parse_done_summary(out)
            return ('done', i, (summary, nodes, canon), el)
        except subprocess.TimeoutExpired:
            el = int(time.monotonic() - t_start)
            try: os.remove(tmp)
            except OSError: pass
            return ('timeout', i, None, el)

    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        running = {}
        cand_idx = 0
        launched = 0
        stop_launch = False
        launch_seq = []
        status = {}  # id -> ('done',(summary,nodes,canon)) | ('timeout',..)|...
        apply_idx = 0
        done_since_flush = 0
        n_done_run = n_timeout_run = n_error_run = 0
        while True:
            now = time.monotonic()
            while (not stop_launch and len(running) < args.workers and cand_idx < len(candidates)
                   and (args.max_chunks == 0 or launched < args.max_chunks)):
                if deadline is not None and now >= deadline:
                    stop_launch = True; break
                i = candidates[cand_idx]; cand_idx += 1
                fut = ex.submit(run_chunk, i)
                running[fut] = i
                launch_seq.append(i)
                status[i] = ('running', None)
                launched += 1
                log(f'LAUNCH chunk {i} at elapsed_int={int(now - t0)}s')
            if not running:
                break
            done_set, _ = wait(list(running), return_when=FIRST_COMPLETED)
            for fut in done_set:
                i = running.pop(fut)
                stt, cid, info, el = fut.result()
                assert cid == i
                if stt == 'done':
                    status[i] = ('done', info)
                    n_done_run += 1
                    summary = info[0]
                    log(f'DONE chunk {i} summary={summary} elapsed={el}s')
                elif stt == 'timeout':
                    status[i] = ('timeout', None)
                    n_timeout_run += 1
                    rec = timeouts.get(str(i), dict(attempts=0, total_seconds=0))
                    rec['attempts'] += 1
                    rec['total_seconds'] += el
                    timeouts[str(i)] = rec
                    with open(timeouts_path, 'w') as f:
                        json.dump(timeouts, f, indent=2, sort_keys=True)
                    log(f'TIMEOUT chunk {i} elapsed={el}s total_timeout={rec["total_seconds"]}')
                    print(f'TIMEOUT chunk {i} elapsed={el}s total={rec["total_seconds"]}s', flush=True)
                elif stt == 'skip':
                    status[i] = ('skip', None)
                    log(f'SKIP chunk {i} already present')
                else:
                    status[i] = ('error', info)
                    n_error_run += 1
                    log(f'ERROR chunk {i} status={stt} info={info} elapsed={el}s')
                    print(f'ERROR chunk {i} status={stt} info={info}', flush=True)
            # apply resolved completions in ascending launch order
            applied_any = False
            while apply_idx < len(launch_seq):
                i = launch_seq[apply_idx]
                stt, info = status[i]
                if stt == 'running':
                    break
                if stt == 'done':
                    summary, nodes, canon = info
                    tracker.append_ext_done(i, nodes, canon)
                    applied_any = True
                    done_since_flush += 1
                apply_idx += 1
            if applied_any:
                wall = tracker.write_json()
                if done_since_flush >= args.flush_every:
                    tracker.flush_canonical()
                    done_since_flush = 0
                if tracker.completed_chunks % 100 == 0 or args.max_chunks:
                    print(f'WALL completed={wall["completed_chunks"]}/{NCH} '
                          f'rows={wall["completed_rows"]} nodes={wall["nodes"]} '
                          f'residual_chunks={wall["residual_chunks"]} '
                          f'sha={wall["canonical_partial_sha256"]}', flush=True)
            if deadline is not None and time.monotonic() >= deadline:
                stop_launch = True
            if cand_idx >= len(candidates):
                stop_launch = True
    wall = tracker.write_json()
    tracker.flush_canonical()
    log(f'# run_extension end elapsed_int={int(time.monotonic()-t0)}s done_run={n_done_run} '
        f'timeout_run={n_timeout_run} error_run={n_error_run} wall={wall}')
    print(f'RUN_SUMMARY done={n_done_run} timeout={n_timeout_run} error={n_error_run}')
    print('FINAL_WALL ' + ' '.join(f'{k}={wall[k]}' for k in
          ('completed_chunks', 'completed_rows', 'nodes', 'residual_chunks', 'residual_rows',
           'canonical_partial_sha256', 'extension_chunks', 'extension_rows', 'extension_nodes',
           'extension_chunk_ids_sha256')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
