#!/usr/bin/env python3
"""Deterministic resumable sharded driver for the width-bounded LP stage
on cell (q,L)=(6,42).

Splits cells/q6_L42/sharp_feasible_q6_L42.txt into contiguous chunks of
--chunk-rows rows, runs the unchanged accepted width_lp_ours.py (with
--cells 6:42 --dir <chunkdir>) on each chunk, validates the chunk's exact
partition (summary counts, empty width_fail, feasible/cert key partition)
before writing a .done marker.  A chunk with .done is skipped; partial
outputs of an interrupted chunk are removed before relaunch.  At most
--jobs generators run concurrently (one thread each), and no new chunk
starts after --budget seconds so the foreground call exits cleanly.
"""
import argparse, gzip, hashlib, json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DEFAULT = os.path.abspath(os.path.join(HERE, '..'))


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def parse_line(line):
    t = tuple(map(int, line.split()))
    assert len(t) == 20, len(t)
    a = t[1:6]
    ps = t[6:10]
    p = (a[0] + 1,) + ps
    return (a, p, t[13], t[15], t[17])


def cert_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=ROOT_DEFAULT)
    ap.add_argument('--q', type=int, default=6)
    ap.add_argument('--L', type=int, default=42)
    ap.add_argument('--chunk-rows', type=int, default=8000)
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--budget', type=float, default=2400.0)
    ap.add_argument('--force', action='store_true')
    args = ap.parse_args()
    q, L = args.q, args.L
    root = args.root
    cell = os.path.join(root, 'cells', f'q{q}_L{L}')
    wc = os.path.join(cell, 'width_chunks')
    input_path = os.path.join(cell, f'sharp_feasible_q{q}_L{L}.txt')
    lines = [ln.rstrip('\n') for ln in open(input_path) if ln.strip()]
    n = len(lines)
    keys = [parse_line(ln) for ln in lines]
    assert len(set(keys)) == n
    ranges = []
    lo = 0
    while lo < n:
        hi = min(n, lo + args.chunk_rows)
        ranges.append((lo, hi))
        lo = hi
    nch = len(ranges)
    os.makedirs(wc, exist_ok=True)
    manifest_path = os.path.join(wc, 'chunks_manifest.json')
    if not os.path.exists(manifest_path):
        manifest = {'q': q, 'L': L, 'source_rows': n,
                    'chunk_rows': args.chunk_rows, 'chunks': []}
        for c, (lo, hi) in enumerate(ranges):
            d = os.path.join(wc, f'chunk_{c:02d}')
            os.makedirs(d, exist_ok=True)
            ip = os.path.join(d, f'sharp_feasible_q{q}_L{L}.txt')
            with open(ip, 'w') as f:
                for ln in lines[lo:hi]:
                    f.write(ln + '\n')
            manifest['chunks'].append({'chunk': c, 'lo': lo, 'hi': hi,
                                       'rows': hi - lo,
                                       'input_sha256': sha256(ip)})
        with open(manifest_path, 'w') as f:
            json.dump(manifest, f, indent=2)
    else:
        manifest = json.load(open(manifest_path))
        assert len(manifest['chunks']) == nch
        assert manifest['source_rows'] == n
        for c, (lo, hi) in enumerate(ranges):
            mc = manifest['chunks'][c]
            assert (mc['lo'], mc['hi']) == (lo, hi) and mc['rows'] == hi - lo
            d = os.path.join(wc, f'chunk_{c:02d}')
            os.makedirs(d, exist_ok=True)
            ip = os.path.join(d, f'sharp_feasible_q{q}_L{L}.txt')
            if not os.path.exists(ip) or sha256(ip) != mc['input_sha256']:
                with open(ip, 'w') as f:
                    for ln in lines[lo:hi]:
                        f.write(ln + '\n')

    def done(c):
        return (not args.force) and os.path.exists(
            os.path.join(wc, f'chunk_{c:02d}', f'chunk_{c:02d}.done'))

    def verify_chunk(c):
        lo, hi = ranges[c]
        d = os.path.join(wc, f'chunk_{c:02d}')
        summ = json.load(open(os.path.join(d, 'width_lp_summary.json')))
        got = summ[f'q{q}_L{L}']
        if got['rows'] != hi - lo or got['failed'] != 0:
            return f'summary mismatch {got}'
        if os.path.getsize(os.path.join(d, f'width_fail_q{q}_L{L}.txt')) != 0:
            return 'nonempty width_fail'
        feas = [ln for ln in open(os.path.join(d, f'width_feasible_q{q}_L{L}.txt'))
                if ln.strip()]
        if len(feas) != got['feasible']:
            return 'feasible count mismatch'
        nc = 0
        ck = set()
        with gzip.open(os.path.join(d, f'width_farkas_q{q}_L{L}.jsonl.gz'), 'rt') as f:
            for ln in f:
                if not ln.strip():
                    continue
                rec = json.loads(ln)
                ck.add(cert_key(rec))
                nc += 1
        if nc != got['certified'] or len(ck) != nc:
            return 'cert count mismatch'
        fk = set()
        for ln in feas:
            fk.add(parse_line(ln))
        if len(fk) != len(feas):
            return 'duplicate feasible key'
        if not fk.isdisjoint(ck):
            return 'overlap feasible/cert'
        expected = set(keys[lo:hi])
        if (fk | ck) != expected:
            return f'partition mismatch {len(fk | ck)} vs {len(expected)}'
        return None

    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    t0 = time.time()
    pending = [c for c in range(nch) if not done(c)]
    print(f'width chunks pending={len(pending)} of {nch} source_rows={n}', flush=True)
    running = []
    idx = 0
    fail = 0
    started = 0

    def launch(c):
        d = os.path.join(wc, f'chunk_{c:02d}')
        logp = os.path.join(d, 'run.log')
        logf = open(logp, 'w')
        p = subprocess.Popen([sys.executable, os.path.join(HERE, 'width_lp_ours.py'),
                              '--cells', f'{q}:{L}', '--dir', d],
                             stdout=logf, stderr=subprocess.STDOUT, env=env)
        return (c, p, logf, time.time())

    def finish(item):
        c, p, logf, ts = item
        rc = p.wait()
        logf.close()
        if rc != 0:
            print(f'W{c:02d} FAIL rc={rc} wall={time.time()-ts:.1f}s', flush=True)
            return False
        err = verify_chunk(c)
        if err:
            print(f'W{c:02d} VERIFY_FAIL {err}', flush=True)
            return False
        with open(os.path.join(wc, f'chunk_{c:02d}', f'chunk_{c:02d}.done'), 'w') as f:
            f.write('DONE\n')
        summ = json.load(open(os.path.join(wc, f'chunk_{c:02d}',
                                           'width_lp_summary.json')))[f'q{q}_L{L}']
        print(f'W{c:02d} OK rows={summ["rows"]} feasible={summ["feasible"]} '
              f'certified={summ["certified"]} wall={time.time()-ts:.1f}s', flush=True)
        return True

    while idx < len(pending) or running:
        while (idx < len(pending) and len(running) < args.jobs
               and time.time() - t0 < args.budget):
            c = pending[idx]
            idx += 1
            d = os.path.join(wc, f'chunk_{c:02d}')
            for suf in [f'width_feasible_q{q}_L{L}.txt',
                        f'width_farkas_q{q}_L{L}.jsonl.gz',
                        f'width_fail_q{q}_L{L}.txt', 'width_lp_summary.json']:
                p = os.path.join(d, suf)
                if os.path.exists(p):
                    os.remove(p)
            print(f'W{c:02d} START rows={ranges[c][1]-ranges[c][0]}', flush=True)
            running.append(launch(c))
            started += 1
        if not running:
            break
        while True:
            for it in running:
                if it[1].poll() is not None:
                    running.remove(it)
                    if not finish(it):
                        fail += 1
                    break
            else:
                time.sleep(1.0)
                continue
            break
    left = len([c for c in range(nch) if not done(c)])
    print(f'WIDTH_DRIVER_DONE started={started} pending_left={left} fail={fail} '
          f'wall={time.time()-t0:.1f}', flush=True)
    return 1 if fail else 0


if __name__ == '__main__':
    sys.exit(main())
