#!/usr/bin/env python3
"""Fine-grained deterministic resumable runner for the (q=7, L=42) search.

Canonical macro shard i (50,000 rows) is partitioned deterministically into
500-row subchunks k.  Each row is independent in the level-freezing DFS, so
node counts add exactly over any deterministic row partition.

Main journal: one line per completed 500-row subchunk:
  SUB sNNN_KKK rows=500 nodes=<n> leaves=0 valid=0 found=0 [t=..s]
If a subchunk times out, it is split deterministically into <=50-row pieces
(and on further timeout <=10-row, then single rows); completed pieces are
recorded in the split journal:
  SPLIT sNNN_LO_HI rows=<hi-lo> nodes=<n> leaves=0 valid=0 found=0 [t=..s]
When all pieces of a 500-row subchunk are complete, its exact integer node
sum is appended to the main journal as a SUB line.  When all 100 subchunks
of a macro shard are complete, the canonical macro log search_sNNN.out is
written atomically with the exact summed DONE line.

One search_pruned process runs at a time (OMP_NUM_THREADS=1).  Both
journals are append-only with single os.write per line; a trailing partial
line is truncated on restart.  All counts are exact Python integers.
"""
import argparse, os, re, subprocess, sys, time

DONE_RE = re.compile(
    r"^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: time=.*)?$")
SUB_RE = re.compile(
    r"^SUB s(\d+)_(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: t=.*)?$")
SPLIT_RE = re.compile(
    r"^SPLIT s(\d+)_(\d+)_(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)(?: t=.*)?$")

def parse_done(text):
    ms = []
    for line in text.splitlines():
        m = DONE_RE.match(line.strip())
        if m:
            ms.append(tuple(map(int, m.groups())))
    return ms

def truncate_tail(path):
    if not os.path.exists(path):
        return
    raw = open(path, "rb").read()
    if raw and not raw.endswith(b"\n"):
        cut = raw.rfind(b"\n")
        raw = raw[:cut + 1] if cut >= 0 else b""
        with open(path, "wb") as f:
            f.write(raw)

def load_main(path):
    done = {}
    if os.path.exists(path):
        for line in open(path).read().splitlines():
            m = SUB_RE.match(line.strip())
            if not m:
                raise RuntimeError("bad main journal line: " + line[:120])
            i, k, rows, nodes, leaves, valid, found = map(int, m.groups())
            if leaves or valid or found:
                raise RuntimeError("nonzero result in main journal: " + line)
            key = (i, k)
            if key in done and done[key] != (rows, nodes):
                raise RuntimeError(f"conflicting main journal entry {key}")
            done[key] = (rows, nodes)
    return done

def load_split(path):
    done = {}
    if os.path.exists(path):
        for line in open(path).read().splitlines():
            m = SPLIT_RE.match(line.strip())
            if not m:
                raise RuntimeError("bad split journal line: " + line[:120])
            i, lo, hi, rows, nodes, leaves, valid, found = map(int, m.groups())
            if leaves or valid or found:
                raise RuntimeError("nonzero result in split journal: " + line)
            if rows != hi - lo:
                raise RuntimeError(f"split row mismatch {i}_{lo}_{hi}: {rows}")
            key = (i, lo, hi)
            if key in done and done[key] != (rows, nodes):
                raise RuntimeError(f"conflicting split entry {key}")
            done[key] = (rows, nodes)
    return done

def append_line(fd, line):
    os.write(fd, line.encode())

def coverage(split_done, i, start, end):
    """Return (complete, nodes) if [start,end) is exactly covered by disjoint
    completed split intervals; else (False, 0)."""
    ints = []
    for (ii, lo, hi), (rows, nodes) in split_done.items():
        if ii == i and lo >= start and hi <= end:
            ints.append((lo, hi, nodes))
    ints.sort()
    cur = start
    tot = 0
    for lo, hi, nodes in ints:
        if lo != cur:
            if lo < cur:
                raise RuntimeError(f"overlapping split intervals for s{i:03d}")
            return False, 0
        cur = hi
        tot += nodes
    if cur == end:
        return True, tot
    return False, 0

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shards", required=True)
    ap.add_argument("--logs", required=True)
    ap.add_argument("--bin", required=True)
    ap.add_argument("--journal", required=True)
    ap.add_argument("--split-journal", required=True)
    ap.add_argument("--tmpdir", required=True)
    ap.add_argument("--q", type=int, default=7)
    ap.add_argument("--macro-start", type=int, default=90)
    ap.add_argument("--macro-end", type=int, default=197)
    ap.add_argument("--subrows", type=int, default=500)
    ap.add_argument("--budget-s", type=float, default=1000.0)
    ap.add_argument("--chunk-timeout", type=float, default=450.0)
    ap.add_argument("--force-split", default="", help="comma list like s090_042")
    ap.add_argument("--heavy-file", default="", help="append-only file of timed-out intervals")
    ap.add_argument("--current-file", default="")
    a = ap.parse_args()
    t0 = time.time()
    os.makedirs(a.logs, exist_ok=True)
    os.makedirs(a.tmpdir, exist_ok=True)
    os.makedirs(os.path.dirname(a.journal), exist_ok=True)
    os.makedirs(os.path.dirname(a.split_journal), exist_ok=True)
    truncate_tail(a.journal)
    truncate_tail(a.split_journal)
    main_done = load_main(a.journal)
    split_done = load_split(a.split_journal)
    force = set(x.strip() for x in re.split(r"[\s,]+", a.force_split) if x.strip())
    heavy_set = set()
    heavy_path = a.heavy_file
    if heavy_path and os.path.exists(heavy_path):
        truncate_tail(heavy_path)
        for line in open(heavy_path).read().splitlines():
            line = line.strip()
            if line:
                heavy_set.add(line)
    fd_heavy = None
    if heavy_path:
        os.makedirs(os.path.dirname(heavy_path), exist_ok=True)
        fd_heavy = os.open(heavy_path, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
    print(f"RESUME_SUB_START main={len(main_done)} split={len(split_done)} "
          f"budget={a.budget_s}s subrows={a.subrows} chunk_timeout={a.chunk_timeout}s", flush=True)
    fd_main = os.open(a.journal, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
    fd_split = os.open(a.split_journal, os.O_WRONLY | os.O_CREAT | os.O_APPEND, 0o644)
    stats = dict(ran=0, timeouts=0, nodes=0, rows=0)

    def out_of_budget():
        return time.time() - t0 >= a.budget_s

    def run_slice(lines, i, lo, hi, timeout):
        slen = hi - lo
        tmp = os.path.join(a.tmpdir, "sub_input.txt")
        with open(tmp, "wb") as f:
            f.writelines(lines[lo:hi])
        if a.current_file:
            with open(a.current_file, "w") as f:
                f.write(f"s{i:03d}_{lo}_{hi} start={time.time():.3f} rows={slen}\n")
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = "1"
        ts = time.time()
        try:
            r = subprocess.run([a.bin, str(a.q), tmp], capture_output=True, text=True,
                               env=env, timeout=timeout)
        except subprocess.TimeoutExpired:
            stats["timeouts"] += 1
            print(f"TIMEOUT s{i:03d}_{lo}_{hi} rows={slen} limit={timeout:.0f}s", flush=True)
            return None, time.time() - ts
        dt = time.time() - ts
        if r.returncode != 0:
            print(f"SUB_FAIL s{i:03d}_{lo}_{hi} rc={r.returncode} {r.stderr[-200:]}", flush=True)
            raise RuntimeError("search binary failed")
        ms = parse_done(r.stdout)
        if len(ms) != 1:
            print(f"SUB_BAD_OUTPUT s{i:03d}_{lo}_{hi}: {r.stdout[-200:]}", flush=True)
            raise RuntimeError("bad search output")
        q, rows, nodes, leaves, valid, found = ms[0]
        if q != a.q or rows != slen:
            print(f"SUB_BAD_QR s{i:03d}_{lo}_{hi}: {ms[0]} slen={slen}", flush=True)
            raise RuntimeError("bad row count")
        if leaves or valid or found:
            print(f"SUB_NONZERO s{i:03d}_{lo}_{hi}: {ms[0]}", flush=True)
            append_line(fd_split, f"SPLIT s{i:03d}_{lo}_{hi} rows={rows} nodes={nodes} leaves={leaves} valid={valid} found={found} t={dt:.2f}s\n")
            split_done[(i, lo, hi)] = (rows, nodes)
            raise RuntimeError("nonzero search result")
        return (rows, nodes), dt

    def missing_gaps(i, start, end):
        ints = []
        for (ii, lo, hi) in split_done:
            if ii == i and lo >= start and hi <= end:
                ints.append((lo, hi))
        ints.sort()
        gaps = []
        cur = start
        for lo, hi in ints:
            if lo > cur:
                gaps.append((cur, lo))
            cur = max(cur, hi)
        if cur < end:
            gaps.append((cur, end))
        return gaps

    def solve_interval(lines, i, lo, hi, piece_size, allow_split):
        """Solve [lo,hi). Queue-based adaptive splitting. Returns True if completed."""
        gaps = missing_gaps(i, lo, hi)
        if not gaps:
            return True
        # if some progress already exists and gaps are large, prefer <=50-row pieces
        if len(gaps) > 1 or gaps[0] != (lo, hi):
            queue = []
            for g_lo, g_hi in gaps:
                pos = g_lo
                while pos < g_hi:
                    nxt = min(g_hi, pos + 50)
                    queue.append((pos, nxt))
                    pos = nxt
        else:
            queue = [(lo, hi)]
        while queue:
            a_lo, a_hi = queue.pop(0)
            L = a_hi - a_lo
            # if already covered by completed split pieces, skip
            cov, _ = coverage(split_done, i, a_lo, a_hi)
            if cov:
                continue
            if (i, a_lo, a_hi) in split_done:
                continue
            if out_of_budget():
                print(f"CHUNK_STOP_BUDGET ran={stats['ran']} timeouts={stats['timeouts']} "
                      f"elapsed={time.time()-t0:.1f}s pending=s{i:03d}_{a_lo}_{a_hi}", flush=True)
                return False
            if L == a.subrows or L > 50:
                tout = a.chunk_timeout
            elif L > 10:
                tout = 180.0
            elif L > 1:
                tout = 90.0
            else:
                tout = a.chunk_timeout  # single row: allow the full chunk timeout
            hkey = f"{i}_{a_lo}_{a_hi}"
            if hkey in heavy_set:
                # previously timed out: split immediately without retrying parent
                if L == 1:
                    print(f"SINGLE_ROW_TIMEOUT_PERSISTED s{i:03d}_{a_lo} elapsed={time.time()-t0:.1f}s", flush=True)
                    return False
                if L > 50:
                    step = 50
                elif L > 10:
                    step = 10
                else:
                    step = 1
                n_parts = (L + step - 1) // step
                base = L // n_parts
                rem = L % n_parts
                pos = a_lo
                parts = []
                for j in range(n_parts):
                    sz = base + (1 if j < rem else 0)
                    parts.append((pos, pos + sz))
                    pos += sz
                queue = parts + queue
                continue
            res, dt = run_slice(lines, i, a_lo, a_hi, tout)
            if res is not None:
                rows, nodes = res
                append_line(fd_split, f"SPLIT s{i:03d}_{a_lo}_{a_hi} rows={rows} nodes={nodes} leaves=0 valid=0 found=0 t={dt:.2f}s\n")
                split_done[(i, a_lo, a_hi)] = (rows, nodes)
                stats["ran"] += 1
                stats["nodes"] += nodes
                stats["rows"] += rows
                continue
            # timeout: persist heavy marker and split
            if not allow_split:
                raise RuntimeError("timeout with splitting disabled")
            if L == 1:
                print(f"SINGLE_ROW_TIMEOUT s{i:03d}_{a_lo} elapsed={time.time()-t0:.1f}s", flush=True)
                return False
            if fd_heavy is not None:
                append_line(fd_heavy, hkey + "\n")
                heavy_set.add(hkey)
            if L == a.subrows:
                kk = a_lo // a.subrows
                key = f"s{i:03d}_{kk:03d}"
                if key not in force:
                    force.add(key)
                    with open(os.path.join(os.path.dirname(a.journal), "force_split.txt"), "a") as ff:
                        ff.write(key + "\n")
            if L > 50:
                step = 50
            elif L > 10:
                step = 10
            else:
                step = 1
            n_parts = (L + step - 1) // step
            # balanced split into n_parts contiguous intervals
            base = L // n_parts
            rem = L % n_parts
            pos = a_lo
            parts = []
            for j in range(n_parts):
                sz = base + (1 if j < rem else 0)
                parts.append((pos, pos + sz))
                pos += sz
            # process left-to-right: prepend reversed to queue
            queue = parts + queue
        return True

    for i in range(a.macro_start, a.macro_end + 1):
        shard_path = os.path.join(a.shards, f"s{i:03d}")
        macro_log = os.path.join(a.logs, f"search_s{i:03d}.out")
        lines = open(shard_path, "rb").readlines()
        exp_rows = len(lines)
        if os.path.exists(macro_log):
            ms = parse_done(open(macro_log).read())
            if len(ms) == 1 and ms[0][0] == a.q and ms[0][1] == exp_rows and ms[0][3:] == (0, 0, 0):
                continue
            raise RuntimeError(f"malformed existing macro log {macro_log}: {ms}")
        nsub = (exp_rows + a.subrows - 1) // a.subrows
        for k in range(nsub):
            start = k * a.subrows
            end = min(exp_rows, start + a.subrows)
            slen = end - start
            if (i, k) in main_done:
                r, n = main_done[(i, k)]
                if r != slen:
                    raise RuntimeError(f"main journal row mismatch ({i},{k}): {r} != {slen}")
                continue
            cov, cov_nodes = coverage(split_done, i, start, end)
            if cov:
                append_line(fd_main, f"SUB s{i:03d}_{k:03d} rows={slen} nodes={cov_nodes} leaves=0 valid=0 found=0\n")
                main_done[(i, k)] = (slen, cov_nodes)
                continue
            key = f"s{i:03d}_{k:03d}"
            if key in force:
                # solve in <=50-row pieces directly
                pre_hi = end
                pos = start
                while pos < pre_hi:
                    nxt = min(pre_hi, pos + 50)
                    ok = solve_interval(lines, i, pos, nxt, 50, True)
                    if not ok:
                        os.close(fd_main); os.close(fd_split)
                        if fd_heavy is not None: os.close(fd_heavy)
                        return 0
                    pos = nxt
            else:
                ok = solve_interval(lines, i, start, end, None, True)
                if not ok:
                    os.close(fd_main); os.close(fd_split)
                    if fd_heavy is not None: os.close(fd_heavy)
                    return 0
            cov, cov_nodes = coverage(split_done, i, start, end)
            if not cov:
                raise RuntimeError(f"internal: chunk {i}_{k} not covered after solve")
            append_line(fd_main, f"SUB s{i:03d}_{k:03d} rows={slen} nodes={cov_nodes} leaves=0 valid=0 found=0\n")
            main_done[(i, k)] = (slen, cov_nodes)
            pass
        # assemble macro log
        tot_rows = 0; tot_nodes = 0
        for k in range(nsub):
            if (i, k) not in main_done:
                tot_rows = -1
                break
            r, n = main_done[(i, k)]
            tot_rows += r; tot_nodes += n
        if tot_rows == exp_rows:
            tmpm = macro_log + f".tmp.{os.getpid()}"
            with open(tmpm, "w") as f:
                f.write(f"DONE q={a.q} rows={exp_rows} nodes={tot_nodes} leaves=0 valid=0 found=0\n")
            os.replace(tmpm, macro_log)
            print(f"MACRO_DONE s{i:03d} rows={exp_rows} nodes={tot_nodes} elapsed={time.time()-t0:.1f}s", flush=True)
    os.close(fd_main); os.close(fd_split)
    if fd_heavy is not None: os.close(fd_heavy)
    print(f"ALL_SUBCHUNKS_DONE ran={stats['ran']} timeouts={stats['timeouts']} "
          f"elapsed={time.time()-t0:.1f}s main={len(main_done)} split={len(split_done)}", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
