#!/usr/bin/env python3
"""Deterministic resumable driver for sharded sharpened-window filtering.

Splits the LP-survivor row list into contiguous chunks (fixed chunk size),
runs the unchanged accepted sharp_filter_ours.py generator on each chunk,
and records a .done marker per chunk.  A chunk with .done is skipped; partial
outputs of an interrupted chunk are removed before relaunch.  At most --jobs
generators run concurrently (one thread each), and no new chunk starts after
--budget seconds so the foreground call can exit cleanly.
"""
import argparse, hashlib, os, subprocess, sys, time

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
    ap.add_argument('--q', type=int, default=6)
    ap.add_argument('--L', type=int, default=41)
    ap.add_argument('--chunk-rows', type=int, default=12000)
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--budget', type=float, default=2400.0)
    ap.add_argument('--force', action='store_true')
    args = ap.parse_args()
    root = args.root
    q, L = args.q, args.L
    cell = os.path.join(root, 'cells', f'q{q}_L{L}')
    work = os.path.join(cell, 'sharp_chunks')
    os.makedirs(work, exist_ok=True)
    lp_file = os.path.join(cell, f'sigs_q{q}_L{L}_lp_surv.txt')
    manifest = os.path.join(work, 'chunks_manifest.txt')
    rows = []
    with open(lp_file) as f:
        for ln in f:
            if ln.strip():
                rows.append(ln if ln.endswith('\n') else ln + '\n')
    n = len(rows)
    nch = (n + args.chunk_rows - 1) // args.chunk_rows
    if not os.path.exists(manifest):
        with open(manifest, 'w') as mf:
            mf.write(f'q={q} L={L} source_rows={n} chunk_rows={args.chunk_rows} nchunks={nch}\n')
            for c in range(nch):
                lo = c * args.chunk_rows
                hi = min(n, (c + 1) * args.chunk_rows)
                p = os.path.join(work, f'chunk_{c:02d}.txt')
                with open(p, 'w') as cf:
                    cf.writelines(rows[lo:hi])
                mf.write(f'chunk {c:02d} lo={lo} hi={hi} rows={hi-lo} sha256={sha256(p)}\n')
    else:
        lines = [ln.strip() for ln in open(manifest) if ln.startswith('chunk ')]
        if len(lines) != nch:
            raise SystemExit(f'manifest chunk count mismatch: {len(lines)} vs {nch}')
        for c in range(nch):
            lo = c * args.chunk_rows; hi = min(n, (c + 1) * args.chunk_rows)
            p = os.path.join(work, f'chunk_{c:02d}.txt')
            exp = lines[c].split('sha256=')[1]
            if not os.path.exists(p) or sha256(p) != exp:
                with open(p, 'w') as cf:
                    cf.writelines(rows[lo:hi])
    def done(c):
        return (not args.force) and os.path.exists(os.path.join(work, f'chunk_{c:02d}.done'))
    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    script = os.path.join(root, 'scripts', 'sharp_filter_ours.py')
    t0 = time.time()
    pending = [c for c in range(nch) if not done(c)]
    print(f'sharp chunks pending={len(pending)} of {nch} source_rows={n}', flush=True)
    running = []
    idx = 0; fail = 0; started = 0
    def launch(c):
        inp = os.path.join(work, f'chunk_{c:02d}.txt')
        prefix = f'chunk_{c:02d}'
        logp = os.path.join(work, f'chunk_{c:02d}.log')
        logf = open(logp, 'w')
        p = subprocess.Popen([sys.executable, script, str(q), inp, prefix],
                             stdout=logf, stderr=subprocess.STDOUT, env=env)
        return (c, p, logf, time.time())
    def finish(item):
        c, p, logf, ts = item
        rc = p.wait(); logf.close()
        if rc == 0:
            with open(os.path.join(work, f'chunk_{c:02d}.done'), 'w') as f:
                f.write('DONE\n')
            print(f'C{c:02d} OK wall={time.time()-ts:.1f}s', flush=True)
            return True
        print(f'C{c:02d} FAIL rc={rc} wall={time.time()-ts:.1f}s', flush=True)
        return False
    while idx < len(pending) or running:
        while (idx < len(pending) and len(running) < args.jobs
               and time.time() - t0 < args.budget):
            c = pending[idx]; idx += 1
            for suf in [f'chunk_{c:02d}_sharp_feasible.txt',
                        f'chunk_{c:02d}_sharp_farkas.jsonl.gz']:
                pth = os.path.join(work, suf)
                if os.path.exists(pth):
                    os.remove(pth)
            print(f'C{c:02d} START', flush=True)
            running.append(launch(c)); started += 1
        if not running:
            break
        while True:
            for it in running:
                if it[1].poll() is not None:
                    running.remove(it)
                    if not finish(it): fail += 1
                    break
            else:
                time.sleep(1.0); continue
            break
    left = len([c for c in range(nch) if not done(c)])
    print(f'SHARP_DRIVER_DONE started={started} pending_left={left} fail={fail} wall={time.time()-t0:.1f}', flush=True)
    return 1 if fail else 0

if __name__ == '__main__':
    sys.exit(main())
