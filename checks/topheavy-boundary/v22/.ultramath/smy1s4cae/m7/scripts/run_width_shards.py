#!/usr/bin/env python3
"""Deterministic resumable sharded driver for the width-bounded LP stage.

The 78,224 sharp-feasible rows are split into:
  chunk 00: rows [0, 42360)   (reconstructed by make_width_chunk00.py)
  chunk 01..05: rows from 42360 in steps of 8000.
Each pending chunk is processed by the unchanged accepted width_lp_ours.py
with --dir pointing at its own directory; outputs are validated (summary
counts, empty width_fail, key partition) before a .done marker is written.
A chunk with .done is skipped; partial outputs of an interrupted chunk are
removed before relaunch.  One chunk is processed at a time (single process).
"""
import argparse, hashlib, json, os, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
CELL = os.path.join(ROOT, 'cells', 'q6_L41')
WC = os.path.join(CELL, 'width_chunks')
INPUT = os.path.join(CELL, 'sharp_feasible_q6_L41.txt')
START = 42360
CHUNK_ROWS = 8000


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


def key_of_line(ln):
    t = tuple(map(int, ln.split()))
    assert len(t) == 20, len(t)
    a = tuple(t[1:6]); ps = tuple(t[6:10])
    p = (a[0] + 1,) + ps
    return (a, p, t[13], t[15], t[17])


def cert_key(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--budget', type=float, default=3000.0)
    args = ap.parse_args()
    lines = [ln.rstrip('\n') for ln in open(INPUT) if ln.strip()]
    n = len(lines)
    assert n == 78224, n
    keys = [key_of_line(ln) for ln in lines]
    assert len(set(keys)) == n
    ranges = [(0, START)]
    lo = START
    while lo < n:
        hi = min(n, lo + CHUNK_ROWS)
        ranges.append((lo, hi))
        lo = hi
    nch = len(ranges)
    os.makedirs(WC, exist_ok=True)
    manifest_path = os.path.join(WC, 'chunks_manifest.json')
    if not os.path.exists(manifest_path):
        manifest = {'source_rows': n, 'chunks': []}
        for c, (lo, hi) in enumerate(ranges):
            d = os.path.join(WC, f'chunk_{c:02d}')
            os.makedirs(d, exist_ok=True)
            ip = os.path.join(d, 'sharp_feasible_q6_L41.txt')
            with open(ip, 'w') as f:
                for ln in lines[lo:hi]:
                    f.write(ln + '\n')
            manifest['chunks'].append({'chunk': c, 'lo': lo, 'hi': hi,
                                       'rows': hi - lo, 'input_sha256': sha256(ip)})
        with open(manifest_path, 'w') as f:
            json.dump(manifest, f, indent=2)
    else:
        manifest = json.load(open(manifest_path))
        assert len(manifest['chunks']) == nch
        for c, (lo, hi) in enumerate(ranges):
            mc = manifest['chunks'][c]
            assert (mc['lo'], mc['hi']) == (lo, hi) and mc['rows'] == hi - lo
            d = os.path.join(WC, f'chunk_{c:02d}')
            os.makedirs(d, exist_ok=True)
            ip = os.path.join(d, 'sharp_feasible_q6_L41.txt')
            exp = mc['input_sha256']
            if not os.path.exists(ip) or sha256(ip) != exp:
                with open(ip, 'w') as f:
                    for ln in lines[lo:hi]:
                        f.write(ln + '\n')

    def done(c):
        return os.path.exists(os.path.join(WC, f'chunk_{c:02d}', f'chunk_{c:02d}.done'))

    def verify_chunk(c):
        lo, hi = ranges[c]
        d = os.path.join(WC, f'chunk_{c:02d}')
        summ = json.load(open(os.path.join(d, 'width_lp_summary.json')))
        got = summ['q6_L41']
        if got['rows'] != hi - lo or got['failed'] != 0:
            return f'summary mismatch {got}'
        if os.path.getsize(os.path.join(d, 'width_fail_q6_L41.txt')) != 0:
            return 'nonempty width_fail'
        feas = [ln for ln in open(os.path.join(d, 'width_feasible_q6_L41.txt')) if ln.strip()]
        if len(feas) != got['feasible']:
            return 'feasible count mismatch'
        import gzip
        nc = 0; ck = set(); fk = set()
        with gzip.open(os.path.join(d, 'width_farkas_q6_L41.jsonl.gz'), 'rt') as f:
            for ln in f:
                if not ln.strip():
                    continue
                rec = json.loads(ln)
                ck.add(cert_key(rec)); nc += 1
        if nc != got['certified'] or len(ck) != nc:
            return 'cert count mismatch'
        for ln in feas:
            fk.add(key_of_line(ln))
        if len(fk) != len(feas):
            return 'duplicate feasible key'
        if not fk.isdisjoint(ck):
            return 'overlap feasible/cert'
        expected = set(keys[lo:hi])
        if (fk | ck) != expected:
            return f'partition mismatch {len(fk|ck)} vs {len(expected)}'
        return None

    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    t0 = time.time()
    pending = [c for c in range(nch) if not done(c)]
    print(f'width chunks pending={len(pending)} of {nch}', flush=True)
    fail = 0; started = 0
    for c in pending:
        if time.time() - t0 >= args.budget:
            break
        d = os.path.join(WC, f'chunk_{c:02d}')
        for suf in ['width_feasible_q6_L41.txt', 'width_farkas_q6_L41.jsonl.gz',
                    'width_fail_q6_L41.txt', 'width_lp_summary.json']:
            p = os.path.join(d, suf)
            if os.path.exists(p):
                os.remove(p)
        print(f'W{c:02d} START rows={ranges[c][1]-ranges[c][0]}', flush=True)
        ts = time.time()
        logp = os.path.join(d, 'run.log')
        with open(logp, 'w') as lf:
            p = subprocess.Popen([sys.executable, os.path.join(HERE, 'width_lp_ours.py'),
                                  '--dir', d], stdout=lf, stderr=subprocess.STDOUT, env=env)
            rc = p.wait()
        if rc != 0:
            print(f'W{c:02d} FAIL rc={rc} wall={time.time()-ts:.1f}s', flush=True)
            fail += 1
            continue
        err = verify_chunk(c)
        if err:
            print(f'W{c:02d} VERIFY_FAIL {err}', flush=True)
            fail += 1
            continue
        with open(os.path.join(d, f'chunk_{c:02d}.done'), 'w') as f:
            f.write('DONE\n')
        summ = json.load(open(os.path.join(d, 'width_lp_summary.json')))['q6_L41']
        print(f'W{c:02d} OK feasible={summ["feasible"]} certified={summ["certified"]} '
              f'wall={time.time()-ts:.1f}s', flush=True)
        started += 1
    left = len([c for c in range(nch) if not done(c)])
    print(f'WIDTH_DRIVER_DONE started={started} pending_left={left} fail={fail} '
          f'wall={time.time()-t0:.1f}', flush=True)
    return 1 if fail else 0


if __name__ == '__main__':
    sys.exit(main())
