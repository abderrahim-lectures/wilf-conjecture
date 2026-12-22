#!/usr/bin/env python3
"""Independent exact verification of the q=10 base-relaxation certificates.

Rebuilds every LP model from scratch in independent_q10.py (no import of
q10_base), checks every dual vector in exact integer/rational arithmetic,
verifies exact coverage of all non-concentrated profiles p_1+...+p_8=n,
3<=n<=10, p_1>=1, and all 56 Farey cells, and checks the top-layer
propagation inequalities for n=3..9 (and reports n=10 failures).

Workers read and verify files independently (streaming; no large IPC).
"""
import sys, os, json, gzip, time, argparse, glob
from fractions import Fraction as F
from math import gcd
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import independent_q10 as I

CELLS = I.CELLINFO
STRMAP = {(str(c.lam), str(c.mu), int(c.op)): idx for idx, c in enumerate(CELLS)}
assert len(CELLS) == 56

def encode_profile(p):
    v = 0
    for x in p:
        v = v * 11 + x
    return v * 56

def file_spec(basename):
    if basename == 'base_n3_4.jsonl.gz': return [(3, 0, 1), (4, 0, 1)]
    if basename == 'base_n5_6.jsonl.gz': return [(5, 0, 1), (6, 0, 1)]
    if basename == 'base_n7.jsonl.gz': return [(7, 0, 1)]
    if basename == 'base_n8.jsonl.gz': return [(8, 0, 1)]
    if basename == 'base_n9_p0.jsonl.gz': return [(9, 0, 2)]
    if basename == 'base_n9_p1.jsonl.gz': return [(9, 1, 2)]
    for i in range(4):
        if basename == f'base_n10_p{i}.jsonl.gz': return [(10, i, 4)]
    raise AssertionError(('unknown cert file', basename))

def fast_dual(model, y):
    N = model['N']; D = 1
    ys = []
    for ri, num, den in y:
        num = int(num); den = int(den)
        if num > 0: raise AssertionError(('positive dual row', ri))
        ys.append((int(ri), num, den))
        D = D // gcd(D, den) * den
    acc = {}; dobj = 0
    for ri, num, den in ys:
        Y = num * (D // den)
        d, ub = model['rows'][ri]
        ubf = ub if isinstance(ub, int) else int(ub)
        dobj += Y * ubf
        for k, a in d.items():
            acc[k] = acc.get(k, 0) + Y * (a if isinstance(a, int) else int(a))
    cd = model['cden']; cnum = model['cnum']
    for k in range(N):
        if cd * acc.get(k, 0) > cnum[k] * D:
            raise AssertionError(('dual infeasible', k, acc.get(k, 0), D, cd, cnum[k]))
    lbn = model['const_num'] * D + model['const_den'] * dobj
    lbd = model['const_den'] * D
    return lbn, lbd

def verify_file(args):
    path, small = args
    basename = os.path.basename(path)
    t0 = time.time()
    expected = set()
    if small:
        specs = [(3, 0, 1), (4, 0, 1)]
        if basename not in ('base_n3_4.jsonl.gz',): return None
    else:
        specs = file_spec(basename)
    for n, pi, pk in specs:
        ps = I.profiles(n)
        for idx, p in enumerate(ps):
            if idx % pk != pi: continue
            if all(x == 0 for x in p[1:]): continue
            base = encode_profile(p)
            for ci in range(56):
                expected.add(base + ci)
    seen = set(); cnt = 0
    minlb = None; mininfo = None
    pern = {}
    with gzip.open(path, 'rt') as f:
        for line in f:
            if not line.strip(): continue
            r = json.loads(line)
            p = tuple(r['p']); n = sum(p)
            if n != r['n']: raise AssertionError(('n mismatch', p, r['n']))
            keycell = (r['lam'], r['mu'], int(r['op']))
            ci = STRMAP.get(keycell)
            if ci is None: raise AssertionError(('bad cell', keycell))
            key = encode_profile(p) + ci
            if key in seen: raise AssertionError(('duplicate', p, keycell))
            seen.add(key)
            cell = CELLS[ci]
            m = I.build_model(p, cell)
            lbn, lbd = fast_dual(m, r['y'])
            shift = I.Phi(n) - I.Bfun(n)
            if lbn + shift * lbd <= -lbd:
                raise AssertionError(('B_10 bound not > -1', p, keycell, lbn, lbd, shift))
            sn = int(r['lb'][0]); sd = int(r['lb'][1])
            if lbn * sd != sn * lbd:
                raise AssertionError(('stored lb mismatch', p, keycell, lbn, lbd, sn, sd))
            lbB = F(lbn + shift * lbd, lbd)
            if n not in pern or lbB < pern[n][0]:
                pern[n] = (lbB, p, keycell)
            if minlb is None or lbB < minlb:
                minlb = lbB; mininfo = (n, p, keycell)
            cnt += 1
    if seen != expected:
        miss = expected - seen; extra = seen - expected
        raise AssertionError(('coverage mismatch', basename, len(seen), len(expected),
                              len(miss), len(extra), list(miss)[:3], list(extra)[:3]))
    print(f'VERIFIED {basename}: {cnt} cases, min lb(W0-B10)={minlb} ({float(minlb):.4f}), time {time.time()-t0:.1f}s', flush=True)
    return cnt, pern, minlb, mininfo

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=4)
    ap.add_argument('--small', action='store_true')
    a = ap.parse_args()
    files = sorted(glob.glob(os.path.join(HERE, 'certs', 'base_n*.jsonl.gz')))
    if a.small:
        files = [f for f in files if os.path.basename(f) == 'base_n3_4.jsonl.gz']
    if not files: raise SystemExit('no certificate files')
    # largest files first for load balance
    files.sort(key=lambda p: -os.path.getsize(p))
    t0 = time.time()
    total = 0; per = {}
    with Pool(a.procs) as pool:
        for res in pool.imap_unordered(verify_file, [(f, a.small) for f in files], chunksize=1):
            if res is None: continue
            cnt, pn, minlb, mininfo = res
            total += cnt
            for n, v in pn.items():
                if n not in per or v[0] < per[n][0]:
                    per[n] = v
    expected_total = 0
    for n in (range(3, 5) if a.small else range(3, 11)):
        for p in I.profiles(n):
            if all(x == 0 for x in p[1:]): continue
            expected_total += 56
    assert total == expected_total, (total, expected_total)
    print('TOTAL VERIFIED', total, 'cases; coverage partitions all', expected_total,
          'nonconcentrated profile-cell cases', flush=True)
    print('per-n min margins (exact):')
    for n in sorted(per):
        print(' n', n, per[n][0], float(per[n][0]), per[n][1:], flush=True)
    print('TOP-LAYER PROPAGATION CHECK:', 'n=3..4 (small)' if a.small else 'n=3..9')
    for n in (range(3, 5) if a.small else range(3, 10)):
        for p9 in range(1, n):
            nu = n - p9
            gain = F(p9 * (3 * p9 + 1), 2)
            req = F(I.Bfun(n) - I.Bfun(nu) - I.Phi(n) + I.Phi(nu)) - gain
            if nu == 1:
                margin = F(0) - I.Bfun(1)
            elif nu == 2:
                margin = F(0) - I.Bfun(2)
            else:
                margin = per[nu][0]
            if margin < req:
                raise AssertionError(('top-layer check failed', n, p9, nu, req, margin))
    print('TOP-LAYER PROPAGATION PASSED', 'n=3..4 (small)' if a.small else 'n=3..9', flush=True)
    if not a.small:
        print('n=10: required margins vs available base-relaxation margins:')
        for p9 in range(1, 10):
            nu = 10 - p9
            gain = F(p9 * (3 * p9 + 1), 2)
            req = F(I.Bfun(10) - I.Bfun(nu) - I.Phi(10) + I.Phi(nu)) - gain
            margin = (F(0) - I.Bfun(nu)) if nu <= 2 else per[nu][0]
            print(' p9', p9, 'nu', nu, 'req', req, 'available', margin,
                  'PASS' if margin >= req else 'FAIL', flush=True)
    print('INDEPENDENT Q10 BASE VERIFICATION PASSED, time %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
