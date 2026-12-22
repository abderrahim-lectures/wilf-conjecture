#!/usr/bin/env python3
"""Exact-rational parallel auditor for q=10 B_10(n) certificates (n=3..8).
Checks every dual feasibility inequality, full profile/cell coverage, and
the top-layer propagation inequalities.  Usage:
  python3 audit_q10.py q10_B10_certs_n3_8.jsonl.gz"""
import sys, os, json, gzip, time
from multiprocessing import Pool
from fractions import Fraction as F
from q10_core import verify_record, Phi, Bfun, Q, all_profiles, cell_list

def work_line(line):
    if not line.strip(): return None
    rec = json.loads(line)
    lbphi, lbB, key = verify_record(rec)
    return (key, lbphi, lbB, sum(key[0]))

def main():
    files = sys.argv[1:]
    ncpu = 4
    t0 = time.time(); seen = {}; nlp = 0
    minphi = None; minB = None; per = {}
    def gen_lines():
        for fn in files:
            op = gzip.open if fn.endswith('.gz') else open
            with op(fn, 'rt') as f:
                for line in f: yield line
    with Pool(ncpu) as pool:
        for res in pool.imap_unordered(work_line, gen_lines(), chunksize=20):
            if res is None: continue
            key, lbphi, lbB, n = res
            if key in seen: raise AssertionError(('duplicate case', key))
            seen[key] = lbB; nlp += 1
            if minphi is None or lbphi < minphi[0]: minphi = (lbphi, key)
            if minB is None or lbB < minB[0]: minB = (lbB, key)
            if n not in per or lbB < per[n][0]: per[n] = (lbB, key)
            if nlp % 20000 == 0:
                print(nlp, 'elapsed', round(time.time()-t0,1), 'minB', minB[0], flush=True)
    nset = sorted(per)
    expected = set()
    for n in nset:
        for p in all_profiles(n, Q):
            for lam, mu, opn in cell_list(Q):
                expected.add((tuple(p), str(lam), str(mu), bool(opn)))
    if set(seen) != expected:
        raise AssertionError(('coverage mismatch', len(seen), len(expected),
                              list(expected - set(seen))[:3], list(set(seen) - expected)[:3]))
    print('EXACT VERIFICATION PASSED')
    print('cases', nlp, 'nset', nset, 'time %.2fs' % (time.time()-t0))
    print('min lb_Phi', minphi)
    print('min lb_W0-B10', minB)
    print('min slack above -1:', minB[0] + 1)
    for n in sorted(per): print('per n', n, 'min lb_W0-B10', per[n][0], float(per[n][0]), 'at', per[n][1])
    # Top-layer propagation: for n in nset and s=p_9 in [1,n-1], nu=n-s.
    # nu=1: W0>=rho>=0; nu=2: W0>=0 (all-depth n=2 theorem); nu>=3: certified margin.
    for n in nset:
        for s in range(1, n):
            nu = n - s
            if nu == 1: margin = F(0)
            elif nu == 2: margin = F(0) - F(Bfun(Q, 2))
            else:
                if nu not in per: continue
                margin = per[nu][0]
            req = F(Bfun(Q, n) - Bfun(Q, nu) - Phi(Q, n) + Phi(Q, nu)) - F(s*(3*s+1), 2)
            assert margin >= req, ('top-layer margin failed', n, s, nu, margin, req)
    print('TOP-LAYER PROPAGATION CHECK PASSED for n in', nset)

if __name__ == '__main__': main()
