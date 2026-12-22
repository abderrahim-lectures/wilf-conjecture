#!/usr/bin/env python3
"""Exact q=10 top-layer margin requirements and comparison with m1 base certificates.

All arithmetic uses Python integers/Fraction.  Reads certificate files read-only.
"""
import os, sys, gzip, json, glob
from math import comb
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '../../..'))

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bterm(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))

def B(q, n):
    return min(Bterm(q, n, k) for k in range(1, q + 1))

def required(nU, p, q=10):
    return F(B(q, nU + p) - B(q, nU) - Phi(q, nU + p) + Phi(q, nU)) \
           - F(p * (3 * p + 1), 2)

def max_required(nU, nmax, q=10):
    vals = [(required(nU, p, q), p) for p in range(1, nmax - nU + 1)]
    return max(vals) if vals else (F(0), 0)

def load_min_margins(cert_dir):
    mins = {}
    files = sorted(glob.glob(os.path.join(cert_dir, 'base_n*.jsonl.gz')))
    for path in files:
        cnt = 0; partial = False
        try:
            with gzip.open(path, 'rt') as f:
                for line in f:
                    try:
                        r = json.loads(line)
                    except Exception:
                        partial = True; continue
                    n = r['n']
                    lb = F(int(r['lb'][0]), int(r['lb'][1]))
                    margin = lb + (Phi(10, n) - B(10, n))
                    cnt += 1
                    if n not in mins or margin < mins[n][0]:
                        mins[n] = (margin, (r['p'], r['lam'], r['mu'], r['op']))
        except Exception:
            partial = True
        print(f'read {os.path.relpath(path, REPO)}: records={cnt} partial={partial}')
    return mins

def main():
    print('B10 table 1..12:', [B(10, n) for n in range(1, 13)])
    print('Phi10 table 1..12:', [Phi(10, n) for n in range(1, 13)])
    for nmax in (8, 9, 10, 12):
        print(f'required margins for target n <= {nmax}:')
        for nU in range(1, nmax):
            val, p = max_required(nU, nmax)
            print(f'  nU={nU:2d}: max required = {val} at p={p}')
    cert_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(REPO, '.ultramath/smxwhupda/m1/certs')
    if os.path.isdir(cert_dir):
        mins = load_min_margins(cert_dir)
        # Trivial boundaries: W0 >= rho >= 0 => margin(1)=0; W0>=0 (n=2 theorem)
        # gives margin(2) = 0 - B_10(2) = 12.
        mins.setdefault(1, (F(0), ('trivial', 'W0>=rho>=0', '', '')))
        mins.setdefault(2, (F(12), ('n=2 theorem', 'W0>=0', '', '')))
        print('certified base margins (from available certificate files + boundaries):')
        for n in sorted(mins):
            v, key = mins[n]
            print(f'  n={n:2d}: min margin = {v} = {float(v):.6f} at {key}')
        for nmax in (8, 9, 10, 12):
            ok = True; missing = []
            for nU in range(1, nmax):
                val, p = max_required(nU, nmax)
                have = mins.get(nU)
                if have is None:
                    missing.append(nU); continue
                if have[0] < val:
                    ok = False
                    print(f'  target<= {nmax}: FAIL nU={nU} need {val} have {have[0]}')
            print(f'  target<={nmax}: {"PASS" if ok and not missing else "INCOMPLETE/FAIL"} missing={missing}')
    print('EXACT MARGIN CHECK DONE')

if __name__ == '__main__':
    main()
