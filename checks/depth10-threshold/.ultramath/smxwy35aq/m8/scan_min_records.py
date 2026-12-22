#!/usr/bin/env python3
"""Scan the eight existing q=11/12 base certificate files and report the
minimum-margin record (by stored exact lb) for each file, using only exact
Fraction arithmetic in the margin computation."""
import gzip, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model_indep as M

ROOT = '../../../research/corrected-general-q10/m6_ext/out'
FILES = [f'base_q{q}_n{n}.jsonl.gz' for q in (11,12) for n in (3,4,5,6)]

def main():
    summary = []
    for fn in FILES:
        q = 11 if 'q11' in fn else 12
        n = int(fn.split('_n')[1].split('.')[0])
        shift = M.Phi(q,n) - M.Bfun(q,n)
        mn = None; cnt = 0; minlbphi = None
        with gzip.open(os.path.join(ROOT, fn), 'rt') as f:
            for line in f:
                if not line.strip(): continue
                r = json.loads(line); cnt += 1
                lb = F(r['lb'][0], r['lb'][1])
                lbB = lb + shift
                if mn is None or lbB < mn[0]:
                    mn = (lbB, lb, r['p'], r['lam'], r['mu'], r['op'], len(r['y']))
                if minlbphi is None or lb < minlbphi[0]:
                    minlbphi = (lb, r['p'], r['lam'], r['mu'], r['op'])
        print(fn, 'cases', cnt, 'min lbB', mn[0], 'min lb', mn[1], 'p', mn[2],
              'cell', mn[3], mn[4], 'op', mn[5], 'ysparsity', mn[6], flush=True)
        summary.append(dict(file=fn, q=q, n=n, cases=cnt,
                            min_lbB=[mn[0].numerator, mn[0].denominator],
                            min_lb=[mn[1].numerator, mn[1].denominator],
                            p=mn[2], lam=mn[3], mu=mn[4], op=mn[5],
                            min_lb_phi=[minlbphi[0].numerator, minlbphi[0].denominator]))
    json.dump(summary, open('out/min_records_scan.json','w'), indent=2)

if __name__ == '__main__': main()
