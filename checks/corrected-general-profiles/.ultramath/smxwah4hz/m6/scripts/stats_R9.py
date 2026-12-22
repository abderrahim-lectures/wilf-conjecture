#!/usr/bin/env python3
import sys, time
from fractions import Fraction as F
from collections import defaultdict
sys.path.insert(0,'scripts')
from check_R9 import compute
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth

def cell_of(rho, m, q=9):
    a = F(rho, m)
    bps = sorted(set(F(i,d) for d in range(1,q) for i in range(d+1)))
    # closed if a equals a bp, else open interval between consecutive
    for b in bps:
        if a == b: return (b, b, False)
    for i in range(len(bps)-1):
        if bps[i] < a < bps[i+1]:
            return (bps[i], bps[i+1], True)
    raise AssertionError

if __name__ == '__main__':
    ms = [int(a) for a in sys.argv[1:]] or [4,5,6]
    byprof = {}
    for m in ms:
        t0=time.time()
        xs = gen_depth(m, 9)
        cnt=0
        for x in xs:
            d = compute(x, m, 9)
            if d['p'][8] != 0: continue
            cnt += 1
            p = tuple(d['p'][1:8])  # p1..p7
            cell = cell_of(d['rho'], m)
            key = (p, cell)
            rec = byprof.get(key)
            if rec is None:
                rec = byprof[key] = dict(count=0, minR=None, minG8=None, minG9=None, ex=None, minm=m)
            rec['count'] += 1
            if rec['minR'] is None or d['R9'] < rec['minR']:
                rec['minR'] = d['R9']
            if rec['minG8'] is None or d['G8T'] < rec['minG8']:
                rec['minG8'] = d['G8T']
            if rec['minG9'] is None or d['G9'] < rec['minG9']:
                rec['minG9'] = d['G9']; rec['ex'] = (m, x, d['n'], d['p'], d['rho'], d['R9'], d['G8T'])
        print(f'm={m} p8=0 count={cnt} time={time.time()-t0:.1f}', flush=True)
    print('distinct profile-cell keys', len(byprof))
    negR = [(k,v) for k,v in byprof.items() if v['minR'] < 0]
    print('keys with negative R9 observed:', len(negR))
    for k,v in sorted(negR, key=lambda kv: kv[1]['minR'])[:50]:
        print(k, v)
    negG9 = [(k,v) for k,v in byprof.items() if v['minG9'] < 0]
    print('keys with negative G9 observed:', len(negG9))
    for k,v in negG9[:20]: print('NEGG9',k,v)
