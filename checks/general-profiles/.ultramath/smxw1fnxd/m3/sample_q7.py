#!/usr/bin/env python3
import random, sys
from explore import analyze_c, delta_components
from math import comb
from collections import defaultdict

def random_semigroup_q(m_max=60, q_target=7, rng=random):
    m = rng.randint(3,m_max)
    rho = rng.randint(0,m-1)
    c = q_target*m - rho
    # ensure c>m
    if c <= m: return None
    # elements in levels 1..q_target-1 (and maybe q_target)
    cand = []
    for j in range(1,q_target):  # levels 1..q-1, p_{q-1} allowed (but top transfer)
        lo = j*m - rho
        hi = (j+1)*m - rho - 1
        lo = max(lo, m+1)
        if hi>=lo:
            elems = list(range(lo,hi+1))
            # sample count
            k = rng.randint(0, min(len(elems), 6))
            if k:
                cand += rng.sample(elems,k)
    # ensure m included
    P_below = [m] + cand
    # maybe also add elements in level q (below c? level q is >=c, not in L)
    try:
        res = analyze_c(P_below, c)
    except Exception as e:
        return None
    if res['q'] != q_target: return None
    if res['m'] != m: return None
    return res

def main(N=2000, seed=0):
    rng = random.Random(seed)
    stats = defaultdict(list)
    best = []
    for it in range(N):
        r = random_semigroup_q(60,7,rng)
        if r is None: continue
        prof = tuple(r['pvec'])
        slack = r['F']
        key=(prof[5] if len(prof)>5 else 0, sum(prof), sum(1 for x in prof if x>0))
        stats[key].append((slack,r))
        best.append((slack,prof,r['m'],r['c'],r['rho'],r['Lsize'],r['d_q'],r['W0'],r['Phi']))
    best.sort()
    print('collected',len(best))
    print('min slacks:')
    for x in best[:25]:
        print(x)
    print('\nby (p6,n,support size):')
    for k in sorted(stats, key=lambda k: min(s for s,_ in stats[k])):
        arr=stats[k]
        mn=min(arr)
        print(k, 'count',len(arr),'minslack',mn[0],'prof',mn[1]['pvec'],'m,c,rho',mn[1]['m'],mn[1]['c'],mn[1]['rho'],'b',mn[1]['b'][2:8],'Lp',mn[1]['Lp'])
    return stats

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 2000
    seed=int(sys.argv[2]) if len(sys.argv)>2 else 0
    main(N,seed)
