#!/usr/bin/env python3
"""Inspect formal q=9 p_q=1 scan hits at a layer Delta for structural constraints."""
import sys, os
from collections import Counter
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/.ultramath/smxy17dm3/m2')
import scan_pq1_hits as sph
import pairbound as pb

def analyze(D):
    cnt,hits=sph.partition_hits(9,D)
    print(f"Delta={D} partitions={cnt} hits={len(hits)} calls={sum(h['rho'][1]-h['rho'][0]+1 for h in hits)}")
    bad=Counter()
    maxm=max(h['m'] for h in hits); minm=min(h['m'] for h in hits)
    print('m range',minm,maxm)
    for h in hits:
        Q=9; ell=Q+D; al=h['alpha_q']; n=h['n']; hh=h['h']; H=hh+1; m=h['m']; e=h['e']
        # inequality alpha_q(ell-H+1) >= nH  (ell-H+1 = ell-hh)
        if al*(ell-hh) < n*H: bad['alpha_ellH']+=1
        # q alpha_q > n^2-1 if q>n+1 (i.e. n<8)
        if Q>n+1 and Q*al <= n*n-1: bad['qalpha_n2']+=1
        # q alpha_q > e(n-1) if q>e
        if Q>e and Q*al <= e*(n-1): bad['qalpha_e']+=1
        # truncation minimality H(e+al) < m+al*ell
        if H*(e+al) >= m+al*ell: bad['trunc']+=1
        # alpha_q >=1
        if al<1: bad['alpha0']+=1
    print('violations of known extras:',dict(bad))
    # how many hits have n>=8 (so q>n+1 false) and e>=q?
    print('n>=8 hits', sum(1 for h in hits if h['n']>=8), 'q<=e hits', sum(1 for h in hits if 9<=h['e']))
    # distribution
    for key in ['m','h','n','alpha_q']:
        vals=[h[key] for h in hits]
        print(key, min(vals), max(vals), sorted(Counter(vals).items())[:10])
    # compute pair bound survival count
    cache={}
    path=REPO+f'/.ultramath/smxy17dm3/m2/bounds_cache_delta{D}.jsonl'
    if os.path.exists(path):
        import json
        for line in open(path):
            r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
        surv=0; Bcnt=0; tot=0; survhits=0
        for h in hits:
            nv=tuple(pb.level_counts(h['lam'],h['alpha_q'])[u] for u in range(1,10))
            b=cache.get((nv,h['m']))
            if b is None: continue
            s=0
            for rho in range(h['rho'][0],h['rho'][1]+1):
                tot+=1
                if b[rho] < h['alpha_q']: Bcnt+=1
                else: s+=1
            if s: survhits+=1; surv+=s
        print('cache hits',len(cache),'B',Bcnt,'nonB',surv,'surv hits',survhits,'total calls',tot)
    return cnt,hits

if __name__=='__main__':
    for D in map(int,sys.argv[1:]):
        analyze(D)
