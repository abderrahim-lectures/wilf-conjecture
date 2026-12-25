#!/usr/bin/env python3
"""Exact independent verification for all 3-variable divsets of max degree <= 4.

For every divset X in the tetrahedral box deg<=4 (161,421 shapes):
  * compute |X|, |X1|, D=|{u in X: deg u>=2}|, G(X), and exact vm(G(X));
  * record wild shapes ( (|X1|+1)*vm < 2D );
  * reduce wild shapes to coordinate-permutation canonical representatives;
  * test exact linear residue injection mod |X| (and, for RIT_m, for
    m=|X|,...,|X|+ceil(-margin/vm)-1) and assert none exists.
Standard library only; integer arithmetic only.
"""
import itertools, time, json, hashlib
from functools import lru_cache
import lib_audit as L

def inv_graph(X):
    Xs = sorted(u for u in X if any(u))
    Xset = X
    V = set(); E = set(); loops = set()
    for i,u in enumerate(Xs):
        for v in Xs[i:]:
            w = (u[0]+v[0], u[1]+v[1], u[2]+v[2])
            if w in Xset:
                V.add(u); V.add(v)
                if u == v:
                    loops.add(u)
                else:
                    E.add((u,v) if u <= v else (v,u))
    n1 = sum(1 for u in X if u[0]+u[1]+u[2] == 1)
    D = sum(1 for u in X if u[0]+u[1]+u[2] >= 2)
    return V,E,loops,n1,D

def greedy_lb(V,E,loops):
    loopy=set(loops)
    used=set(loopy)
    cov=len(loopy)
    w2=[]; w1=[]
    for u,v in E:
        a=0 if u in loopy else 1
        b=0 if v in loopy else 1
        if a+b==2: w2.append((u,v))
        elif a+b==1: w1.append((u,v))
    for u,v in w2:
        if u not in used and v not in used:
            used.add(u); used.add(v); cov+=2
    for u,v in w1:
        if u not in used and v not in used:
            used.add(u); used.add(v); cov+=1
    return cov

def vm_exact_from_graph(V,E,loops):
    Vl=sorted(V); idx={v:i for i,v in enumerate(Vl)}; n=len(Vl)
    loopy=set(loops)
    adj=[[] for _ in range(n)]
    seen={}
    for u,v in E:
        wt=(0 if u in loopy else 1)+(0 if v in loopy else 1)
        if wt==0: continue
        i,j=sorted((idx[u],idx[v]))
        if (i,j) not in seen or wt>seen[(i,j)]: seen[(i,j)]=wt
    for (i,j),wt in seen.items():
        adj[i].append((j,wt)); adj[j].append((i,wt))
    @lru_cache(None)
    def dp(mask):
        if mask==0: return 0
        i=(mask & -mask).bit_length()-1
        best=dp(mask & ~(1<<i))
        for j,wt in adj[i]:
            if (mask>>j)&1:
                val=wt+dp(mask & ~(1<<i) & ~(1<<j))
                if val>best: best=val
        return best
    return len(loopy)+dp((1<<n)-1)

def canon(X):
    best=None
    for p in itertools.permutations(range(3)):
        Y=tuple(sorted((u[p[0]],u[p[1]],u[p[2]]) for u in X))
        if best is None or Y<best: best=Y
    return best

def main():
    t0=time.time()
    shapes=L.all_divsets(3,4)
    total=len(shapes)
    assert total==161421
    wild=[]
    wild_canon={}
    d_pos=0
    for X in shapes:
        V,E,loops,n1,D=inv_graph(X)
        if D==0: continue
        d_pos+=1
        lb=greedy_lb(V,E,loops)
        if (n1+1)*lb >= 2*D:
            continue
        vm=vm_exact_from_graph(V,E,loops)
        marg=(n1+1)*vm-2*D
        if marg<0:
            wild.append((X,vm,marg,n1,D))
            c=canon(X)
            if c not in wild_canon:
                wild_canon[c]=(len(X),vm,marg,n1,D)
    print(f'D<=4 shapes={total} D>0={d_pos} wild={len(wild)} canonical_wild={len(wild_canon)} time={time.time()-t0:.1f}s')
    # exact RIT and RIT_m tests on one representative per permutation orbit
    bad_inj=[]; bad_ritm=[]
    min_delta_hist={}
    t1=time.time()
    for c,(m,vm,marg,n1,D) in wild_canon.items():
        X=set(c)
        assert len(X)==m
        w=L.injection_witness(X,m)
        if w is not None:
            bad_inj.append((c,m,vm,marg,n1,D,w))
        if vm==0:
            req=1
        else:
            req=(-marg + vm - 1)//vm
        for delta in range(req):
            ww=L.injection_witness(X,m+delta)
            if ww is not None:
                bad_ritm.append((c,m,vm,marg,n1,D,delta,ww))
                break
        # optionally find first delta >=0 up to req+? not needed
    print(f'canonical injection tests done in {time.time()-t1:.1f}s; bad_RIT={len(bad_inj)} bad_RITm={len(bad_ritm)}')
    assert len(bad_inj)==0 and len(bad_ritm)==0
    by_n1={}
    for c,(m,vm,marg,n1,D) in wild_canon.items():
        by_n1[n1]=by_n1.get(n1,0)+1
    summary=dict(total_shapes=total, shapes_D_positive=d_pos,
                 wild_total=len(wild), wild_canonical=len(wild_canon),
                 wild_canonical_by_n1={str(k):v for k,v in sorted(by_n1.items())},
                 wild_injective_at_size=0, ritm_violations=0,
                 total_wild_margins=sorted({int(w[2]) for w in wild}))
    print('SUMMARY',json.dumps(summary,sort_keys=True))
    # save canonical wild data and its own hash (coords only, canonical sorted)
    with open('d4_wild_canon.txt','w') as f:
        for c in sorted(wild_canon):
            m,vm,marg,n1,D=wild_canon[c]
            f.write(f'{m} {vm} {marg} {n1} {D} ' + ' '.join(f'{u[0]},{u[1]},{u[2]}' for u in c)+'\n')
    h=hashlib.sha256(open('d4_wild_canon.txt','rb').read()).hexdigest()
    summary['d4_wild_canon_sha256']=h
    with open('d4_summary.json','w') as f:
        json.dump(summary,f,indent=2,sort_keys=True)
    print('wrote d4_wild_canon.txt sha256',h)

if __name__=='__main__':
    main()
