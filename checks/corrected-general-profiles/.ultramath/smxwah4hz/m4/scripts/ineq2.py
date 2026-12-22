from math import comb
from fractions import Fraction as F
Q=9

def bv_of(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv

def add_uncond_rows(model):
    """Unconditional valid linear inequalities in x variables only."""
    rows=[]
    n=model['n']; b=model['b']; bv=bv_of(model)
    # (1) two-sided fixed-primitive capacity (C_2^pm) with s=1:
    # |V| + b_u -1 + sum_{j outside [u+v-1,u+v+1]} beta_{j,1+s} <= B_{1+s}
    for u in sorted(b):
        bu = b[u]
        for s in range(1, Q):
            t=1+s
            if t>Q: continue
            Bt=comb(n+t-2,t)
            # s=1: V = B_v primitive for each v
            if s==1:
                for v in sorted(b):
                    d={}
                    for j in range(t,Q+1):
                        if j<=u+v-2 or j>=u+v+2:
                            for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                    rows.append((d, F(Bt - (bu + b[v] - 1))))
            else:
                for v in range(s,Q+1):
                    if not bv.get((s,v)): continue
                    d={}
                    for i in bv[(s,v)]: d[i]=d.get(i,0)+1
                    for j in range(t,Q+1):
                        if j<=u+v-2 or j>=u+v+2:
                            for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                    rows.append((d, F(Bt - (bu - 1))))
    # also (C) one-sided for s=1 already in fixedC; and (C) one-sided for s>=2 already.
    # (2) two-sided self capacity for k copies of same stratum (u,r):
    # k|A|-(k-1) + sum_{j outside [ku-k+1,ku+k-1]} beta_{j,kr} <= B_{kr}
    for (r,u) in sorted(bv):
        if r<2: continue
        for k in range(2,Q+1):
            t=k*r
            if t>Q: break
            Bt=comb(n+t-2,t)
            d={}
            for i in bv[(r,u)]: d[i]=d.get(i,0)+k
            lo=u*k-k+1; hi=u*k+k-1
            for j in range(t,Q+1):
                if j<lo or j>hi:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
            # k|A|-(k-1)+sum <= Bt  -> k|A|+sum <= Bt+k-1
            rows.append((d, F(Bt + k - 1)))
    # (3) two-sided fixed-primitive for k copies of same primitive + ...
    # k primitive strata (all level u same): k*b_u-(k-1)+ sum_{j outside [ku-k+1,ku+k-1]} beta_{j,k} <= B_k
    for u in sorted(b):
        bu=b[u]
        for k in range(2,Q+1):
            Bk=comb(n+k-2,k)
            d={}
            lo=u*k-k+1; hi=u*k+k-1
            for j in range(k,Q+1):
                if j<lo or j>hi:
                    for i in bv.get((k,j),[]): d[i]=d.get(i,0)+1
            rows.append((d, F(Bk - (k*bu-(k-1)))))
    # (4) two-sided fixed-primitive with distinct primitive levels u1,...,uk
    from itertools import combinations_with_replacement
    prim=sorted(b)
    for k in range(2,Q+1):
        for cu in combinations_with_replacement(prim,k):
            U=sum(cu)
            t=k
            Bt=comb(n+t-2,t)
            d={}
            for j in range(t,Q+1):
                if j<=U-k or j>=U+k:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
            fixed=sum(b[u] for u in cu) - (k-1)
            rows.append((d, F(Bt - fixed)))
    return rows
