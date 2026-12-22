#!/usr/bin/env python3
"""q=9 model with z indicators and valid two-sided sumset rows."""
import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from q9model import build_model as base_build
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def bv_of_vars(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv

def window_of_sources(sources, lam, mu, q=9):
    """sources list of (u, r) where r=1 primitive (may be level1), or r>=2 variable.
    Returns [L,R] safe level window for sums of one element from each source."""
    k=len(sources); U=sum(u for u,r in sources)
    h1=sum(1 for u,r in sources if r==1 and u==1)
    # lower
    coef=k-h1-1
    if coef<=0: L=U
    else: L=fflow = ffloor(F(U)-F(coef)*mu)
    # above typo guard
    if coef<=0: L=U
    R=fceil(F(U+k)-F(k-1)*lam)-1
    t=sum(r for u,r in sources)
    return max(t,L), min(q,R)

def add_safe_rows(model):
    n=model['n']; b=model['b']; q=9
    lam=model['lam']; mu=model['mu']
    N=model['N']; rows=list(model['rows'])
    bv=bv_of_vars(model)
    # strata list: primitive (u,1) fixed size b[u]; variable (j,r) with bv nonempty
    prim=[(u,1) for u in sorted(b)]
    var=[(j,r) for (r,j) in sorted(bv.keys(), key=lambda x:(x[0],x[1]))]
    # z variables for each var stratum
    pairs=[(r,j) for (r,j) in sorted(bv.keys())]
    P=len(pairs); pid={pr:i for i,pr in enumerate(pairs)}
    TOT=N+P
    zcoeff=[F(0)]*P
    # beta_{r,j} <= B_r z_{r,j}; z<=1
    for (r,j) in pairs:
        Br=comb(n+r-2,r)
        d={i:F(1) for i in bv[(r,j)]}
        d[N+pid[(r,j)]]=-F(Br)
        rows.append((d,F(0)))
        rows.append(({N+pid[(r,j)]:F(1)},F(1)))
        # z <= beta  (nonempty indicator: z=1 => beta>=1 for integer x)
        dz={i:F(-1) for i in bv[(r,j)]}
        dz[N+pid[(r,j)]]=F(1)
        rows.append((dz,F(0)))
    # helper add row with constants moved correctly
    def add_row(d, ub): rows.append((d,F(ub)))
    # exact windows and excluded beta terms
    def excluded_terms(t, L, R):
        d={}
        for j in range(t,q+1):
            if not (L<=j<=R):
                for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
        return d
    # Enumerate multisets of sources of size k=2 and k=3, with t=sum r <= q
    # To avoid too many, build combinations of prim+var; k up to 3.
    allsrc=prim+var
    # precompute sizes max for M
    maxsize={}
    for (u,r) in allsrc:
        if r==1: maxsize[(u,r)]=b[u]
        else: maxsize[(u,r)]=comb(n+r-2,r)
    for k in (2,3):
        for src in combinations_with_replacement(allsrc,k):
            t=sum(r for u,r in src)
            if t>q: continue
            # skip if all fixed primitives (already in strong rows, but okay)
            varsrc=[(u,r) for (u,r) in src if r>=2]
            if not varsrc:
                # all primitive: unconditional row sum b - (k-1) + excluded <= B_t
                L,R=window_of_sources(src,lam,mu)
                d=excluded_terms(t,L,R)
                ub=F(comb(n+t-2,t)) - (sum(b[u] for u,r in src) - (k-1))
                add_row(d,ub)
                continue
            var_idx=[pid[(r,u)] for (u,r) in varsrc if (r,u) in pid]
            # Note var tuple in allsrc is (j,r) level first; pairs key (r,j)
            # fix below
            var_idx=[]
            for (u,r) in varsrc:
                var_idx.append(pid[(r,u)])
            L,R=window_of_sources(src,lam,mu)
            d=excluded_terms(t,L,R)
            for (u,r) in varsrc:
                for i in bv[(r,u)]:
                    d[i]=d.get(i,0)+1
            fixed_const=sum(b[u] for (u,r) in src if r==1)
            # total sizes + excluded <= B_t + (k-1) + M * sum_{var}(1-z)
            # Move fixed_const and M terms:
            # d.x + M sum z <= B_t+(k-1)-fixed_const + M*len(var)
            Bt=comb(n+t-2,t)
            if len(varsrc)==1 and k==2 and fixed_const>0:
                # one primitive + one variable: need M >= fixed_const-1 (we can use bigger safe)
                pass
            M=sum(maxsize[(u,r)] for (u,r) in src) + Bt + fixed_const + k + 10
            # Add coefficient M to each z var
            for zi in var_idx:
                d[N+zi]=d.get(N+zi,0)+M
            ub=F(Bt + (k-1) - fixed_const + M*len(var_idx))
            add_row(d,ub)
    model2=dict(model)
    model2['rows']=rows; model2['P']=P; model2['pairs']=pairs; model2['TOT']=TOT
    model2['c']=list(model['c'])+[F(0)]*P
    return model2

def build_safe(p,lam,mu,op):
    m=base_build(p,lam,mu,op,with_C=False)
    return add_safe_rows(m)
