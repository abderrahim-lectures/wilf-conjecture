#!/usr/bin/env python3
"""Enhanced exact-rational q=9 relaxation with conditional (C_k^pm), (S_1), big-M."""
import sys
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model as base_build

def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)

def bv_of(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv

def build_enh(p,lam,mu,op,with_Ck=True,with_S1=True,maxk=4):
    m0=base_build(p,lam,mu,op,with_C=False)
    Q=9; n=m0['n']; b=m0['b']; bv=bv_of(m0); N=m0['N']
    cvec=list(m0['c']); rows=list(m0['rows'])
    # extra z variables for variable strata (r,u) with r>=2 and bv nonempty
    strata_var=sorted([(u,r) for (r,u) in bv.keys()], key=lambda x:(x[1],x[0]))
    zidx={}; TOT=N
    for (u,r) in strata_var:
        zidx[(u,r)]=TOT; TOT+=1
        cvec.append(F(0))
    # ties beta_{u,r} <= B_r z_{u,r}
    for (u,r) in strata_var:
        Br=comb(n+r-2,r)
        d={i:F(1) for i in bv[(r,u)]}
        d[zidx[(u,r)]]=-F(Br)
        rows.append((d,F(0)))
    for (u,r) in strata_var:
        rows.append(({zidx[(u,r)]:F(1)},F(1)))
    # primitive levels fixed nonempty (b_u>=1)
    prim=sorted(b.keys())
    # all strata: (u,r, fixed_size or None, zvar or None)
    strata=[]
    for u in prim:
        strata.append((u,1,F(b[u]),None))
    for (u,r) in strata_var:
        strata.append((u,r,None,zidx[(u,r)]))
    mu_safe=mu if op else lam
    lam_safe=lam
    def add_row(d,rhs):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(rhs)))
    # Conditional (C_k^pm), k>=2, multisets of strata total degree <=Q
    if with_Ck:
        # generate combinations with replacement of strata indices, total r <= Q
        def gen(start, chosen, tdeg):
            k=len(chosen)
            if k>=2:
                yield tuple(chosen)
            if k>=maxk: return
            for idx in range(start,len(strata)):
                u,r,fx,z= strata[idx]
                if tdeg+r<=Q:
                    chosen.append(idx)
                    yield from gen(idx, chosen, tdeg+r)
                    chosen.pop()
        seen=set()
        for comb_idx in gen(0,[],0):
            us=tuple(strata[i][0] for i in comb_idx)
            rs=tuple(strata[i][1] for i in comb_idx)
            # dedup by multiset of (u,r) (already unique combos)
            k=len(us); U=sum(us); t=sum(rs); Bt=comb(n+t-2,t)
            lo=U-ce(F(k-1)*mu_safe)
            hi=U+k-ce(F(k-1)*lam_safe)
            excl=[j for j in range(t,Q+1) if j<lo or j>hi]
            d={}; nz=0; Mrow=F(0)
            # - (k-1) moved to rhs
            for idx in comb_idx:
                u,r,fx,z=strata[idx]
                if r>=2:
                    for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                    zvar=z
                    d[zvar]=d.get(zvar,0)+1 # will multiply Mrow later
                    nz+=1; Mrow+=F(comb(n+r-2,r))
                else:
                    Mrow+=F(fx)
                # fixed primitive contributes b_u to LHS
            # Wait bigM coefficient on z must be Mrow, not 1; handle after computing Mrow
            # rebuild d
            d={}
            all_terms=[]
            for idx in comb_idx:
                u,r,fx,z=strata[idx]
                if r>=2:
                    for i in bv.get((r,u),[]): d[i]=d.get(i,0)+1
                    all_terms.append(('z',z))
                else:
                    pass
            for j in excl:
                for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
            if not d and nz==0: continue
            # bigM: LHS + sum Mrow*z <= Bt + (k-1 - sum fixed b) + nz*Mrow
            # Wait original (Ck±): sum |A_i| -(k-1)+sum_excl beta <= B_t
            # |A_i|=b_u fixed for r=1; =beta_{u,r} for r>=2
            # so sum_var beta + sum_excl beta <= B_t + (k-1) - sum_fixed b_u
            fixed_sum=sum(fx for (u,r,fx,z) in [strata[i] for i in comb_idx] if r==1)
            rhs=F(Bt + (k-1) - fixed_sum + nz*Mrow)
            for z in [strata[i][3] for i in comb_idx if strata[i][1]>=2]:
                d[z]=d.get(z,0)+Mrow
            add_row(d,rhs)
    if with_S1 and b.get(1,0)>0:
        b1=b[1]
        # variable A_{u,r}, r>=2, h>=1, t=r+h<=Q
        for (u,r) in strata_var:
            for h in range(1,Q-r+1):
                t=r+h; Bt=comb(n+t-2,t)
                allowed_lo=u+h; allowed_hi=u+2*h
                excl=[j for j in range(t,Q+1) if j<allowed_lo or j>allowed_hi]
                if not excl: continue
                d={}
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                for j in excl:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                if not d: continue
                Mrow=F(comb(n+r-2,r)+h*b1-h+Bt) # generous
                z=zidx[(u,r)]
                # beta_{u,r}+h b1-h+sum_excl <= Bt + M(1-z)
                # => ... + M z <= Bt + M - h b1 + h
                d[z]=d.get(z,0)+Mrow
                rhs=F(Bt + Mrow - h*b1 + h)
                add_row(d,rhs)
        # fixed r=1 S1 rows
        for u in prim:
            for h in range(1,Q):
                t=1+h
                if t>Q: break
                Bt=comb(n+t-2,t)
                allowed_lo=u+h; allowed_hi=u+2*h
                excl=[j for j in range(t,Q+1) if j<allowed_lo or j>allowed_hi]
                if not excl: continue
                d={}
                for j in excl:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                if not d: continue
                rhs=F(Bt - (b[u]+h*b1-h))
                add_row(d,rhs)
    # linear L1-L3 from add_ineq9
    import add_ineq9 as AI
    rows += AI.add_sameC_rows(m0)+AI.add_fixedC_rows(m0)+AI.add_SC_rows(m0)
    out=dict(m0)
    out.update(c=cvec, rows=rows, N=N, TOT=TOT, zidx=zidx, strata_var=strata_var)
    return out
