#!/usr/bin/env python3
"""Exact rational q=9 relaxation: base + L1-L3 + tight big-M (C_k^pm) and S1."""
import sys
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model as base_build
import add_ineq9 as AI

def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)

def bv_of(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv

def build_tight(p,lam,mu,op,maxk=3,with_S1=True,with_C2two=True):
    m0=base_build(p,lam,mu,op,with_C=False)
    Q=9; n=m0['n']; b=m0['b']; bv=bv_of(m0); N=m0['N']
    cvec=list(m0['c']); rows=list(m0['rows'])
    # z variable for each stratum (r,j) with r>=2 and bv nonempty
    strata_var=sorted([(j,r) for (r,j) in bv.keys()], key=lambda x:(x[1],x[0]))
    zidx={}; TOT=N
    for (u,r) in strata_var:
        zidx[(u,r)]=TOT; TOT+=1; cvec.append(F(0))
    for (u,r) in strata_var:
        Br=comb(n+r-2,r)
        d={i:F(1) for i in bv[(r,u)]}; d[zidx[(u,r)]]=-F(Br)
        rows.append((d,F(0)))
        rows.append(({zidx[(u,r)]:F(1)},F(1)))
    prim=sorted(b.keys())
    strata=[(u,1,F(b[u]),None) for u in prim]+[(u,r,None,zidx[(u,r)]) for (u,r) in strata_var]
    mu_safe=mu if op else lam
    lam_safe=lam
    def add_row(d,rhs):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(rhs)))
    # generate combinations of strata total degree <=Q, size k<=maxk
    def gen(start, chosen, tdeg):
        k=len(chosen)
        if k>=2: yield tuple(chosen)
        if k>=maxk: return
        for idx in range(start,len(strata)):
            u,r,fx,z=strata[idx]
            if tdeg+r<=Q:
                chosen.append(idx)
                yield from gen(idx,chosen,tdeg+r)
                chosen.pop()
    for comb_idx in gen(0,[],0):
        k=len(comb_idx)
        us=[strata[i][0] for i in comb_idx]; rs=[strata[i][1] for i in comb_idx]
        U=sum(us); t=sum(rs); Bt=comb(n+t-2,t)
        # allowed band: cell-exact two-sided? Use generic or cell-exact; cell-exact valid
        lo=U - ce(F(k-1)*mu_safe)
        hi=U + k - (fl(F(k-1)*lam_safe) + 1)
        # one-sided C uses excl j<=U-2? Wait C_k^pm excludes j<=U-k and j>=U+k; cell-exact
        excl=[j for j in range(t,Q+1) if j<lo or j>hi]
        d={}; fixed_sum=F(0); var_items=[]; capsum=F(0); nvar=0
        for idx in comb_idx:
            u,r,fx,z=strata[idx]
            if r==1:
                fixed_sum+=F(fx)
            else:
                var_items.append((u,r,z))
                Br=comb(n+r-2,r); capsum+=F(Br); nvar+=1
        # if no excluded and no variables? still source inequality sum |A|-k+1<=Bt? Always valid (Minkowski) with no beta sum.
        # LHS = fixed_sum + sum_var beta - (k-1) + sum_excl beta <= Bt
        for (u,r,z) in var_items:
            for i in bv[(r,u)]: d[i]=d.get(i,0)+1
        for j in excl:
            for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
        # original active: fixed_sum + sum_var beta -(k-1)+sum_excl <= Bt
        # tie beta_i <= B_ri z_i; use per-variable bigM
        # LHS + sum_i M_i z_i <= Bt + (k-1) - fixed_sum + sum_i M_i
        # with M_i = fixed_sum + sum_{j!=i} B_{r_j} -(k-1), clamped >=0
        caps=[F(comb(n+r-2,r)) for (u,r,z) in var_items]
        Mlist=[]
        for i,(u,r,z) in enumerate(var_items):
            Mi=fixed_sum + sum(caps[j] for j in range(nvar) if j!=i) - F(k-1)
            if Mi<0: Mi=F(0)
            Mlist.append(Mi)
        rhs=F(Bt + (k-1)) - fixed_sum + sum(Mlist)
        for (u,r,z),Mi in zip(var_items,Mlist):
            if Mi!=0: d[z]=d.get(z,0)+Mi
        add_row(d,rhs)
    if with_S1 and b.get(1,0)>0:
        b1=b[1]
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
                Mrow=F(h*(b1-1))
                z=zidx[(u,r)]
                # active: beta + h b1 - h + sum_excl <= Bt
                # if z=0: 0 + h b1 - h + sum_excl <= Bt + M (M=h(b1-1))
                # => beta + sum_excl + M z <= Bt + M - h b1 + h
                d[z]=d.get(z,0)+Mrow
                rhs=F(Bt) + Mrow - h*b1 + h
                add_row(d,rhs)
    rows += AI.add_sameC_rows(m0)+AI.add_fixedC_rows(m0)+AI.add_SC_rows(m0)
    out=dict(m0); out.update(c=cvec,rows=rows,N=N,TOT=TOT,zidx=zidx,strata_var=strata_var)
    return out
