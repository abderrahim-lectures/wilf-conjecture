#!/usr/bin/env python3
"""q=9 model with alpha variable and linear RSG consequences (conditional saturation)."""
import sys
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model as base_build
import add_ineq9 as AI

def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)

def build_rsg2(p,lam,mu,op,maxk=2,include_L=True,rsg_degrees=None):
    m0=base_build(p,lam,mu,op,with_C=False)
    Q=9; n=m0['n']; b=m0['b']; N0=m0['N']
    # vars: x, z (for variable strata), alpha
    cvec=list(m0['c'])
    rows=list(m0['rows'])
    # z vars
    bv={}
    for i,(ti,jj) in enumerate(m0['vars']):
        r=m0['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    strata_var=sorted([(u,r) for (r,u) in bv.keys()], key=lambda x:(x[1],x[0]))
    zidx={}; TOT=N0
    for (u,r) in strata_var:
        zidx[(u,r)]=TOT; TOT+=1; cvec.append(F(0))
    for (u,r) in strata_var:
        Br=comb(n+r-2,r)
        rows.append(({**{i:F(1) for i in bv[(r,u)]}, zidx[(u,r)]:-F(Br)},F(0)))
        rows.append(({zidx[(u,r)]:F(1)},F(1)))
    # alpha var
    ia=TOT; TOT+=1; cvec.append(F(0))
    if not op:
        rows.append(({ia:F(1)},lam)); rows.append(({ia:F(-1)},-lam))
    else:
        rows.append(({ia:F(1)},mu)); rows.append(({ia:F(-1)},-lam))
    def add_row(d,rhs):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(rhs)))
    if include_L:
        rows += AI.add_sameC_rows(m0)+AI.add_fixedC_rows(m0)+AI.add_SC_rows(m0)
    prim=sorted(b.keys())
    strata=[(u,1,F(b[u]),None) for u in prim]+[(u,r,None,zidx[(u,r)]) for (u,r) in strata_var]
    mu_safe=mu if op else lam; lam_safe=lam
    def gen(start,chosen,tdeg):
        k=len(chosen)
        if k>=2: yield tuple(chosen)
        if k>=maxk: return
        for idx in range(start,len(strata)):
            u,r,fx,z=strata[idx]
            if tdeg+r<=Q:
                chosen.append(idx); yield from gen(idx,chosen,tdeg+r); chosen.pop()
    for comb_idx in gen(0,[],0):
        k=len(comb_idx); us=[strata[i][0] for i in comb_idx]; rs=[strata[i][1] for i in comb_idx]
        U=sum(us); t=sum(rs); Bt=comb(n+t-2,t)
        lo=U-ce(F(k-1)*mu_safe); hi=U+k-(fl(F(k-1)*lam_safe)+1)
        excl=[j for j in range(t,Q+1) if j<lo or j>hi]
        d={}; fixed_sum=F(0); var_items=[]; caps=[]
        for idx in comb_idx:
            u,r,fx,z=strata[idx]
            if r==1: fixed_sum+=F(fx)
            else:
                var_items.append((u,r,z)); caps.append(F(comb(n+r-2,r)))
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
        for j in excl:
            for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
        nvar=len(var_items); Mlist=[]
        for i,(u,r,z) in enumerate(var_items):
            Mi=fixed_sum+sum(caps[j] for j in range(nvar) if j!=i)-F(k-1)
            if Mi<0: Mi=F(0)
            Mlist.append(Mi)
        rhs=F(Bt+(k-1))-fixed_sum+sum(Mlist)
        for (u,r,z),Mi in zip(var_items,Mlist):
            if Mi!=0: d[z]=d.get(z,0)+Mi
        add_row(d,rhs)
    # S1 conditional+fixed
    if b.get(1,0)>0:
        b1=b[1]
        for (u,r) in strata_var:
            for h in range(1,Q-r+1):
                t=r+h; Bt=comb(n+t-2,t); lo=u+h; hi=u+2*h
                excl=[j for j in range(t,Q+1) if j<lo or j>hi]
                if not excl: continue
                d={}
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                for j in excl:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                if not d: continue
                Mrow=F(h*(b1-1)); z=zidx[(u,r)]
                d[z]=d.get(z,0)+Mrow
                add_row(d,F(Bt)+Mrow-h*b1+h)
        for u in prim:
            for h in range(1,Q):
                t=1+h
                if t>Q: break
                Bt=comb(n+t-2,t); lo=u+h; hi=u+2*h
                excl=[j for j in range(t,Q+1) if j<lo or j>hi]
                if not excl: continue
                d={}
                for j in excl:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                if not d: continue
                add_row(d,F(Bt-(b[u]+h*b1-h)))
    # RSG helper
    nb=n-1; A_min=sum(u*v for u,v in b.items()); A_max=A_min+nb
    def deg_vars(r):
        return {i:F(1) for i,(ti,j) in enumerate(m0['vars']) if m0['types'][ti][0]==r}
    def Jdict(r,coef):
        d={}
        for i,(ti,j) in enumerate(m0['vars']):
            if m0['types'][ti][0]==r:
                d[i]=d.get(i,0)+F(j)*coef
        return d
    def rsg_rows(r):
        Br=comb(n+r-2,r)
        # F1 >=0: r Br A_max - nb J - alpha nb Br(r-1) >=0
        #   <=> nb J + alpha nb Br(r-1) <= r Br A_max
        d1=Jdict(r,F(nb)); d1[ia]=d1.get(ia,F(0))+F(nb*Br*(r-1))
        rhs1=F(r*Br*A_max)
        # F2 <=0: r Br A_min - nb J - alpha nb Br(r-1) <= nb Br
        #   <=> -nb J - alpha nb Br(r-1) <= nb Br - r Br A_min
        d2=Jdict(r,F(-nb)); d2[ia]=d2.get(ia,F(0))-F(nb*Br*(r-1))
        rhs2=F(nb*Br - r*Br*A_min)
        return [(d1,rhs1),(d2,rhs2)]
    if rsg_degrees:
        for r in rsg_degrees:
            Br=comb(n+r-2,r)
            rows.append((deg_vars(r),F(Br)))
            for d2,rhs2 in rsg_rows(r): add_row(d2,rhs2)
    out=dict(const=m0['const'],c=cvec,rows=rows,N=N0,TOT=TOT,zidx=zidx,
             vars=m0['vars'],types=m0['types'],p=m0['p'],n=n,b=b,bv=bv,
             lam=lam,mu=mu,is_open=op,ia=ia,m0=m0)
    out['rsg_rows']=rsg_rows; out['deg_vars']=deg_vars
    return out
