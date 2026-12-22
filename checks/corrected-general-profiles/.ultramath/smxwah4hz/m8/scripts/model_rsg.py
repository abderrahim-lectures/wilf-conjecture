#!/usr/bin/env python3
"""Extended q=9 model with m,rho variables and RSG rows (conditional saturation)."""
import sys
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model as base_build
import add_ineq9 as AI

def fl(x): return x.numerator//x.denominator
def ce(x): return -((-x.numerator)//x.denominator)

def build_ext(p,lam,mu,op,maxk=2,include_L=True,rsg_degrees=None,with_S1=True):
    m0=base_build(p,lam,mu,op,with_C=False)
    Q=9; n=m0['n']; b=m0['b']; N0=m0['N']
    # variable order: x (N0), then m, rho, then z's
    # indices
    im=N0; irho=N0+1; TOT=N0+2
    cvec=[]; rows=[]
    # objective: K - nLp + rho + sum_j (n(q-j)-q) x
    const0=F(m0['const']) - (lam*n + (F(1) if (op and lam==0) else (F(1,lam.denominator) if op else 0))) # remove old extra/lam*n
    # easier recompute K - nLp
    from q9model import Kfun
    const0=F(Kfun(n,Q)) - n*m0['Lp']
    # base rows from m0 (same constraints)
    rows=list(m0['rows'])
    for i,(ti,j) in enumerate(m0['vars']):
        cvec.append(F(n*(Q-j)-Q))
    cvec += [F(0),F(1)]  # m coef 0, rho coef 1
    # m >= n + D  =>  -m + sum x <= -n
    d={i:F(1) for i in range(N0)}; d[im]=F(-1)
    rows.append((d,F(-n)))
    # cell constraints on m,rho
    extra = F(1) if (op and lam==0) else (F(1,lam.denominator) if op else F(0))
    if not op:
        # rho = lam*m
        rows.append(({irho:F(1), im:-lam},F(0)))
        rows.append(({irho:F(-1), im:lam},F(0)))
    else:
        # rho >= lam*m + extra  => lam*m - rho <= -extra
        rows.append(({im:lam, irho:F(-1)}, -extra))
        # rho <= mu*m => rho - mu*m <=0
        rows.append(({irho:F(1), im:-mu},F(0)))
    # rho <= m-1
    rows.append(({irho:F(1), im:F(-1)},F(-1)))
    # rho >=0 implied variable lb; m positive
    # z variables for strata (u,r)
    bv={}
    for i,(ti,jj) in enumerate(m0['vars']):
        r=m0['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    strata_var=sorted([(u,r) for (r,u) in bv.keys()], key=lambda x:(x[1],x[0]))
    zidx={}
    for (u,r) in strata_var:
        zidx[(u,r)]=TOT; TOT+=1; cvec.append(F(0))
    for (u,r) in strata_var:
        Br=comb(n+r-2,r)
        d={i:F(1) for i in bv[(r,u)]}; d[zidx[(u,r)]]=-F(Br)
        rows.append((d,F(0)))
        rows.append(({zidx[(u,r)]:F(1)},F(1)))
    # helper add
    def add_row(d,rhs):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(rhs)))
    # L1-L3 rows in terms of x indices (same as m0 vars) -- add_ineq9 works on m0 dict
    if include_L:
        rows += AI.add_sameC_rows(m0)+AI.add_fixedC_rows(m0)+AI.add_SC_rows(m0)
    # strata list
    prim=sorted(b.keys())
    strata=[(u,1,F(b[u]),None) for u in prim]+[(u,r,None,zidx[(u,r)]) for (u,r) in strata_var]
    mu_safe=mu if op else lam; lam_safe=lam
    # conditional C_k k<=maxk, tight per-variable M
    def gen(start,chosen,tdeg):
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
        nvar=len(var_items)
        Mlist=[]
        for i,(u,r,z) in enumerate(var_items):
            Mi=fixed_sum + sum(caps[j] for j in range(nvar) if j!=i) - F(k-1)
            if Mi<0: Mi=F(0)
            Mlist.append(Mi)
        rhs=F(Bt+(k-1))-fixed_sum+sum(Mlist)
        for (u,r,z),Mi in zip(var_items,Mlist):
            if Mi!=0: d[z]=d.get(z,0)+Mi
        add_row(d,rhs)
    # S1 conditional, fixed
    if with_S1 and b.get(1,0)>0:
        b1=b[1]
        for (u,r) in strata_var:
            for h in range(1,Q-r+1):
                t=r+h; Bt=comb(n+t-2,t)
                lo=u+h; hi=u+2*h
                excl=[j for j in range(t,Q+1) if j<lo or j>hi]
                if not excl: continue
                d={}
                for i in bv[(r,u)]: d[i]=d.get(i,0)+1
                for j in excl:
                    for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                if not d: continue
                Mrow=F(h*(b1-1)); z=zidx[(u,r)]
                d[z]=d.get(z,0)+Mrow
                rhs=F(Bt)+Mrow-h*b1+h
                add_row(d,rhs)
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
    # RSG rows helper: add saturation branch for degree r
    # returns row dicts using J_r, m,rho
    def rsg_rows(r):
        Br=comb(n+r-2,r); nb=n-1
        # A_min=sum u b_u, A_max=sum (u+1)b_u, D2=sum b_u(b_u-1)/2
        A_min=sum(u*v for u,v in b.items()); A_max=A_min+nb
        D2=sum(v*(v-1)//2 for v in b.values())
        # a row: m*(r*A_max - b*J_r/Br) - rho*b*(r-1) >= b*(Br-1)/2 + r*(b+D2)
        # J_r = sum_{vars degree r} j*x_i
        def Jdict(coef):
            d={}
            for i,(ti,j) in enumerate(m0['vars']):
                if m0['types'][ti][0]==r: d[i]=d.get(i,0)+F(j)*coef
            return d
        # multiply by Br to avoid fraction: m*(r*A_max*Br - b*J) - rho*b*(r-1)*Br >= Br*(b*(Br-1)/2 + r*(b+D2))
        d1=Jdict(F(-nb)); # -nb*J
        d1[im]=d1.get(im,F(0))+F(r*A_max*Br)
        d1[irho]=d1.get(irho,F(0))-F(nb*(r-1)*Br)
        rhs1=F(Br*(nb*(Br-1))+2*r*Br*(nb+D2))/2
        # rewrite inequality >= -> <= with neg
        row1={i:-v for i,v in d1.items()}
        # upper: m*(r*A_min*Br - b*J - b*Br) - rho*b*(r-1)*Br <= Br*(-r*D2 - b*(Br+1)/2)? check
        # original: m[ r A_min - b J/Br - b] - rho b(r-1) + r D2 + b(Br+1)/2 <=0
        # multiply Br: m[ r A_min Br - b J - b Br] - rho b(r-1)Br + Br*r D2 + Br*b(Br+1)/2 <=0
        d2=Jdict(F(-nb))
        d2[im]=d2.get(im,F(0))+F(r*A_min*Br - nb*Br)
        d2[irho]=d2.get(irho,F(0))-F(nb*(r-1)*Br)
        rhs2= - (F(Br*r*D2) + F(Br*nb*(Br+1))/2)
        return [(row1,rhs1),(d2,rhs2)]
    # Add saturation equality if requested in rsg_degrees (for testing/leaves); store helper
    if rsg_degrees:
        for r in rsg_degrees:
            Br=comb(n+r-2,r)
            d={i:F(1) for i,(ti,j) in enumerate(m0['vars']) if m0['types'][ti][0]==r}
            rows.append((d,F(Br)))
            for d2,rhs2 in rsg_rows(r):
                add_row(d2,rhs2)
    out=dict(const=const0,c=cvec,rows=rows,N=N0,TOT=TOT,zidx=zidx,
             vars=m0['vars'],types=m0['types'],p=m0['p'],n=n,b=b,bv=bv,
             lam=lam,mu=mu,is_open=op,im=im,irho=irho,m0=m0)
    out['rsg_rows']=rsg_rows
    return out
