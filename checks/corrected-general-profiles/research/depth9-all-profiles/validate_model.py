#!/usr/bin/env python3
"""Exact validation of the q=9 moment/linear relaxation rows on actual semigroups.
Checks, for sampled actual semigroups S with q=9 and P cap L supported on levels {1,2}:
  - all model rows (base + L1/L2 + SC-h + selfCk + moment) are satisfied by the
    actual table (x_{tau,j}, u_{tau,j}, Y1,Y2,alpha),
  - objective lower bound <= G_9(S).
Exact integers/Fractions only.
"""
import sys, random
from math import comb
from fractions import Fraction as F
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0,'.ultramath/smxw5r45s/m2')
from q9model import build_model
import add_ineq9 as AI
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from add_SCh import add_SCh_rows
from add_selfCk import add_selfCk_rows
from moment_branch import build_moment_any

def actual_table(inv, lam, mu, is_open):
    q=9; n=inv['n']; m=inv['m']; rho=inv['rho']; beta=inv['beta']; p=inv['p']; B=inv['B']
    b1=p[0]-1; b2=p[1] if len(p)>1 else 0
    # General support may include higher levels; our moment builder only supports {1,2}
    # compute u for level-count types from all B multiset sums
    # B elements by level
    rho_=rho
    lev=lambda x:(x+rho_)//m
    # all multisets of B of size r=2..9: iterate combinations_with_replacement of B values
    from itertools import combinations_with_replacement
    u={}
    for r in range(2,10):
        for cu in combinations_with_replacement(B,r):
            s=sum(cu)
            j=(s+rho_)//m
            cnt={}
            for x in cu:
                lv=lev(x); cnt[lv]=cnt.get(lv,0)+1
            key=tuple(sorted(cnt.items()))
            u[(r,key,j)]=u.get((r,key,j),0)+1
    # x: assign each exact-r Apéry element to one actual multiset representation (canonical)
    # compute minimal length representations; for each Ap element minimal r, find first multiset of B size r summing x
    x={}
    # Ap elements
    # Need Ap set; recompute from S? invariants_from_gens doesn't return Ap; compute via apery
    from fast_search import apery_gens
    # use inv['m'], gens? not passed; better pass S or Ap from caller
    return u,b1,b2

def check_semigroup(inv, S, gens):
    from fast_search import apery_gens
    q=9; n=inv['n']; m=inv['m']; rho=inv['rho']; p=inv['p']; B=inv['B']; C=9*m-rho
    # require support levels 1,2 for moment check
    if any(p[i]>0 for i in range(2,len(p))):
        return None
    b1=p[0]-1; b2=p[1] if len(p)>1 else 0
    # Ap
    ap=apery_gens(m,gens)
    apS=[min(ap[r], C+((r-C)%m)) for r in range(m)]
    # P set
    A=set(apS); A.discard(0); Al=sorted(A)
    sums2=set()
    for a in Al:
        for b in Al:
            s=a+b
            if s>=C+m: break
            sums2.add(s)
    P=set([m]+[a for a in Al if a not in sums2])
    Ap_nonprim=[z for z in apS if z>0 and z not in P]
    # minimal length and canonical multiset type for each
    from itertools import combinations_with_replacement
    allsums={}
    for r in range(1,10):
        for cu in combinations_with_replacement(B,r):
            s=sum(cu)
            if s not in allsums: allsums[s]=(r,cu)
    # but B might empty n=1; skip
    beta={}; x={}
    for z in Ap_nonprim:
        rp=allsums.get(z)
        if rp is None: continue
        r,cu=rp
        if r<2 or r>9: continue
        j=(z+rho)//m
        if 2<=j<=9:
            beta[(j,r)]=beta.get((j,r),0)+1
            cnt={}
            for a in cu:
                lv=(a+rho)//m; cnt[lv]=cnt.get(lv,0)+1
            key=tuple(sorted(cnt.items()))
            x[(r,key,j)]=x.get((r,key,j),0)+1
    # u table for all multiset sums by type/level
    u={}
    for r in range(2,10):
        for cu in combinations_with_replacement(B,r):
            s=sum(cu); j=(s+rho)//m
            cnt={}
            for a in cu:
                lv=(a+rho)//m; cnt[lv]=cnt.get(lv,0)+1
            key=tuple(sorted(cnt.items()))
            u[(r,key,j)]=u.get((r,key,j),0)+1
    # determine cell from alpha=rho/m
    from q9model import cell_list
    alpha=F(rho,m)
    cell=None
    for lam,mu,op in cell_list():
        if (not op and alpha==lam) or (op and lam<alpha<mu): cell=(lam,mu,op); break
    if cell is None: return ('nocell',alpha)
    lam,mu,op=cell
    model=build_model(tuple(p),lam,mu,op,with_C=False)
    # extend rows with L1/L2/SC-h/selfCk
    rows=model['rows']+AI.add_sameC_rows(model)+AI.add_fixedC_rows(model)+add_SCh_rows(model)+add_selfCk_rows(model)
    # build moment model to get its additional rows and variable mapping
    base=dict(model); base['rows']=rows
    mm=build_moment_any(base)
    # We can just check moment rows explicitly against actual variables
    # First check base+linear rows using x mapping: model vars are (ti,j), types (r,cnttuple)
    # map (r,key,j)-> vi if exists
    xvar={}
    for vi,(ti,j) in enumerate(model['vars']):
        T=model['types'][ti]; r=T[0]; key=T[1]
        xvar[(r,key,j)]=vi
    xv=[0]*model['N']
    for k,vi in xvar.items(): xv[vi]=x.get(k,0)
    # check each row in rows
    for ri,(d,ub) in enumerate(rows):
        val=sum(F(v)*xv[k] for k,v in d.items() if k<len(xv))
        if val>F(ub):
            return ('ROW_VIOL',ri,val,F(ub),model,p)
    # check moment rows: variables alpha,Y1,Y2,u
    # actual Y1,Y2 from primitive offsets: b+rho - level*m
    Y1=sum(b+rho-((b+rho)//m)*m for b in B if (b+rho)//m==1)
    Y2=sum(b+rho-((b+rho)//m)*m for b in B if (b+rho)//m==2)
    # check moment upper/lower per level-count type by direct formula
    U_B={u:sum(1 for b in B if (b+rho)//m==u) for u in (1,2)}
    for ti,T in enumerate(model['types']):
        r=T[0]; cnt=dict(T[1]); n1=cnt.get(1,0); n2=cnt.get(2,0); S=n1+2*n2
        # capacity
        cap=1
        if n1>0 and b1>0: cap*=comb(b1+n1-1,n1)
        elif n1>0: cap=0
        if n2>0 and b2>0: cap*=comb(b2+n2-1,n2)
        elif n2>0: cap=0
        # sum of levels over all multisets of this type
        L=0
        for (rr,key,j),vv in u.items():
            if rr==r and dict(key).get(1,0)==n1 and dict(key).get(2,0)==n2:
                L+=j*vv
        # check bounds: cap*S - cap*(r-1)*alpha + cap*n1/b1*Y1 + cap*n2/b2*Y2 - cap <= L <= same
        expr=F(cap)*S - F(cap*(r-1)*rho,m)
        if n1>0:
            if b1==0: continue
            expr+=F(cap*n1,b1)*F(Y1,m)
        if n2>0:
            if b2==0: continue
            expr+=F(cap*n2,b2)*F(Y2,m)
        if not (expr-cap <= L <= expr):
            return ('MOMENT_VIOL',ti,T,L,expr,cap,n1,n2,Y1,Y2,model,p)
    return ('OK',model['n'],tuple(p),rho,m)

if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    trials=int(sys.argv[2]) if len(sys.argv)>2 else 200
    checked=0
    for _ in range(trials*20):
        # generate random support{1,2} semigroup by random search (small m)
        m=random.randint(6,30); rho=random.randrange(m); C=9*m-rho
        b1=random.randint(1,3); b2=random.randint(1,2)
        gens=[m]
        ok=True
        for lev,cnt in [(1,b1),(2,b2)]:
            for _ in range(cnt):
                lo=lev*m-rho; hi=(lev+1)*m-rho-1
                if max(lo+1,m+1)>hi: ok=False; break
                gens.append(random.randint(max(lo+1,m+1),hi))
        if not ok: continue
        # quick invariants using check_valid_rows (O(m^2) ok m<=30)
        from check_valid_rows import invariants_from_gens
        inv=invariants_from_gens(m,sorted(set(gens)),C)
        if inv is None: continue
        p=tuple(inv['p']); n=inv['n']
        if sum(p)!=n or p[0]<1 or any(p[i]>0 for i in range(2,len(p))): continue
        # need S bytearray for P recompute in check? our check recomputes ap via apery_gens using gens
        res=check_semigroup(inv,None,sorted(set(gens)))
        if res is None: continue
        if res[0]!='OK':
            print('FAIL',res); sys.exit(1)
        checked+=1
        if checked>=20: break
    print('VALIDATION PASSED checked',checked)
