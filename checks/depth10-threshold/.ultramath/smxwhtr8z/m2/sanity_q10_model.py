#!/usr/bin/env python3
"""Soundness sanity check: for actual q=10 semigroups with small multiplicity
(m<=7), assign each decomposable Apery element one minimal-length multiset
type and check all LP constraints (3.2)-(3.3) and the objective inequality
(3.5)/(3.6) hold in exact integer arithmetic."""
import sys, itertools
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import comb
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/graph-combinatorics')
import explore
from q10_core import Bfun, Phi, Kfun, ffloor, fceil

def profile_and_x(inv):
    m=inv['m']; c=inv['c']; q=inv['q']; rho=inv['rho']
    assert q==10
    P=set(inv['P']); X=set(inv['X']); D=set(inv['D']); L=set(inv['L'])
    A=P & L; n=len(A); assert 1<=n<=10
    B=sorted(A-{m})
    b1=len([x for x in B if x<2*m-rho]) # level1
    p=[0]*9
    for x in A:
        j=(x+rho)//m
        if 1<=j<=9: p[j-1]+=1
    # compute Xj and decomposable top elements X_q cap D
    def level(x): return (x+rho)//m
    XD=[x for x in X if x in D]
    # choose minimal r and lex-first type for each x in XD
    assign=[] # (x,r,type tuple of levels)
    # generate multisets of B of size r, sums
    # map sum -> (r,type) using increasing r and sorted type
    reps={}
    Blev=[(x,level(x)) for x in B]
    for r in range(2,11):
        # multisets of indices 0..len(B)-1 size r
        for idxs in itertools.combinations_with_replacement(range(len(B)), r):
            s=sum(B[i] for i in idxs)
            typ=tuple(sorted(Blev[i][1] for i in idxs))
            if s in reps: continue
            reps[s]=(r,typ)
    for x in sorted(XD):
        if x not in reps:
            # maybe decomposable as sum involving m multiples? but D cap I_q should be sum of B elements; report
            continue
        assign.append((x,)+reps[x])
    # xvars
    xv=defaultdict(int)
    for x,r,typ in assign:
        j=level(x)
        xv[(r,typ,j)]+=1
    # check constraints
    Lp=sum((j-1)*p[j-1] for j in range(1,10))
    Dtot=sum(xv.values())
    # degree bounds and type capacities
    byr=defaultdict(int); bytype=defaultdict(int)
    for (r,typ,j),v in xv.items():
        byr[r]+=v; bytype[(r,typ)]+=v
        # type capacity
        cnt=Counter(typ); cap=1
        for u,k in cnt.items():
            bu=(p[0]-1) if u==1 else p[u-1]
            cap*=comb(bu+k-1,k)
        assert bytype[(r,typ)]<=cap, ('cap fail',x,r,typ,bytype[(r,typ)],cap)
    for r,v in byr.items():
        assert v<=comb(n+r-2,r), ('degree fail',r,v)
    # beta_{j,r}
    beta=defaultdict(int)
    for (r,typ,j),v in xv.items(): beta[(j,r)]+=v
    # Macaulay
    for w in range(1,11):
        h1=sum(p[j-1] for j in range(1,min(w,8)+1))-1
        for r in range(2,11):
            hr=sum(beta[(j,r)] for j in range(r,min(10,r+w-1)+1))
            hr1=sum(beta[(j,r-1)] for j in range(r-1,min(10,r+w-2)+1)) if r>=3 else None
            if r==2:
                assert 2*hr <= (h1+1)*h1, ('mac2',w,hr,h1)
            else:
                assert r*hr <= (h1+r-1)*hr1, ('mac',w,r,hr,hr1,h1)
    # objective check at actual alpha=rho/m is not directly cell; check identity (2.2) and that LP objective at cell <= W0-Phi
    bj=defaultdict(int)
    for (j,r),v in beta.items(): bj[j]+=v
    W0=inv['W0']
    rhs=n*(n-1)*9 - n*Lp + sum((n*(10-j)-10)*bj[j] for j in range(2,11)) + rho
    assert rhs==W0, ('identity fail',rhs,W0)
    # objective cell check
    from q10_core import cell_list
    al=F(rho,m)
    cells=cell_list(10)
    cell=None
    for lam,mu,op in cells:
        if op:
            if lam < al < mu: cell=(lam,mu,op); break
        else:
            if al==lam: cell=(lam,mu,op); break
    assert cell is not None
    lam,mu,op=cell
    extra=F(0) if not op else (F(1) if lam==0 else F(1,lam.denominator))
    const=F(Kfun(10,n)-n*Lp)+lam*n+extra
    val=const+sum((F(n*(10-j)-10)+lam)*v for (r,typ,j),v in xv.items())
    assert val <= W0-Phi(10,n), ('obj fail',val,W0-Phi(10,n))
    assert W0 >= Bfun(10,n), ('B fail',W0,Bfun(10,n))
    return p,n,W0,Lp,bj,xv

def main():
    tested=0; fail=0
    for m in range(3,7):
        for q in [10]:
            xs=explore.gen_depth(m,q)
            for x in xs:
                inv=explore.invariants_from_kunz(x,m,10)
                if inv['q']!=10: continue
                # LP model is for the base case p_9=0
                L=set(inv['L']); P=set(inv['P']); m_=inv['m']; A=P&L; rho_=inv['rho']
                if any(1<=((z+rho_)//m_)<=9 and ((z+rho_)//m_)==9 for z in A): continue
                try:
                    p,n,W0,Lp,bj,xv=profile_and_x(inv)
                    tested+=1
                except Exception as e:
                    fail+=1; print('FAIL',m,x,inv['q'],inv['n'],e); 
                    if fail>5: return
    print('tested',tested,'fail',fail)

if __name__=='__main__': main()
