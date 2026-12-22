#!/usr/bin/env python3
"""Exact check of candidate linear inequalities at q=9 on actual NumericalSemigroups.
Random generator-based semigroups + Kunz? Generates S=<gens> union [C,inf) and checks q=9.
No floating point.
"""
import random, sys
from math import comb

def invariants_from_gens(m, gens, C, q=9):
    # closure up to C+m
    lim=C+m
    reach=bytearray(lim+1); reach[0]=1
    for g in gens:
        for s in range(g,lim+1):
            if reach[s-g]: reach[s]=1
    if reach[C-1]: return None
    S=bytearray(lim+1)
    for s in range(C,lim+1): S[s]=1
    for s in range(C):
        if reach[s]: S[s]=1
    if min(g for g in range(1,lim+1) if S[g]) != m: return None
    # Apéry
    Ap=[None]*m
    for s in range(lim):
        if S[s]:
            r=s%m
            if Ap[r] is None: Ap[r]=s
    if any(x is None for x in Ap): return None
    Spos=[s for s in range(1,lim) if S[s]]
    Sset=set(Spos)
    P=[]
    for s in Spos:
        dec=False
        for a in Spos:
            if a>s//2: break
            if s-a in Sset: dec=True; break
        if not dec: P.append(s)
    Pset=set(P)
    Pbelow=[p for p in P if p<C]
    n=len(Pbelow)
    B=[p for p in Pbelow if p!=m]
    rho=q*m-C
    # beta by minimal length
    # compute rB sums up to q and minimal r
    b={}
    # Ap elements excluding primitives
    Ap_el=[x for x in Ap if x>0 and x not in Pset]
    # minimal length via DP using B sums (BFS over number of elements)
    sums=set()
    prev={0}
    minsum={}
    for r in range(1,q+1):
        prev={x+y for x in prev for y in B} if B else set()
        for x in prev:
            if x not in minsum: minsum[x]=r
    for x in Ap_el:
        r=minsum.get(x)
        if r is None or r>=2:
            j=(x+rho)//m
            if 2<=j<=q:
                b[(j,r)]=b.get((j,r),0)+1
    # also only exact r where r is minimal
    beta={}
    for x in Ap_el:
        r=minsum.get(x)
        if r is not None and 2<=r<=q:
            j=(x+rho)//m
            if 2<=j<=q:
                beta[(j,r)]=beta.get((j,r),0)+1
    bj={}
    for (j,r),v in beta.items(): bj[j]=bj.get(j,0)+v
    p=[0]*(q-1)
    for x in Pbelow:
        j=(x+rho)//m
        if 1<=j<=q-1: p[j-1]+=1
    return dict(m=m,C=C,q=q,rho=rho,n=n,p=p,beta=beta,b=bj,B=B,Ap=Ap,P=P,S=S)

def check_rows(inv):
    q=9; n=inv['n']; m=inv['m']; rho=inv['rho']; beta=inv['beta']; bj=inv['b']; p=inv['p']; B=inv['B']
    b={1:p[0]-1}
    for j in range(2,q-1): b[j]=p[j-1]
    b={k:v for k,v in b.items() if v>0}
    def Bf(r): return comb(n+r-2,r)
    errs=[]
    # L1 same-stratum
    for r in range(2,q+1):
        t=2*r
        for u in range(r,q+1):
            lhs=2*beta.get((r,u),0)
            if t<=q:
                lhs+=sum(beta.get((j,t),0) for j in range(t,min(q,2*u-2)+1))
            if lhs>Bf(t)+1: errs.append(('L1a',r,u,lhs,Bf(t)+1))
    B2=comb(n,2)
    for u in sorted(b):
        lhs=sum(beta.get((j,2),0) for j in range(2,min(q,2*u-2)+1))
        if lhs>B2+1-2*b[u]: errs.append(('L1b',u,lhs,B2+1-2*b[u]))
    # L2 fixed primitive
    for u in sorted(b):
        for s in range(1,q):
            t=1+s
            if t>q: continue
            Bt=Bf(t)
            if s==1:
                for v in sorted(b):
                    lhs=sum(beta.get((j,t),0) for j in range(t,min(q,u+v-2)+1))
                    if lhs>Bt-b[v]: errs.append(('L2a',u,v,lhs,Bt-b[v]))
            else:
                for v in range(s,q+1):
                    if not any((v,s) in beta for _ in [0]) and beta.get((v,s),0)==0: continue
                    lhs=beta.get((v,s),0)+sum(beta.get((j,t),0) for j in range(t,min(q,u+v-2)+1))
                    if lhs>Bt: errs.append(('L2b',u,v,s,lhs,Bt))
    # SC r>=2
    for r in range(2,q+1):
        for u in range(r,q+1):
            bu=beta.get((u,r),0)
            if bu==0: continue
            for k in range(2,q//r+1):
                if k*(u-1)+1>q:
                    Tk=sum(beta.get((j,k*r),0) for j in range(k*r,q+1))
                    if bu+Tk>Bf(k*r): errs.append(('SC',r,u,k,bu+Tk,Bf(k*r)))
    # SC r=1
    for u in sorted(b):
        for k in range(2,q+1):
            if k*(u-1)+1<=q: continue
            Tk=sum(beta.get((j,k),0) for j in range(k,q+1))
            if b[u]+Tk>Bf(k): errs.append(('SC1',u,k,b[u]+Tk,Bf(k)))
    return errs

def gen_random(seed, trials=2000):
    random.seed(seed); good=0; checked=0
    for _ in range(trials):
        m=random.randint(5,35)
        rho=random.randint(0,m-1)
        C=9*m-rho
        # random number of generators in [m+1, C-1], ensure profile has all levels
        gens={m}
        for _ in range(random.randint(1,10)):
            gens.add(random.randrange(m+1, C))
        inv=invariants_from_gens(m,sorted(gens),C)
        if inv is None: continue
        if min(inv['P'])!=m: continue
        # ensure C is conductor: our construction sets all >=C in S and C-1 not reachable checked; minimal gens may include >=C? fine
        if inv['n']<1: continue
        good+=1
        errs=check_rows(inv)
        if errs:
            print('VIOLATION',m,C,inv['n'],inv['p'],inv['B'],errs[:5]); return False
        checked+=1
    print('good',good,'checked',checked)
    return True

if __name__=='__main__':
    ok=gen_random(int(sys.argv[1]) if len(sys.argv)>1 else 1, int(sys.argv[2]) if len(sys.argv)>2 else 1000)
    print('PASS' if ok else 'FAIL')
