#!/usr/bin/env python3
"""Self-contained exact verifier for:
 (1) carry-refined capacity bound (Theorem 2),
 (2) critical-edge dichotomy / type-II delta bound and exceptional self-pair case,
 (3) type-I signature preservation.
All integer arithmetic; enumerates all Kunz semigroups with m<=M, k_r<=Q
(hence all depth <= Q; every semigroup with q<=Q occurs).
"""
import sys
from math import comb
from functools import lru_cache
from carry_cap import carry_capacity

def enum_kunz(m,Q):
    x=[0]*m; res=[]
    def ok(i):
        for a in range(1,i+1):
            for b in range(a,i+1):
                s=a+b
                if s<m:
                    if s<=i and x[a]+x[b]<x[s]: return False
                else:
                    r=s-m
                    if 0<r<=i and x[a]+x[b]+1<x[r]: return False
        return True
    def rec(i):
        if i==m:
            res.append(tuple(x[1:])); return
        for v in range(1,Q+1):
            x[i]=v
            if ok(i): rec(i+1)
        x[i]=0
    rec(1); return res

def inv_from_kunz(m,kv):
    w=[0]*m
    for r in range(1,m): w[r]=m*kv[r-1]+r
    maxw=max(w); c=maxw-m+1; q=(c+m-1)//m; rho=q*m-c
    # decomposable Apéry
    pos={w[r]:r for r in range(m)}
    dec=[False]*m
    for a in range(1,m):
        for b in range(a,m):
            s=w[a]+w[b]
            if s in pos and pos[s]!=0: dec[pos[s]]=True
    P=[m]+[w[r] for r in range(1,m) if not dec[r]]
    P=sorted(set(P)); e=len(P)
    lev=[(w[r]+rho)//m for r in range(m)]
    alpha={0:1}
    for j in range(1,q): alpha[j]=sum(1 for r in range(m) if lev[r]==j)
    alpha[q]=sum(1 for r in range(1,m) if lev[r]==q and dec[r])
    pq=sum(1 for x in P if (x+rho)//m==q)
    # alpha_q should equal count decomposable top Apéry
    p={j:sum(1 for x in P if (x+rho)//m==j) for j in range(1,q+1)}
    n=sum(p[j] for j in range(1,q))
    H=sum(alpha[j] for j in range(q))
    L=sum((q-j)*alpha[j] for j in range(q))
    W0=n*L-q*(m-pq)+rho; W=e*L-c
    assert W0==n*L-c+q*pq and W==W0+pq*(L-q)
    if q>=2: assert H+alpha[q]==m-pq
    return dict(m=m,w=w,c=c,q=q,rho=rho,e=e,P=P,dec=dec,lev=lev,alpha=alpha,p=p,pq=pq,n=n,H=H,L=L,W0=W0,W=W)

def check_capacity(inv):
    m=inv['m']; q=inv['q']; rho=inv['rho']; p=inv['p']; alpha=inv['alpha']
    if q<2: return True
    b={1:p[1]-1}
    for i in range(2,q): b[i]=p[i]
    for j in range(2,q):
        if alpha[j]-p[j] > carry_capacity(q,b,j,rho,m): return False
    if alpha[q] > carry_capacity(q,b,q,rho,m): return False
    return True

def child_inv(inv,x):
    m=inv['m']; w=list(inv['w']); r=x % m
    assert w[r]==x
    w[r]=x+m
    # rebuild invariants from Apéry w (same code but pass w)
    maxw=max(w); c=maxw-m+1; q=(c+m-1)//m; rho=q*m-c
    pos={w[r]:r for r in range(m)}
    dec=[False]*m
    for a in range(1,m):
        for bb in range(a,m):
            s=w[a]+w[bb]
            if s in pos and pos[s]!=0: dec[pos[s]]=True
    P=sorted(set([m]+[w[r] for r in range(1,m) if not dec[r]]))
    e=len(P); lev=[(w[r]+rho)//m for r in range(m)]
    alpha={0:1}
    for j in range(1,q): alpha[j]=sum(1 for r in range(m) if lev[r]==j)
    alpha[q]=sum(1 for r in range(1,m) if lev[r]==q and dec[r])
    pq=sum(1 for z in P if (z+rho)//m==q)
    pp={j:sum(1 for z in P if (z+rho)//m==j) for j in range(1,q+1)}
    n=sum(pp[j] for j in range(1,q))
    H=sum(alpha[j] for j in range(q)); L=sum((q-j)*alpha[j] for j in range(q))
    W0=n*L-q*(m-pq)+rho; W=e*L-c
    return dict(m=m,w=w,c=c,q=q,rho=rho,e=e,P=P,dec=dec,lev=lev,alpha=alpha,p=pp,pq=pq,n=n,H=H,L=L,W0=W0,W=W)

def main():
    M=int(sys.argv[1]) if len(sys.argv)>1 else 7
    Q=int(sys.argv[2]) if len(sys.argv)>2 else 5
    tot=0; capfail=0; edges=0; tI=0; tII=0; tI_sigfail=0; tII_boundfail=0; tII_exc=0
    negW=0; w0cp=0
    for m in range(2,M+1):
        vecs=enum_kunz(m,Q)
        for kv in vecs:
            inv=inv_from_kunz(m,kv); tot+=1
            if inv['W']<0: negW+=1
            if inv['W']==0 and inv['c'] in inv['P'] and inv['q']>=2: w0cp+=1
            if not check_capacity(inv): capfail+=1
            q=inv['q']; c=inv['c']; P=inv['P']
            for x in P:
                if x>=c and x!=m:
                    edges+=1
                    S=child_inv(inv,x)
                    delta=S['e']-inv['e']+1
                    d=x-c
                    # type I: delta=1,d=0 and S max Ap primitive? Actually max Ap of S = x+m primitive iff delta=1
                    if delta==1 and d==0:
                        tI+=1
                        # signature preservation: compare p_j, alpha_j, H,L,pq,m,e,n
                        ok = (inv['q']==S['q'] and inv['m']==S['m'] and inv['e']==S['e'] and inv['n']==S['n']
                              and inv['L']==S['L'] and inv['pq']==S['pq'] and inv['H']==S['H']
                              and all(inv['p'].get(j,0)==S['p'].get(j,0) for j in range(1,max(inv['q'],S['q'])+1))
                              and all(inv['alpha'].get(j,0)==S['alpha'].get(j,0) for j in range(0,max(inv['q'],S['q'])+1)))
                        # also need max Ap of S primitive
                        Mx=max(S['w']); rmax=S['w'].index(Mx)
                        ok = ok and not S['dec'][rmax]
                        if not ok: tI_sigfail+=1
                    if delta==0:
                        tII+=1
                        # max Ap of S decomposable
                        Mx=max(S['w']); rmax=S['w'].index(Mx)
                        if not S['dec'][rmax]: tII_boundfail+=1; continue
                        # exceptional if M=2a with a Apery at level ceil(q/2)
                        qs=S['q']; rhoS=S['rho']; mS=S['m']
                        a=S['w'][S['w'].index(Mx)]
                        # find a=Mx/2 in Ap
                        exc=False
                        if Mx%2==0:
                            ax=Mx//2
                            for r in range(1,mS):
                                if S['w'][r]==ax:
                                    lev=(ax+rhoS)//mS
                                    if lev==(qs+1)//2: exc=True
                                    break
                        dlt=sum((qs-1-i)*S['alpha'].get(i,0) for i in range(1,qs-1))
                        bound=(qs//2 -1) if exc else max(qs//2-1, qs-3)
                        if dlt < bound: tII_boundfail+=1
                        if exc: tII_exc+=1
    print(f"M={M} Q={Q} semigroups={tot} negW={negW} W0_c_in_P_q>=2={w0cp}")
    print(f"capacity_failures={capfail}")
    print(f"top_strip_edges={edges} typeI_delta1_d0={tI} typeI_signature_failures={tI_sigfail}")
    print(f"typeII_delta0={tII} typeII_bound_failures={tII_boundfail} typeII_exceptional_selfpair={tII_exc}")
    assert capfail==0 and tI_sigfail==0 and tII_boundfail==0
    print("ALL VERIFIER CHECKS PASSED")

if __name__=='__main__': main()
