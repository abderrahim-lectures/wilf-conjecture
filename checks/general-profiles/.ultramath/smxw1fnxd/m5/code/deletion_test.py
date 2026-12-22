import random
from code.fastns import FastSG, apery_dijkstra
from code.ns import Phi, Bfun

def build_from_gens_tail(m, gens, c):
    dist=apery_dijkstra(m, gens)
    w=[min(dist[r], c + ((r-c)%m)) for r in range(m)]
    return w

def invariants_from_w(m,w):
    # return q,rho,n,p,beta,D,J,Delta,slack
    c=max(w)-m+1
    q=(c+m-1)//m; rho=q*m-c
    g=sum((w[i]-i)//m for i in range(m)); nL=c-g
    Xp=[x for x in w if x!=0]
    sums=set()
    for a in Xp:
        for b in Xp: sums.add(a+b)
    P=sorted([m]+[x for x in Xp if x not in sums])
    Pset=set(P)
    n=sum(1 for p in P if p<c); pq=sum(1 for p in P if p>=c)
    def lev(s): return (s+rho)//m
    p=[0]*(q+1)
    for gg in P:
        if gg<c:
            j=lev(gg)
            if 1<=j<=q-1: p[j]+=1
    Lp=sum((j-1)*p[j] for j in range(1,q))
    # beta by levels only: compute decomposable Apery by exact minimal length in B
    B=[gg for gg in P if gg<c and gg!=m]
    Xset=set(w)
    minr={}
    cur={0}
    for r in range(1,q+1):
        cur={a+b for a in cur for b in B}
        for v in cur:
            if v in Xset and v not in minr: minr[v]=r
    b=[0]*(q+1)
    for v,r in minr.items():
        if r<2: continue
        j=lev(v)
        if j<=q-1 or (j==q and v not in Pset):
            b[j]+=1
    D=sum(b[2:q+1]); J=sum(j*b[j] for j in range(2,q+1))
    K=n*(n-1)*(q-1)-Phi(q,n)
    Delta=K+sum((n*(q-j)-q)*b[j] for j in range(2,q+1))
    slack=Delta+rho-n*Lp
    W0=n*nL-q*(m-pq)+rho
    assert slack==W0-Phi(q,n),(slack,W0-Phi(q,n))
    return dict(c=c,q=q,rho=rho,g=g,nL=nL,P=P,n=n,pq=pq,p=p,Lp=Lp,b=b,D=D,J=J,Delta=Delta,slack=slack)

def delete_x(m,w,c,P,x):
    c2=c
    gens=[gg for gg in P if gg<c and gg!=x]
    wU=build_from_gens_tail(m,gens,c2)
    return wU

if __name__=="__main__":
    # generate random q=7 semigroups via random gens
    from code.search7 import rand_semigroup_q7
    rng=random.Random(11)
    worst=[]; cnt=0
    for it in range(3000):
        sg=rand_semigroup_q7(rng, mmax=60, maxk=5)
        if sg is None or sg.n<3: continue
        m=sg.m; c=sg.c; P=sg.P
        if max(sg.p[1:6])==0: continue
        h=max(j for j in range(1,6) if sg.p[j]>0)
        # largest primitive in P_h
        cand=[gg for gg in P if gg<c and (gg+sg.rho)//m==h]
        if not cand: continue
        x=max(cand)
        wU=delete_x(m,sg.w,c,P,x)
        try:
            invU=invariants_from_w(m,wU)
        except Exception as e:
            continue
        if invU['q']!=7 or invU['n']!=sg.n-1: continue
        # invariants S via our dict
        # use FastSG compute beta
        sg.compute_beta()
        invS=invariants_from_w(m,sg.w)
        lhs=invS['Delta']-invU['Delta']
        rhs=2*(h-1)*(sg.n-1)
        cnt+=1
        diff=lhs-rhs
        if diff<0:
            worst.append((diff,lhs,rhs,sg.n,h,m,x,tuple(sg.p[1:6]),invS['b'][2:8],invU['b'][2:8],sg.rho))
    print("samples",cnt,"violations",len(worst))
    for z in sorted(worst)[:10]: print(z)
