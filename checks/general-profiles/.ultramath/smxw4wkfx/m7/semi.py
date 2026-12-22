from math import comb

def reach_below(gens, limit, c):
    # membership in S = <gens> cup [c,infty) intersected [0,limit)
    r=[False]*limit; r[0]=True
    for x in range(limit):
        if x>=c: r[x]=True
        if r[x]:
            for g in gens:
                if x+g<limit: r[x+g]=True
    return r

def invariants(gens, c=None):
    gens=sorted(set(gens))
    m=gens[0]
    if c is None:
        B=max(gens)*m+10
        r=reach_below(gens, B, 10**18)
        last=max(i for i in range(B) if not r[i])
        c=last+1
    r=reach_below(gens, c+m+1, c)
    assert not r[c-1], (gens,c)
    for x in range(c,c+m): assert r[x],(gens,c,x)
    q=(c+m-1)//m  # ceil(c/m)
    rho=q*m-c
    P=[]
    for x in range(1,c+m):
        if not r[x]: continue
        prim=True
        for a in range(m,x):
            if r[a] and r[x-a]:
                prim=False;break
        if prim: P.append(x)
    Pcap=[p for p in P if p<c]
    n=len(Pcap)
    X=[None]*m
    for x in range(0,c+m):
        if r[x]:
            res=x%m
            if X[res] is None: X[res]=x
    assert all(x is not None for x in X), (m,c)
    def level(x): return (x+rho)//m
    alpha=[0]*(q+1)
    Pset=set(P)
    for x in X:
        if x==0: alpha[0]+=1; continue
        j=level(x)
        if j<=q-1: alpha[j]+=1
        elif j==q:
            if x not in Pset: alpha[q]+=1
        else: raise Exception(("level too high",x,j,q))
    dq=sum(alpha)
    L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    Phi=n*n-comb(n+q-2,q-1)
    return dict(m=m,c=c,q=q,rho=rho,P=P,Pcap=Pcap,n=n,X=X,alpha=alpha,dq=dq,L=L,W0=W0,Phi=Phi,G=W0-Phi)

if __name__=="__main__":
    r=invariants([7,15,17],28); print(r)
    r=invariants([4677,5681,5682,5737,5747],52794); print(r['W0'],r['Phi'],r['G'],r['n'])
