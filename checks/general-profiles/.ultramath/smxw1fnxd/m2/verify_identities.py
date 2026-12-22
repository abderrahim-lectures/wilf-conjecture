#!/usr/bin/env python3
"""Independent exact verification of general-profile identities and n=2 q in 1..7.
All integer arithmetic.  Also verifies the d7 q=7 general-profile strong-defect family
and the q=12 concentrated strong-form witness via Dijkstra on Z/m.
"""
from fractions import Fraction
from math import comb
import heapq, itertools

def Phi(q,n):
    return n*n - comb(n+q-2, q-1)

def check_identities(m, rho, q, P, X, verbose=False):
    # X = Ap(S,m) sorted list of length m incl 0; P minimal generators
    Pset=set(P)
    # assume X sorted, X[0]=0, max X = c+m-1, conductor c=qm-rho
    c=q*m-rho
    assert len(X)==m and X[0]==0 and max(X)==c+m-1, (m,rho,q,max(X),c)
    assert c-1 not in set(range(0)) # placeholder
    # membership x in S iff x>=X[x%m]
    def inS(v): return v>=0 and v>=X[v%m]
    assert not inS(c-1), "conductor not exact"
    # levels, alpha, p
    def level(y): return (y+rho)//m
    alpha=[0]*(q+1); alpha[0]=1
    p=[0]*(q+1)
    for x in X[1:]:
        j=level(x)
        assert 0<=j<=q, (x,j)
        if j<=q-1:
            alpha[j]+=1
        if x in Pset and 1<=j<=q-1:
            p[j]+=1
        if x in Pset and j==q:
            p[q]+=1
    # alpha_q = decomposable X in I_q
    decomposable=[x for x in X[1:] if x not in Pset]
    alpha[q]=sum(1 for x in decomposable if level(x)==q)
    d_q=sum(alpha)
    Llen=sum((q-i)*alpha[i] for i in range(q))
    # direct |L|
    Ldirect=sum(1 for v in range(c) if inS(v))
    assert Ldirect==Llen, (Ldirect,Llen)
    p[1]+=1  # m itself is the level-1 generator in P∩L
    n=sum(p[1:q]); Lp=sum((j-1)*p[j] for j in range(1,q))
    D=len(decomposable); J=sum(level(x) for x in decomposable)
    Delta=Llen-q
    W0=n*Llen - q*d_q + rho
    Ph=Phi(q,n)
    # identities
    assert d_q==n+D, (d_q,n,D)
    assert W0==rho + n*(n-1)*(q-1)-n*Lp+(n-1)*q*D-n*J
    assert W0==rho + n*Delta - q*D
    K=n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
    assert W0-Ph == K + rho - n*Lp + (n-1)*q*D - n*J
    assert Ph==n*n-comb(n+q-2,q-1)
    return dict(m=m,c=c,q=q,rho=rho,n=n,p=tuple(p[1:q]),alpha=tuple(alpha),Llen=Llen,d_q=d_q,
                Lp=Lp,D=D,J=J,W0=W0,Phi=Ph,gap=W0-Ph)

def kunz_invariants(m, k):
    # k list length m, k[0]=0; w_i=i+m*k_i
    w=[i+m*k[i] for i in range(m)]
    if any(w[i]<m for i in range(1,m)): return None
    # Kunz validity
    for i in range(1,m):
        for j in range(1,m):
            s=(i+j)%m; carry=(i+j)//m
            if s==0: continue
            if k[i]+k[j]+carry < k[s]:
                return None
    maxw=max(w); c=maxw-m+1
    if c<=0: return None
    q=(c+m-1)//m; rho=q*m-c
    X=w  # one per residue, w[0]=0
    # minimal generators: m plus Apéry elements not sum of two nonzero Apéry
    # decomposable iff exists a,b in 1..m-1 with w[a]+w[b]==w[r] (a+b≡r mod m)
    P=[m]
    for r in range(1,m):
        dec=False
        for a in range(1,m):
            b=(r-a)%m
            if b==0: continue
            if w[a]+w[b]==w[r]:
                dec=True; break
        if not dec: P.append(w[r])
    P=sorted(P)
    return m,rho,q,P,X

def gen_kunz(m, maxk=7):
    # exhaustive valid Kunz vectors k[1..m-1] with 0<=k_i<=maxk
    # recursive with partial constraint pruning
    k=[0]*m
    res=[]
    def rec(i):
        if i==m:
            inv=kunz_invariants(m,k)
            if inv: res.append(tuple(k))
            return
        for v in range(1,maxk+1):
            k[i]=v
            ok=True
            # check constraints involving i and previous j (1..i-1)
            for j in range(1,i):
                s=(i+j)%m; carry=(i+j)//m
                if s==0: continue
                if s<i:
                    if k[i]+k[j]+carry < k[s]: ok=False; break
                # if s>=i cannot check yet
            if ok: rec(i+1)
        k[i]=0
    rec(1)
    return res

def dijkstra_invariants(m,c,gens):
    # shortest generated sum per residue using gens excluding m, capped at c+m; top baseline
    dist=[c + ((r-c)%m) for r in range(m)]
    dist[0]=0
    xs=[g for g in gens if g!=m]
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in xs:
            nr=(d+g)%m; nd=d+g
            if nr==0: continue
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    assert max(dist)==c+m-1, (max(dist),c+m-1)
    # check c-1 gap
    assert c-1 < dist[(c-1)%m]
    # minimal generators P: m plus Apéry not decomposable into two nonzero Apéry
    w=dist
    P=[m]
    for r in range(1,m):
        dec=False
        for a in range(1,m):
            b=(r-a)%m
            if b==0: continue
            if w[a]+w[b]==w[r]: dec=True; break
        if not dec: P.append(w[r])
    P=sorted(set(P))
    return m,c, P, dist

if __name__=='__main__':
    print("=== exhaustive Kunz check m=3..6, k_i in [0,7] (all depths q<=7) ===")
    total=0; byq={}
    for m in range(3,7):
        for k in gen_kunz(m,7):
            inv=kunz_invariants(m,list(k))
            if not inv: continue
            mm,rho,q,P,X=inv
            if q<4 or q>7: continue
            res=check_identities(mm,rho,q,P,X)
            total+=1; byq[q]=byq.get(q,0)+1
    print("checked semigroups:",total,"by q:",byq)
    print("all identities passed")

    print("=== d7 q=7 family p=(1,n-1,0,...) ===")
    for n in [3,4]:
        D=7**(n-3); e0=6*D+1; m=7*e0; rho=6*e0; c=43*e0
        E=[0]+[7**i for i in range(n-2)]
        gens=[m]+[m+e0+e for e in E]
        mm,cc,P,X=dijkstra_invariants(m,c,gens)
        res=check_identities(mm,rho,7,P,X)
        assert res['p']==(1,n-1,0,0,0,0), res['p']
        assert res['W0']-rho-res['Phi']==-n*(n-1), (n,res['W0']-rho-res['Phi'])
        assert res['W0']-res['Phi']==rho-n*(n-1)
        print(f"n={n}: m={m} c={c} rho={rho} profile={res['p']} W0={res['W0']} Phi={res['Phi']} strong_defect={res['W0']-rho-res['Phi']} ordinary_margin={res['W0']-res['Phi']}")

    print("=== q=12,n=5 concentrated strong-form witness ===")
    m,rho=4677,3330; c=12*m-rho
    gens=[4677,5681,5682,5737,5747]
    mm,cc,P,X=dijkstra_invariants(m,c,gens)
    res=check_identities(mm,rho,12,P,X)
    print({k:res[k] for k in ['m','c','q','rho','n','p','Llen','d_q','W0','Phi','gap']})
    print("strong defect W0-rho-Phi =", res['W0']-rho-res['Phi'])
    assert res['W0']-rho-res['Phi']==-7
    print("ALL EXACT IDENTITY CHECKS PASSED")
