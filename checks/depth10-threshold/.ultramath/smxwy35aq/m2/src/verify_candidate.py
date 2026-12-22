#!/usr/bin/env python3
"""Exact from-definitions verifier of a candidate numerical semigroup
S = <gens> U [c, inf) for support-{1,2} failure W_0 < 0.
All arithmetic Python integers; exact."""
import sys, heapq

def apery_of_gens(m, gens):
    INF=10**30
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    gs=sorted(set(g for g in gens if g % m != 0))
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for g in gs:
            v=(u+g)%m; nd=d+g
            if nd<dist[v]:
                dist[v]=nd; heapq.heappush(pq,(nd,v))
    return dist

def verify(m, gens, c):
    gens=sorted(set(gens))
    assert gens[0]==m and all(g>0 for g in gens)
    # exact membership in S = <gens> U [c, inf)
    T=apery_of_gens(m, gens)
    assert all(x < 10**29 for x in T), "gens do not generate finite apéry (gcd?)"
    w=[min(T[i], c + ((i - c) % m)) for i in range(m)]
    # verify Apéry axioms: w_i ≡ i mod m, w_i in S, w_i - m not in S (for i>0)
    for i in range(m):
        assert w[i] % m == i
    def inS(x):
        return x >= 0 and x >= w[x % m]
    for i in range(m):
        assert inS(w[i])
        if i>0:
            assert not inS(w[i]-m), (i,w[i],w[i]-m)
    assert inS(c) and not inS(c-1), "conductor not c"
    # multiplicity
    mult=min(x for x in range(1, c+m) if inS(x))
    assert mult==m, (mult,m)
    q=(c+m-1)//m
    rho=q*m-c
    assert 0 <= rho < m
    # L = S cap [0,c)
    Lset=[x for x in range(c) if inS(x)]
    L=len(Lset)
    # primitives below c: x in S cap (0,c) with no decomposition x=y+z, y,z in S positive
    Lpos=set(Lset); Lpos.discard(0)
    def primitive_below(x, Spos):
        return not any(y in Spos and (x-y) in Spos for y in range(1, x//2+1))
    # S positive below 2c: for x<c need y,z<x<c so use Lpos
    P=[x for x in Lpos if primitive_below(x, Lpos)]
    # p_j
    p=[0]*(q+1)
    for x in P:
        j=(x+rho)//m
        assert 1 <= j <= q-1, (x,j)
        p[j]+=1
    n=len(P)
    # p_q: primitives in I_q=[c,c+m). x<c+m; decompose y+z with y,z in S positive:
    # y,z < x < c+m; S positive below c+m = Lpos U [c,c+m)
    Spos_big=Lpos | set(range(c, c+m))
    Pq=[x for x in range(c, c+m) if primitive_below(x, Spos_big)]
    pq=len(Pq)
    # d_q = # decomposable elements of S in I_q
    dq=0
    for x in range(c, c+m):
        if any(y in Spos_big and (x-y) in Spos_big for y in range(1,x//2+1)):
            dq+=1
    assert dq == m - pq, (dq,m,pq)
    # alpha
    alpha=[0]*(q+1)
    for i in range(m):
        alpha[(w[i]+rho)//m]+=1
    # check |L| identity
    L_id=sum((q-i)*alpha[i] for i in range(q))
    assert L_id==L, (L_id,L)
    W0=n*L - q*dq + rho
    W0b=n*L - c + q*pq
    assert W0==W0b
    W=(n+pq)*L - c
    supp12 = (p[2]>=1 and all(p[j]==0 for j in range(3,q)))
    return dict(m=m,c=c,q=q,rho=rho,n=n,p=p[:q+1],pq=pq,dq=dq,L=L,alpha=alpha,W0=W0,W=W,
                support12=supp12,P=P,Pq=Pq,w=w)

if __name__=="__main__":
    m=int(sys.argv[1]); c=int(sys.argv[2]); gens=[int(x) for x in sys.argv[3:]]
    r=verify(m,gens,c)
    for k,v in r.items():
        if k in ('w',): print(k, v)
        else: print(k, v)
    assert r['support12'] and r['W0']<0
    print("VERIFIED: support {1,2} with p_2>=1 and W_0 =",r['W0'],"< 0")
