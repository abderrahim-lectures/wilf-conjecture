import heapq
from math import gcd

def apery(m, gens):
    INF=10**18
    d=[INF]*m; d[0]=0; pq=[(0,0)]
    while pq:
        v,r=heapq.heappop(pq)
        if v!=d[r]: continue
        for g in gens:
            nr=(r+g)%m; nv=v+g
            if nv<d[nr]:
                d[nr]=nv; heapq.heappush(pq,(nv,nr))
    return d

def stats_from_gens(m, extra_gens):
    """S = <m, extra_gens> as numerical semigroup (requires gcd=1)."""
    gens=[m]+list(extra_gens)
    g=0
    for x in gens: g=gcd(g,x)
    assert g==1, ('gcd',g)
    # find conductor by generating up to some bound via closure
    # conductor = max Apéry - m + 1
    X=apery(m, gens)
    c=max(X)-m+1
    q=(c+m-1)//m
    rho=q*m-c
    # build S below c
    isS=bytearray(c)
    reach=[False]*m
    # do Dijkstra-like BFS from 0 up to c
    isS[0]=1
    import collections
    dq=collections.deque([0])
    while dq:
        x=dq.popleft()
        for gg in gens:
            y=x+gg
            if y<c and not isS[y]:
                isS[y]=1; dq.append(y)
    L=[x for x in range(c) if isS[x]]
    # primitive elements: Apéry elements w (resp 0?) that cannot be written as sum of two positive S elements
    # P = minimal generating set of S = elements of X\{0} with w-m? Actually minimal generators are those s in S\{0} not sum of two nonzero elements of S.
    P=[]
    # candidate minimal generators are Apéry elements (w in X, w>0) and m itself? m is in X? m mod m=0, X[0]=0, so m not in X.
    # minimal generators: m plus those w in X\{0} such that w - s not in S for all nonzero s in S, s<w.
    for r,w in enumerate(X):
        if w==0: continue
        prim=True
        for s in L:
            if s>0 and s<w and (w-s)<c and isS[w-s]:
                prim=False; break
        if prim: P.append(w)
    # include m
    P=sorted(set(P+[m]))
    # verify all are minimal
    return dict(m=m,gens=gens,c=c,q=q,rho=rho,X=X,L=L,isS=isS,P=P)

def profile_from_stats(st):
    q=st['q']; rho=st['rho']; m=st['m']
    p=[0]*(q-1)
    levs=[]
    for pr in st['P']:
        if pr>=st['c']: continue
        j=(pr+rho)//m
        if 1<=j<=q-1:
            p[j-1]+=1; levs.append((pr,j))
    return tuple(p), levs
