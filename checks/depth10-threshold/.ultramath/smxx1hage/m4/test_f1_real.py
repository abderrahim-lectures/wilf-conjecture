from full_f1 import check_F1
from math import comb
import heapq

def apery(m, gens, c):
    INF=10**30
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    gs=sorted(set(g for g in gens if g % m))
    while pq:
        dd,u=heapq.heappop(pq)
        if dd!=dist[u]: continue
        for g in gs:
            v=(u+g)%m; nd=dd+g
            if nd<dist[v]:
                dist[v]=nd; heapq.heappush(pq,(nd,v))
    return [min(dist[i], c+((i-c)%m)) for i in range(m)]

def invariants_from_gens(m, gens, c):
    w=apery(m,gens,c)
    def inS(x): return x>=0 and x>=w[x%m]
    assert inS(c) and not inS(c-1)
    assert min(x for x in range(1,c+m) if inS(x))==m
    q=(c+m-1)//m; rho=q*m-c
    Lset=[x for x in range(c) if inS(x)]
    L=len(Lset)
    Spos=set(Lset); Spos.discard(0); Spos|=set(range(c,c+m))
    def prim(x): return not any((x-y) in Spos for y in Spos if 0<y<=x//2)
    P_below=[x for x in Lset if x>0 and prim(x)]
    n=len(P_below)
    p=[0]*(q+1)
    for x in P_below:
        j=(x+rho)//m; assert 1<=j<=q-1; p[j]+=1
    p_q=sum(1 for x in range(c,c+m) if prim(x))
    d_q=sum(1 for x in range(c,c+m) if not prim(x) and inS(x))
    e=n+p_q; W0=n*L-q*d_q+rho; W=e*L-c
    alpha=[0]*(q+1); alpha[0]=1
    for x in range(1,c):
        if inS(x):
            j=(x+rho)//m
            if j<=q-1: alpha[j]+=1
    alpha[q]=sum(1 for x in range(c,c+m) if inS(x) and not prim(x))
    return dict(m=m,c=c,q=q,rho=rho,n=n,profile=tuple(p[1:q]),alpha=tuple(alpha),pq=p_q,dq=d_q,L=L,W0=W0,W=W,w=w)

for rho in range(19):
    if rho==9: continue
    sols=check_F1(26)
    # regenerate assignment for this rho
    sol=dict([s for s in sols if s[0]==rho][0][1])
    q=26;m=20
    rstar=m-1-rho
    b=[q if r<=rstar else q-1 for r in range(1,m)]
    d=[0]*m
    d[0]=0
    for r in range(1,m):
        d[r]=sol.get(r,0)
    d[10]=q-2
    assert d[rstar]==0, (rho,rstar,d[rstar])
    k=[b[r-1]-d[r] for r in range(1,m)]
    assert all(x>=1 for x in k), (rho,k)
    w=[0]+[r+m*k[r-1] for r in range(1,m)]
    c=q*m-rho
    # check max w at rstar equals c+m-1
    assert max(w)==c+m-1 and w[rstar]==c+m-1, (rho,max(w),w[rstar])
    # primitive set: use Apéry decomposition w_r = w_i+w_j or +m
    gens=[m]
    # crude: small numbers generators = those in S not sum of two positive smaller S elements below c+m
    S_small=set()
    for x in range(c+m):
        if x>=w[x%m]: S_small.add(x)
    for x in sorted(S_small):
        if x==0: continue
        if not any((x-y) in S_small and (x-y)>0 for y in S_small if 0<y<=x//2):
            gens.append(x)
    inv=invariants_from_gens(m,gens,c)
    # verify w matches
    assert inv['w']==w, (rho, inv['w'], w)
    # compute B3/matching failure? just print
    print('rho=%2d c=%d n=%d profile=%s a1,a2..=%s |L|=%d pq=%d W0=%d W=%d gens=%s'%(
        rho,c,inv['n'],inv['profile'],inv['alpha'][:5],inv['L'],inv['pq'],inv['W0'],inv['W'],gens))
