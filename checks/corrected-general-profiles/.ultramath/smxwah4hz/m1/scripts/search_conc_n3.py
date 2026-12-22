import random, heapq
from math import comb, gcd

def apery(gens,m):
    # dijkstra on residues mod m with edge weights gens
    INF=10**9
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def invariants_from_gens(m,c,gens):
    w=apery(gens,m)
    maxw=max(w)
    if maxw!=c+m-1: return None
    q=9; rho=q*m-c
    wset=set(w)
    D=set()
    for i in range(1,m):
        for j in range(1,m):
            s=w[i]+w[j]
            if s in wset: D.add(s)
    # primitives: m plus apéry not in D
    P=[m]+[w[i] for i in range(1,m) if w[i] not in D]
    n=sum(1 for p in P if p<c)
    pq=sum(1 for p in P if p>=c)
    dq=m-pq
    if dq != sum(1 for x in wset if (x+rho)//m<=9): pass
    alpha=[0]*10
    for xx in wset:
        j=(xx+rho)//m
        if j<=9: alpha[j]+=1
    L=sum((9-i)*alpha[i] for i in range(9))
    W0=n*L-9*dq+rho
    p=[0]*8
    for pp in P:
        if pp<c:
            j=(pp+rho)//m
            if 1<=j<=8: p[j-1]+=1
    return dict(m=m,c=c,rho=rho,n=n,L=L,W0=W0,dq=dq,p=tuple(p),w=w)

def test(m,rho,a,b):
    c=9*m-rho
    if not (1<=a<b<m-rho): return None
    gens=[m,m+a,m+b]
    if gcd(gcd(m,a),b)!=1: return None
    inv=invariants_from_gens(m,c,gens)
    if inv is None: return None
    if inv['p']!=(3,0,0,0,0,0,0,0): return None
    return inv

if __name__=='__main__':
    random.seed(1)
    best=None; found=0
    for trial in range(30000):
        m=random.randint(5,120)
        rho=random.randint(0,min(m-4,60))
        if m-rho<4: continue
        a=random.randint(1,m-rho-2)
        b=random.randint(a+1,m-rho-1)
        inv=test(m,rho,a,b)
        if inv:
            found+=1
            if best is None or inv['W0']<best[0]:
                best=(inv['W0'],inv); print('new best',best,flush=True)
    print('found',found,'best',best)
