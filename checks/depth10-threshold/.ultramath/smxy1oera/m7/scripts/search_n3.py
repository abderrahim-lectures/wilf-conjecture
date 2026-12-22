import random, heapq
from math import comb

def apery(gens,m):
    # shortest path residues mod m using generators
    INF=10**18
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

def data(gens):
    gens=sorted(set(gens))
    m=min(gens)
    X=apery(gens,m)
    c=max(X)-m+1
    q=-(-c//m); rho=q*m-c
    # primitives below/at
    Xset=set(X)
    # primitive Apéry elements w_i: no decomposition w_i = w_j + w_k? using Apéry sums; w_i primitive iff no j (1..m-1) with w_i-w_j in S
    # S membership: s>=0 and s>=X[s%m]
    prim_ap=[]
    for i in range(1,m):
        wi=X[i]
        isp=True
        for j in range(1,m):
            wj=X[j]
            if wj>=wi: continue
            s=wi-wj
            if s>=0 and s>=X[s%m]:
                isp=False;break
        if isp: prim_ap.append(wi)
    P=sorted([m]+prim_ap)
    e=len(P)
    # P should equal minimal generators? check gens subset P? 
    # n = |P ∩ [0,c)|
    Pc=[p for p in P if p<c]
    n=len(Pc); pq=len([p for p in P if p>=c])
    # levels
    alpha=[0]*(q+1)
    for i in range(m):
        w=X[i]
        lvl=(w+rho)//m
        if i==0: continue
        if lvl<=q-1: alpha[lvl]+=1
    alpha[0]=1
    # X_q \ P
    alpha[q]=len([w for w in X if (w+rho)//m==q])-pq
    L=sum((q-i)*alpha[i] for i in range(q))
    d_q=m-pq
    W0=n*L-q*d_q+rho
    W=e*L-c
    return dict(m=m,c=c,q=q,rho=rho,n=n,e=e,pq=pq,W0=W0,W=W,L=L,alpha=tuple(alpha),P=P,X=X)

def Bfun(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

if __name__=='__main__':
    for q in [17,18,19,20]:
        print(q,[ (n,Bfun(q,n)) for n in range(3,8)])
    random.seed(1)
    best={}
    for trial in range(20000):
        m=random.randint(4,70)
        # n=3..6 generators in [m, 20m)
        e=random.randint(3,6)
        gens=[m]+[random.randint(m+1, 20*m-1) for _ in range(e-1)]
        # make sure no duplicates and gcd
        if len(set(gens))<len(gens): continue
        try:
            d=data(gens)
        except Exception:
            continue
        q,n=d['q'],d['n']
        if q<17 or q>22: continue
        b=Bfun(q,n)
        diff=d['W0']-b
        key=(q,n)
        if key not in best or diff<best[key][0]:
            best[key]=(diff,d['W0'],b,d['rho'],d['m'],gens,d['alpha'],d['L'])
    for key in sorted(best):
        print(key,best[key][:7])
