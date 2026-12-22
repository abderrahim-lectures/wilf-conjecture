import heapq, sys
from math import comb

def stats_from_gens(q,m,rho,gens):
    c=q*m-rho
    if any(g>=c or g<=m for g in gens): return None
    INF=10**30; dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for b in gens:
            nr=(r+b)%m; nd=d+b
            if nd<dist[nr]: dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    W=[min(dist[r], c+((r-c)%m)) for r in range(m)]
    if c-1 >= W[(c-1)%m]: return None
    Xpos=[w for w in W if w>0]
    sums2={a+b for a in Xpos for b in Xpos}
    P=[m]+[w for w in Xpos if w not in sums2]
    def lev(w): return (w+rho)//m
    p=[0]*(q+1)
    for w in P:
        if w<c:
            j=lev(w)
            if 1<=j<=q-1: p[j]+=1
            else: return None
    n=sum(p)
    if n!=len([w for w in P if w<c]): return None
    alpha=[0]*(q+1); alpha[0]=1; Pset=set(P)
    for w in Xpos:
        j=lev(w)
        if j<=q-1: alpha[j]+=1
        elif j==q and w not in Pset: alpha[q]+=1
        elif j>q: return None
    dq=sum(alpha); L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    phi=n*n-comb(n+q-2,q-1)
    return dict(q=q,m=m,rho=rho,gens=gens,c=c,p=tuple(p[1:q]),alpha=alpha,dq=dq,L=L,W0=W0,phi=phi,strong=W0-rho-phi,gap=W0-phi)

def search_profile21_q4(maxm=40,maxrho=15):
    best=None
    for m in range(3,maxm+1):
        for rho in range(1,min(m,maxrho+1)):
            A=m-rho
            # x=m+t, 1<=t<A? x in I1 and >m => t>=1, x<2m-rho => t<m-rho=A
            for t in range(1,A):
                x=m+t
                # y in I2: 2m-rho <= y < 3m-rho; y primitive not multiple m; δ in [0,m)
                for delta in range(0,m):
                    y=2*m-rho+delta
                    if y%m==0: continue
                    if x%m==0: continue
                    st=stats_from_gens(4,m,rho,[x,y])
                    if st and st['p']==(2,1,0) and st['strong']<0:
                        if best is None or rho<best['rho'] or (rho==best['rho'] and st['strong']<best['strong']):
                            best=st
    return best

if __name__=='__main__':
    print(search_profile21_q4(30,10))
