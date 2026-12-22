import random, heapq
from math import comb
from explore import Phi

def apery_from_gens(m, gens):
    # gens includes m, all positive; shortest paths mod m
    INF=10**18
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            if g%m==0: continue
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def inv_from_gen(m,gens):
    # ensure m min positive
    gens=sorted(set(gens)|{m})
    if min(gens)!=m: return None
    dist=apery_from_gens(m,gens)
    w=dist[:] # w[0]=0? dist0=0, but Apéry residue0 =0 yes
    c=max(w)-m+1
    q=(c+m-1)//m
    rho=q*m-c
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s>=w[s%m]
    lim=c+m
    S=[s for s in range(lim) if inS(s)]
    P=[]
    for s in S:
        if s==0: continue
        dec=False
        for a in S:
            if a<=0: continue
            if a>=s: break
            if inS(s-a): dec=True; break
        if not dec: P.append(s)
    Pset=set(P)
    L=[s for s in S if s<c]
    n=sum(1 for p in P if p<c)
    D=[s for s in S if s>0 and s not in Pset]
    def inI(s,j): return j*m-rho <= s < (j+1)*m-rho
    dq=sum(1 for s in D if inI(s,q))
    p=[sum(1 for z in P if inI(z,j)) for j in range(q+2)]
    X=[s for s in S if s>0 and not inS(s-m)]
    Xj=[sum(1 for z in X if inI(z,j)) for j in range(q+2)]
    alpha=[Xj[j] for j in range(q)] + [Xj[q]-p[q]]
    W0=n*len(L)-q*dq+rho; W=len(P)*len(L)-c
    return dict(m=m,w=w,c=c,q=q,rho=rho,S=S,P=P,L=L,X=X,n=n,D=D,dq=dq,p=p,Xj=Xj,alpha=alpha,W0=W0,W=W,inS=inS)

def truncate_inv(inv):
    m=inv['m']; c=inv['c']; cT=c-m; inS=inv['inS']
    def inT(s):
        if s>=cT: return True
        return inS(s)
    # use dist? generic membership function
    from analyze import inv_from_membership
    return inv_from_membership(m,inT)

if __name__=='__main__':
    random.seed(1)
    Q=6
    found=0; bad=0; minres=None; count_inv=0
    for trial in range(5000):
        m=random.randint(8,60)
        e=random.randint(2,10)
        # pick generators in [m+1,6m] weighted to yield q6
        gens=[m]
        for _ in range(e):
            gens.append(random.randint(m+1,6*m))
        from math import gcd
        g=0
        for z in gens: g=gcd(g,z)
        if g!=1: continue
        inv=inv_from_gen(m,gens)
        if not inv or inv['q']!=Q or inv['p'][5]!=0 or inv['n']<4: continue
        count_inv+=1
        T=truncate_inv(inv)
        if T['q']!=5: continue
        res=(inv['W0']-T['W0'])+Phi(5,T['n'])-Phi(6,inv['n'])
        if minres is None or res<minres[0]: minres=(res,m,inv['p'][1:6],inv['n'],inv['W0'],T['W0'],inv['alpha'],T['alpha'],inv['rho'])
        if res<0:
            bad+=1
            if bad<10: print('BAD',res,m,inv['p'][1:6],inv['n'],inv['W0'],T['W0'])
        found+=1
    print('valid',count_inv,'bad',bad,'minres',minres)
