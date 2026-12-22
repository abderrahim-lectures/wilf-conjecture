"""Exact invariants of a numerical semigroup from generators + tail [c_tail,inf)."""
import heapq

def apery_from_gens(gens):
    gens=sorted(set(gens)); m=gens[0]
    dist=[None]*m; dist[0]=0; pq=[(0,0)]
    steps=[g for g in gens if g%m!=0]
    while pq:
        d,r=heapq.heappop(pq)
        if dist[r]!=d: continue
        for g in steps:
            nr=(r+g)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    if any(x is None for x in dist): raise ValueError("gcd!=1")
    return dist

def apery_from_gens_tail(gens, c_tail):
    gens=sorted(set(gens)); m=gens[0]
    dist=apery_from_gens(gens)
    for r in range(m):
        wt = c_tail + ((r - c_tail) % m)
        if wt < dist[r]: dist[r]=wt
    return dist

def invariants_from_apery(w, gens_hint=None):
    m=len(w); assert w[0]==0
    c=max(w)-m+1; q=-(-c//m); rho=q*m-c
    assert 0<=rho<m
    ap=set(w)
    # decomposability of an Apéry element x: x = w[a]+w[b] with a,b in 1..m-1
    # (or x=m is primitive; x=0 not)
    def is_dec(x):
        if x==0: return False
        if x==m: return False
        # check pair among Apéry values excluding 0
        vals=[z for z in ap if z!=0 and z<x]
        # w[a]+w[b]=x
        for u in vals:
            if x-u in ap and x-u>0 and (x-u)!=0:
                # need u=x-u allowed (a=b) fine
                return True
        return False
    # P: m plus Apéry elements not decomposable (all Apéry x have x>=? excluding 0)
    P=[m]
    for r in range(1,m):
        x=w[r]
        if x!=m and not is_dec(x):
            P.append(x)
    P=sorted(set(P))
    # L count: S cap [0,c)
    L=0
    for r in range(m):
        wr=w[r]
        if wr<c:
            L += (c-1-wr)//m + 1
    n=0; pq_count=0; pj=[0]*(q-1)
    for x in P:
        if x<c:
            n+=1
            lev=(x+rho)//m
            assert 1<=lev<=q-1, (m,c,q,rho,x,lev,P)
            pj[lev-1]+=1
        elif x < c+m:
            pq_count+=1
    Lp=sum(j*pj[j] for j in range(q-1))
    d_q=m-pq_count
    W0=n*L - q*d_q + rho
    W0r=n*L - q*d_q
    e=len(P); W=e*L-c
    return dict(m=m,c=c,q=q,rho=rho,n=n,pq=pq_count,L=L,W0=W0,W0r=W0r,Lp=Lp,W=W,
                P=P,p=tuple(pj),w=w,d_q=d_q)

def invariants_from_gens(gens):
    return invariants_from_apery(apery_from_gens(gens))

def invariants_from_gens_tail(gens, c_tail):
    return invariants_from_apery(apery_from_gens_tail(gens, c_tail))

if __name__=='__main__':
    tests=[([24,76,79,81],220,(-6,10,4,20)),
           ([88,91,98],795,(-52,10,3,85)),
           ([106,112,117],1065,(-63,11,3,101)),
           ([126,133,138],1393,(-75,12,3,119)),
           ([21,23],233,(-10,12,2,19)),
           ([13,66,69,71],130,(0,10,4,0))]
    for gens,c,exp in tests:
        inv=invariants_from_gens_tail(gens,c)
        print(gens, inv['c'], inv['q'], inv['n'], inv['rho'], inv['W0r'], inv['p'], 'expected',exp)
