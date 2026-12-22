import heapq
from collections import Counter
from fractions import Fraction as F
from math import comb

def apery_dist(m, gens):
    dist=[None]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nd=d+g; nr=nd%m
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def in_S0(x, dist, m):
    if x<0: return False
    if x==0: return True
    return dist[x%m] is not None and x>=dist[x%m]

def verify_semigroup(m, gens, c, verbose=True):
    gens=sorted(gens)
    q=(c+m-1)//m
    rho=q*m-c
    # minimality of gens: gen not in <m, other gens>
    for i,g in enumerate(gens):
        if m < g < 2*m and g % m != 0 and gens.count(g)==1:
            continue  # automatic: g-m in (0,m) not in S0
        others=[gens[j] for j in range(len(gens)) if j!=i]
        dist_o=apery_dist(m, others) if others else [None]*m
        if g%m==0 or (dist_o[g%m] is not None and dist_o[g%m]<=g):
            raise AssertionError(f"generator {g} not minimal")
        if g>=c or g<=m:
            raise AssertionError(f"generator {g} out of range")
    dist=apery_dist(m, gens)
    # c-1 not in S0
    assert not in_S0(c-1, dist, m), "c-1 in S0"
    # X
    X=[min(dist[r] if dist[r] is not None else 10**18, c + ((r-c)%m)) for r in range(m)]
    ctrue=max(X)-m+1
    assert ctrue==c, (ctrue,c)
    p=Counter()
    p[1]=1  # m
    for g in gens:
        p[(g+rho)//m]+=1
    n=sum(p.values())
    # check p only levels 1..q-1? gens<c so level <=q-1
    Lp=sum((j-1)*p[j] for j in p)
    al=Counter()
    for x in X:
        al[(x+rho)//m]+=1
    Lsize=sum((q-i)*al.get(i,0) for i in range(q))
    # b_j for 2<=j<=q-1
    b={}
    for j in range(2,q):
        b[j]=al.get(j,0)-p.get(j,0)
    # b_q via multiset sums of gens (no m) of size r=2..q-1 that are in X_q
    s=len(gens)
    sums_in_Xq=set()
    def rec(idx,r,val,vec):
        if idx==s:
            if r>=2 and val<c+m and val>=c:
                # check val in X: val-m not in S0
                if not in_S0(val-m, dist, m):
                    sums_in_Xq.add(val)
            return
        for nu in range(0,q): # size up to q-1
            if r+nu>q-1: break
            rec(idx+1, r+nu, val+nu*gens[idx], vec+[nu])
    rec(0,0,0,[])
    b[q]=len(sums_in_Xq)
    # also check b_j for j<q equals multiset sums count? optional
    W0rho=n*(n-1)*(q-1)-n*Lp+sum((n*(q-j)-q)*b.get(j,0) for j in range(2,q+1))
    # direct W0 using d_q = m - p_q, p_q = |X_q|-b_q
    Xq_count=al.get(q,0)
    pq_top=Xq_count-b[q]
    dq=m-pq_top
    W0=n*Lsize - q*dq + rho
    assert W0==W0rho+rho, (W0,W0rho+rho)
    if verbose:
        print(f"m={m} c={c} q={q} rho={rho} n={n} Lp={Lp} |L|={Lsize} dq={dq} pq={pq_top}")
        print(f"  b={dict(sorted(b.items()))} W0rho={W0rho} W0={W0}")
    return dict(m=m,c=c,q=q,rho=rho,n=n,Lp=Lp,b=b,W0rho=W0rho,W0=W0,al=dict(al),p=dict(p))

if __name__=='__main__':
    verify_semigroup(88,[91,98],795)
    verify_semigroup(31,[36,37],160)
    verify_semigroup(21,[23],233)
    verify_semigroup(1600,[1651,1661,1771],14450)
