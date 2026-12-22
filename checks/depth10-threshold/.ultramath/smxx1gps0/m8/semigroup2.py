import heapq
from collections import Counter
from fractions import Fraction as F

def analyze_fast(m, gens, c, assume_primitives=None):
    """S = <m, gens> union [c, inf), gens are assumed minimal generators below c and >m.
    Compute Apéry via Dijkstra of <m, gens>, truncated by [c,inf)."""
    gens = [g for g in gens if g < c]
    # Dijkstra for <m, gens>
    dist = [None]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,r = heapq.heappop(pq)
        if d != dist[r]: continue
        for g in gens:
            nd = d+g; nr = nd % m
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd; heapq.heappush(pq,(nd,nr))
    # truncate
    X = []
    for r in range(m):
        x1 = c + ((r-c) % m)
        x = min(dist[r], x1)
        X.append(x)
    ctrue = max(X) - m + 1
    assert ctrue == c, (ctrue, c)
    q = (c+m-1)//m
    rho = q*m - c
    P = [m] + gens if assume_primitives is None else assume_primitives
    p = [0]*(q+1)
    for x in P:
        j = (x+rho)//m
        p[j] += 1
    n = sum(p[1:q])
    Lp = sum((j-1)*p[j] for j in range(1,q))
    al = Counter()
    for x in X:
        j = (x+rho)//m
        al[j] += 1
    Lsize = sum((q-i)*al.get(i,0) for i in range(q))
    dq = m - p[q]
    W0 = n*Lsize - q*dq + rho
    b = {}
    for j in range(2,q):
        b[j] = al.get(j,0) - p[j]
    b[q] = al.get(q,0) - p[q]
    W0rho = n*(n-1)*(q-1) - n*Lp + sum((n*(q-j)-q)*b.get(j,0) for j in range(2,q+1))
    assert W0 == W0rho + rho
    return dict(m=m,c=c,q=q,rho=rho,n=n,Lp=Lp,p=p[1:q],p_q=p[q],W0=W0,W0rho=W0rho,b=b,al=dict(al),X=X)

def construct_all_level2(q,n,m,delta_num=1,delta_den=None,B=None):
    """Construct candidate with n-1 generators at level 2, offsets B^l, alpha=1-delta."""
    if delta_den is None: delta_den = 2*(q-2)
    if B is None: B = q+1
    # need m divisible by delta_den
    assert m % delta_den == 0
    delta = F(1, delta_den)
    alpha = 1 - delta
    rho = int(alpha*m)
    assert rho == alpha*m
    c = q*m - rho
    gens = [ (2-alpha)*m + B**l for l in range(n-1) ]
    gens = [int(x) for x in gens]
    return m, gens, c, rho

if __name__=='__main__':
    tests=[(1200,[1315,1323,1335],10875),(88,[91,98],795),(31,[36,37],160),(21,[23],233)]
    for m,gens,c in tests:
        r=analyze_fast(m,gens,c)
        print(m,r['q'],r['n'],r['W0rho'],r['p'])
    # try n=4,q=10
    for m in [1600, 3200, 8000, 16000]:
        m,gens,c,rho = construct_all_level2(10,4,m,delta_den=32,B=11)
        r=analyze_fast(m,gens,c)
        print('n4',m,gens,c,'->',r['q'],r['n'],r['W0rho'],r['p'], 'expected',4-__import__('math').comb(12,9))
        if r['W0rho']==-216: break
