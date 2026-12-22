"""Exact numerical semigroup utilities (integers only)."""
from math import comb
from functools import lru_cache

def apery_from_gens(gens):
    """gens: iterable of positive ints, multiplicity m=min. Return list w[0..m-1] (min element in S per residue; None if not numerical)."""
    gens = sorted(set(gens))
    m = gens[0]
    # Dijkstra over residues mod m, edges add g for g in gens
    import heapq
    INF = 10**18
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,r = heapq.heappop(pq)
        if d != dist[r]: continue
        for g in gens:
            nr = (r+g) % m
            nd = d+g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq,(nd,nr))
    if any(v>=INF for v in dist):
        return None
    return dist

def kunz_to_apery(x):
    """x list x_1..x_{m-1}; returns w[0..m-1] with w[0]=0, w[i]=i+m*x_i."""
    m = len(x)+1
    w = [0]*m
    for i in range(1,m):
        w[i] = i + m*x[i-1]
    return w

def apery_to_kunz(w):
    m = len(w)
    return [(w[i]-i)//m for i in range(1,m)]

def is_valid_kunz(x):
    m = len(x)+1
    xx = [0]+list(x)
    for i in range(1,m):
        if xx[i] < 1: return False
    for i in range(1,m):
        for j in range(1,m):
            s = i+j
            if s < m:
                if xx[i]+xx[j] < xx[s]: return False
            elif s > m:
                if xx[i]+xx[j]+1 < xx[s-m]: return False
            # s==m: xx[i]+xx[j]+1 >= xx[0]=0 always
    return True

def invariants_from_apery(w):
    """Given valid Apery list w (w[0]=0, w[r] = min S in residue r), compute everything."""
    m = len(w)
    W = max(w)
    c = W - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    assert 0 <= rho < m
    # S membership below c+m: s in S iff s >= w[s % m]
    # L = S cap [0,c)
    L_elems = [s for s in range(c) if s >= w[s % m]]
    Lset = set(L_elems)
    # minimal generators: s in S, s>0, no a,b in S+ with a+b=s
    # every s in S up to c+m-1; check decomposability
    # Use: s in P iff s in S\{0} and not exists t in S, 0<t<s, s-t in S.
    P = []
    # precompute S up to c+m
    Smax = c + m
    Sbool = [False]*(Smax+1)
    for s in range(Smax+1):
        if s >= w[s % m]:
            Sbool[s] = True
    for s in range(1, Smax+1):
        if not Sbool[s]: continue
        # decomposable iff exists t in S, 0<t<s, s-t in S
        # Since S closed under addition, s decomposable iff exists generator g < s with s-g in S
        # check t from m to s-m
        dec = False
        for t in range(m, s-m+1):
            if Sbool[t] and Sbool[s-t]:
                dec = True; break
        if not dec:
            P.append(s)
    # Apéry levels
    def level(s):
        # unique j with j*m - rho <= s < (j+1)*m - rho
        return (s + rho)//m
    X = sorted(w)
    Xset = set(X)
    Pset = set(P)
    # check P subset X except m? m not in X
    # levels
    p = [0]*(q)  # p[1..q-1]; p[0] unused
    for g in P:
        j = level(g)
        if g < c:
            assert 1 <= j <= q-1, (g,j,q,c,m,rho,P)
            p[j] += 1
        else:
            assert j == q, (g,j,q,c,m,rho,P)
    n = sum(p[1:q])
    # X_j
    alpha = [0]*(q+1)
    Xlev = [0]*(q+1)
    for x in X:
        j = level(x)
        Xlev[j] += 1
        if j <= q-1:
            alpha[j] += 1
        else:
            if x not in Pset:
                alpha[j] += 1
    # alpha[0] should be 1 (0 in X)
    assert alpha[0] == 1
    dq = sum(alpha)
    W0 = n*len(L_elems) - q*dq + rho
    Phi = phi(q,n)
    # beta table: exact r-sums of B=A\{m}= (P cap L)\{m}
    B = [g for g in P if g < c and g != m]
    # compute all sums of r elements of B with repetition up to c+m
    # exact length minimal
    minlen = {}
    # BFS/DP: set of sums reachable with exactly r; min r
    maxlev = q
    # use sets; r up to q
    cur = {0}
    exact = {}
    # sums > c+m not needed; Apéry candidates are in X cap [0,c+m)
    targets = set(Xset) | set()
    # Actually beta counts elements of X_j (X_q\P for j=q) that are in rB and no shorter.
    # We need exact r sums lying in X (except primitives? B itself is r=1)
    # do DP over multisets up to size q
    from itertools import combinations_with_replacement
    # dynamic sets
    sums_by_r = [set() for _ in range(q+1)]
    sums_by_r[0].add(0)
    for r in range(1,q+1):
        prev = sums_by_r[r-1]
        s = set()
        for v in prev:
            for b in B:
                nv = v+b
                if nv <= c+m: # only need <= c+m
                    s.add(nv)
        sums_by_r[r] = s
    beta = [[0]*(q+1) for _ in range(q+1)]
    for x in B:
        j = level(x)
        if x in Xset and 1 <= j <= q-1:
            beta[j][1] += 1
    for r in range(2,q+1):
        shorter = set()
        for s in range(0,r):
            shorter |= sums_by_r[s]
        exact_r = sums_by_r[r] - shorter
        for x in exact_r:
            if x in Xset and (x not in Pset or x>=c):
                # for x=c? X_q \ P: P set contains all P including P_q so x not in P
                j = level(x)
                if j == q and x in Pset:
                    continue
                if 1 <= j <= q:
                    beta[j][r] += 1
    # h_r^(w)
    beta_mat = beta
    T = [0]*(q+1)
    for r in range(1,q+1):
        T[r] = sum(beta[j][r] for j in range(r,q+1))
    h = [[0]*(q+1) for _ in range(q+1)]  # h[r][w]
    for r in range(1,q+1):
        for w in range(1,q-r+2):
            h[r][w] = sum(beta[j][r] for j in range(r, min(q, r+w-1)+1))
    # Delta
    conv = n*(n-1)*(q-1)
    sumterm = sum(-q*T[r] + n*sum(h[r][w] for w in range(1,q-r+1)) for r in range(2,q+1))
    Delta = conv + sumterm - Phi
    Lp = sum((j-1)*p[j] for j in range(1,q))
    return dict(m=m,c=c,q=q,rho=rho,W=W,alpha=alpha,p=p[1:q],n=n,L=len(L_elems),dq=dq,W0=W0,
                Phi=Phi,Delta=Delta,Lp=Lp,beta=beta,h=h,T=T,P=P,Lset=Lset,
                check_identity=(W0 == Phi + Delta + rho - n*Lp),
                Wilf=len(P)*len(L_elems)-c)

def phi(q,n):
    return -comb(n,3) - sum(comb(n+r-2,r) for r in range(4,q))

if __name__ == "__main__":
    # sanity: S=<3,5>
    w = apery_from_gens([3,5]); print("w",w)
    inv = invariants_from_apery(w)
    for k in ['m','c','q','rho','n','L','dq','W0','Phi','Delta','Lp','p','alpha','check_identity','W']:
        print(k, inv[k])
    print('beta', inv['beta'])
    print('T', inv['T'])
    print('h', inv['h'])
