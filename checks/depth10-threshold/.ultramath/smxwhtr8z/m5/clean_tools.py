from itertools import combinations

def build_Sinf(m, Delta, limit):
    """Return boolean array membership of <m, m+Delta> up to limit (exclusive)."""
    gens=[m]+[m+d for d in Delta]
    reach=1
    mask=(1<<limit)-1
    while True:
        nxt=reach
        for g in gens:
            nxt |= (reach<<g)
        nxt &= mask
        if nxt==reach: break
        reach=nxt
    return reach

def clean_ok(m, rho, Delta, r):
    """Check conditions (A)-(D) of Theorem 3.1 for q=2r. Also return invariants."""
    D=sorted(Delta)
    K=len(D)
    a,b=D[0],D[-1]
    # (A)
    for s in range(1,r+1):
        if not ((s-1)*m - rho <= s*a and s*b < s*m - rho):
            return None
    # (B)
    if not ((r-1)*m - rho <= (r+1)*a and (r+1)*b < r*m - rho):
        return None
    c = 2*r*m - rho
    limit = c  # need S_inf membership below c
    reach = build_Sinf(m, D, limit)
    def inSinf(x):
        return x>=0 and ((reach>>x)&1)==1
    # compute sDelta sets
    sDelta=[None]*(r+2)
    cur={0}
    for s in range(1,r+2):
        cur={x+d for x in cur for d in D}
        sDelta[s]=cur
    # (C)
    for s in range(1,r+2):
        for sig in sDelta[s]:
            if inSinf((s-1)*m + sig):
                return None
    # (D)
    if inSinf(c-1):
        return None
    # invariants
    L = 2*r + sum((2*r-(2*s-1))*len(sDelta[s]) for s in range(1,r+1))
    Ssum = 1 + sum(len(sDelta[s]) for s in range(1,r+2))
    pq = m - Ssum
    e = K+1+pq
    W0 = (K+1)*L - 2*r*(m-pq) + rho
    W = e*L - c
    return dict(m=m,rho=rho,r=r,K=K,Delta=tuple(D),L=L,pq=pq,e=e,W0=W0,W=W,
                sd=[0]+[len(sDelta[s]) for s in range(1,r+2)])
