import sys, itertools
from n5lib import apery_dist, lexmin_vec, kappa

def walk_levels(m, p):
    dist = apery_dist(m, p)
    W=[]
    for r in range(m):
        A=dist[r]
        x=lexmin_vec(A,p) if A>0 else (0,0,0,0)
        W.append((x,A,kappa(x,p,m)))
    return W

def level4_slack(m, p):
    W = walk_levels(m, p)
    B={}
    for (x,A,k) in W: B.setdefault(A//m, []).append((A%m, k))
    k=4
    if k not in B: return None
    M0 = k*m-1
    phi3 = sum((M0-A)//m - kk for (x,A,kk) in W if A <= M0)
    R = set()
    for j in range(4):
        for (s,kk) in B.get(j,[]): R.add(s)
    worst=10**9
    for (r,kr) in B[4]:
        if kr==0: continue
        Kb = sum(kk for (s,kk) in B[4] if s<r)
        h = sum(1 for s in R if s<r)
        worst=min(worst, phi3 + h - Kb - kr - 1)
    return worst, phi3

if __name__ == "__main__":
    mmax = int(sys.argv[1]) if len(sys.argv)>1 else 9
    from itertools import combinations, product
    worstall = None
    for m in range(5, mmax+1):
        cnt=0; wm=None
        for rs in combinations(range(1,m), 4):
            for a in product((1,2,3,4), repeat=4):
                p = sorted(a[i]*m + rs[i] for i in range(4))
                # ensure distinct residues (sorted p may reorder)
                if len({q % m for q in p}) < 4: continue
                g = m
                import math
                for q in p: g = math.gcd(g, q % m)
                if g != 1: continue
                out = level4_slack(m, p)
                if out is None: continue
                cnt += 1
                if wm is None or out[0] < wm[0]: wm = (out[0], tuple(p), out[1])
                if worstall is None or out[0] < worstall[0]: worstall = (out[0], m, tuple(p))
        print("m",m,"configs",cnt,"min level4 slack",wm, flush=True)
    print("worst", worstall)
