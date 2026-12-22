"""Corrected bound (only constraints r<=6, s<=5, 2r+s>=7 are used)."""
from math import comb
from collections import defaultdict

def phi6(n):
    return -comb(n,3) - comb(n+2,4) - comb(n+3,5)

def bound_general(p):
    """p = (m0,m1,m2,m3) counts of B-elements of excess 0,1,2,3."""
    n = sum(p)+1
    sig = sum(i*p[i] for i in range(4))
    w = {j: n*(6-j)-6 for j in range(2,7)}
    dp = {(0,0): 1}
    for eps, cnt in enumerate(p):
        ndp = defaultdict(int)
        for (r,ss), v in dp.items():
            for k in range(0, 8):
                if k>0 and cnt==0: break
                ways = comb(cnt+k-1,k) if k>0 else 1
                ndp[(r+k, ss+eps*k)] += v*ways
        dp = ndp
    tot = 5*n*(n-1) - n*sig
    for (r,ss), cnt in dp.items():
        if r < 2 or r > 6 or ss > 5: continue
        if 2*r + ss < 7: continue
        Lmax = min(6, 2*r - 1 + ss)
        ww = w[Lmax]
        if ww < 0: tot += ww*cnt
    return tot

if __name__ == "__main__":
    print("p1=1 (m0=0), all (s,t,u):")
    for n in range(1, 16):
        best=None
        for s in range(0,n):
            for t in range(0,n-s):
                u = n-1-s-t
                p=(0,s,t,u)
                b=bound_general(p); sl=b-phi6(n)
                if best is None or sl<best[0]: best=(sl,s,t,u,b)
        print(f" n={n:2d} worst slack={best[0]:8d} at (s,t,u)=({best[1]},{best[2]},{best[3]}) bound={best[4]}")
    print("all profiles n<=10: count of failures")
    for n in range(2,11):
        fails=[]
        for m0 in range(0,n):
            for s in range(0,n-m0):
                for t in range(0,n-m0-s):
                    u=n-1-m0-s-t
                    b=bound_general((m0,s,t,u))
                    if b < phi6(n): fails.append((m0,s,t,u))
        print(f" n={n:2d} failures={len(fails)}  (m0=0 failures: {sum(1 for f in fails if f[0]==0)})")
