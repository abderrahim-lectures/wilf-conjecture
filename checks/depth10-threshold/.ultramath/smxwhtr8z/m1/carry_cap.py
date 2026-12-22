from math import comb
from functools import lru_cache

def interval_len(lo, hi):
    # number integers in [lo,hi)
    return max(0, hi-lo)

def carry_capacity(q, b, j, rho, m):
    """Upper bound on decomposable Apery elements at level j (2<=j<=q)
    using multisets of >=2 primitives from levels 1..q-1 with b[i] counts.
    Exact integer bound; valid for all semigroups (m,rho actual)."""
    levels=[i for i in range(1,q) if b.get(i,0)>0]
    total=0
    # enumerate count vectors for r=2..q
    def gen(idx, rem, cur, sumlevel, prod):
        nonlocal total
        if idx==len(levels):
            if rem==0:
                r=sum(cur.values())
                if r>=2:
                    c = j - sumlevel
                    # S in [c*m-rho, (c+1)*m-rho) and [-r*rho, r*(m-rho))
                    lo=max(c*m - rho, -r*rho)
                    hi=min((c+1)*m - rho, r*(m-rho))
                    L=interval_len(lo,hi)
                    if L>0:
                        total += min(prod, L)
            return
        i=levels[idx]
        for cnt in range(rem+1):
            cur[i]=cnt
            # multiset count for cnt copies from b[i] primitives
            mult=comb(b[i]+cnt-1,cnt) if cnt>0 else 1
            gen(idx+1, rem-cnt, cur, sumlevel+i*cnt, prod*mult)
        cur.pop(i,None)
    for r in range(2,q+1):
        gen(0,r,{},0,1)
    return total
