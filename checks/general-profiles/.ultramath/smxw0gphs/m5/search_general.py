#!/usr/bin/env python3
"""Search actual semigroups S=<m, l_i*m+b_i> U [c,inf) for target violation."""
from math import comb
from itertools import combinations_with_replacement, product
from functools import lru_cache

def phi(q,n):
    tot = comb(n,3) if n>=3 else 0
    for r in range(4,q):
        if n+r-2>=r: tot += comb(n+r-2,r)
    return -tot

def invs(q, rho, levels, offsets, m):
    c = q*m - rho
    xs = [levels[i]*m + offsets[i] for i in range(len(levels))]
    # ensure in correct intervals I_j=[jm-rho,(j+1)m-rho)
    for i,x in enumerate(xs):
        if not (levels[i]*m - rho <= x < (levels[i]+1)*m - rho):
            return None
    limit = c + m
    # enumerate multisets of xs with sum < limit; record best per residue and minimal length info
    best = {0:0}
    # also record for each value whether representable with >=2 terms and single
    # Use DFS over sorted xs
    xs_sorted = sorted(xs)
    # map value -> min length? just set of values reached with at least 2 terms
    reached2 = set()
    # DFS all multisets
    vals_by_len = {0: {0}}
    def dfs(start, total, length):
        if total >= limit: return
        rr = total % m
        if rr not in best or total < best[rr]:
            best[rr] = total
        if length >= 2:
            reached2.add(total)
        for i in range(start, len(xs_sorted)):
            nt = total + xs_sorted[i]
            if nt >= limit: break
            dfs(i, nt, length+1)
    dfs(0,0,0)
    # X per residue
    # alpha counts minimal sums by level; note X[r] could be top rep if no sum
    alpha = [0]*(q+1)
    alpha[0] = 1  # residue0 best0
    for r,v in best.items():
        if v == 0: continue
        j = (v + rho)//m
        if 0 <= j <= q-1:
            alpha[j] += 1
    # alpha_q = minimal sums in I_q that are decomposable = minimal sums in I_q
    # since sums of >=2 xs (no x_i below c), any best sum in I_q is decomposable
    for r,v in best.items():
        if v == 0: continue
        j = (v + rho)//m
        if j == q:
            alpha[q] += 1
    # profile PcapL: m plus xs that are Apéry minimal and not in reached2
    PcapL = [m]
    for x in xs:
        r = x % m
        if best.get(r) == x and x not in reached2:
            PcapL.append(x)
    PcapL = sorted(set(PcapL))
    # levels of generators
    prof = [0]*(q-1)
    for p in PcapL:
        if p < c:
            j = (p + rho)//m
            if 1 <= j <= q-1:
                prof[j-1] += 1
    n = len(PcapL)
    if n != sum(prof):
        # primitive generator below c should be counted; all PcapL <c? xs<c as levels<=q-1
        pass
    dq = sum(alpha)
    Llen = sum((q-i)*alpha[i] for i in range(q))
    W0 = n*Llen - q*dq + rho
    G = W0 - phi(q,n)
    return dict(m=m,c=c,q=q,rho=rho,levels=levels,offsets=offsets,xs=sorted(xs),
                alpha=alpha,dq=dq,Llen=Llen,n=n,profile=tuple(prof),PcapL=PcapL,W0=W0,G=G,
                cminus1_inS=(best.get((c-1)%m, 10**30) <= c-1))

if __name__=='__main__':
    # quick tests
    for q in [4,5]:
        r=invs(q,0,[1,1],[1,2],100)
        print(q,r)
