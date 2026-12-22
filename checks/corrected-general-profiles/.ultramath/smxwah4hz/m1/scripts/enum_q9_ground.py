#!/usr/bin/env python3
"""Exact streaming enumeration of depth-9 Kunz vectors for small multiplicity m.
Computes invariants from definitions (Apéry/Kunz), checks W0 >= Phi_9(n), and
records exact per-profile/cell minima of G_9. Pure integers, no floats."""
import sys, json, time
from math import comb
from fractions import Fraction as F
from collections import defaultdict

def gen_kunz_maxq_streaming(m, q):
    """Yield all Kunz vectors (x_1,...,x_{m-1}) with 1<=x_i<=q and max=q
    satisfying Kunz inequalities. Streaming version of gen_depth."""
    x = [0]*m
    def rec(i):
        if i == m:
            if max(x[1:]) == q:
                yield tuple(x[1:])
            return
        for v in range(1, q+1):
            x[i] = v
            good = True
            for a in range(1, i//2+1):
                if x[a] + x[i-a] < v:
                    good = False; break
            if not good: continue
            for a in range(1, i+1):
                s = a + i
                if s >= m and x[a] + v + 1 < x[s-m]:
                    good = False; break
            if good:
                yield from rec(i+1)
        x[i] = 0
    yield from rec(1)

def invariants(x, m, q=9):
    w = [0]*m
    for i in range(1, m):
        w[i] = i + m*x[i-1]
    maxw = max(w)
    c = maxw - m + 1
    rho = q*m - c
    wset = set(w)
    # decomposable Apéry elements: w_i = w_j + w_k with j,k>=1
    D = set()
    for j in range(1, m):
        wj = w[j]
        for k in range(1, m):
            s = wj + w[k]
            if s in wset:
                D.add(s)
    P = [m] + [w[i] for i in range(1, m) if w[i] not in D]
    P.sort()
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if p >= c)
    dq = m - pq
    # |L| from formula or direct: sum_{i=0}^{q-1} (q-i) alpha_i; compute alpha
    # alpha_i = |X cap I_i| for i=0..q-1; X={0,w_1..w_{m-1}}
    alpha = [0]*(q+1)
    Xset = wset
    for xx in Xset:
        j = (xx + rho)//m
        # interval I_j = [jm-rho,(j+1)m-rho)
        # check
        if j <= q:
            alpha[j] += 1
    alpha_q = sum(1 for xx in Xset if xx in D and (xx+rho)//m == q)
    C = sum(alpha[:q])
    L = sum((q-i)*alpha[i] for i in range(q))
    assert dq == sum(alpha[:q]) + alpha_q, (m,x,dq,alpha,alpha_q,D)
    W0 = n*L - q*dq + rho
    Phi = n*n - comb(n+q-2, q-1)
    G = W0 - Phi
    # profile p_1..p_{q-1} (P cap L levels)
    p = [0]*(q-1)
    for pp in P:
        if pp < c:
            j = (pp + rho)//m
            if 1 <= j <= q-1:
                p[j-1] += 1
            else:
                raise RuntimeError("profile level out of range")
    assert sum(p) == n, (p,n)
    return dict(m=m,x=x,c=c,rho=rho,n=n,p=tuple(p),L=L,W0=W0,Phi=Phi,G=G,dq=dq)

def cell_of(rho, m, q=9):
    # Farey breakpoints order q-1 = 8
    # cell: closed point if alpha is breakpoint a/b with b<=8, else open interval
    from math import gcd
    g = gcd(rho, m)
    a, b = rho//g, m//g
    if b <= 8:
        return (f"{a}/{b}", f"{a}/{b}", 0, F(a,b))
    # find Farey neighbors of a/b in F_8
    best_lo = F(0); best_hi = F(1)
    for den in range(1, 9):
        # largest fraction <= a/b with den
        num = (a*den)//b
        f = F(num, den)
        if f <= F(a,b) and f > best_lo: best_lo = f
        num2 = (a*den + b - 1)//b
        f2 = F(num2, den)
        if f2 >= F(a,b) and f2 < best_hi: best_hi = f2
    return (str(best_lo), str(best_hi), 1, best_lo)

def main():
    mlo = int(sys.argv[1]) if len(sys.argv)>1 else 3
    mhi = int(sys.argv[2]) if len(sys.argv)>2 else 10
    out = {}
    for m in range(mlo, mhi+1):
        t = time.time(); cnt = 0; neg = 0
        minby = {}
        minpc = {}
        for x in gen_kunz_maxq_streaming(m, 9):
            cnt += 1
            inv = invariants(x, m, 9)
            n = inv['n']; G = inv['G']
            if G < 0:
                neg += 1
                if neg <= 20:
                    print("VIOLATION", m, x, inv, flush=True)
            key = n
            if key not in minby or G < minby[key][0]:
                minby[key] = (G, inv['W0'], inv['rho'], inv['p'], x)
            cl = cell_of(inv['rho'], m)[:3]
            key2 = (inv['p'], cl)
            if key2 not in minpc or G < minpc[key2][0]:
                minpc[key2] = (G, inv['W0'], inv['rho'], m, x)
        print(f"m={m} count={cnt} neg={neg} time={time.time()-t:.1f}s", flush=True)
        print("  min by n:", {k:minby[k][0] for k in sorted(minby)}, flush=True)
        out[m] = dict(count=cnt, neg=neg,
                      minby={str(k): minby[k] for k in minby},
                      minpc={str(k): minpc[k] for k in minpc})
    json.dump(out, open(f"certs/ground_m{mlo}_{mhi}.json","w"), indent=0)

if __name__ == "__main__":
    main()
