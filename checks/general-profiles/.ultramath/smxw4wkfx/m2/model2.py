from fractions import Fraction
from math import comb

def data(q, n, u, sigma):
    B = {r: comb(n+r-2, r) for r in range(2, q+1)}
    s = {}
    for r in range(2, q+1):
        if r + r*u + sigma >= q+1:   # x >= c+m -> not Apery
            continue
        sr = r + (r*u+sigma).numerator // (r*u+sigma).denominator
        if sr > q: continue
        s[r] = sr
    A = (q-1)*(n-1) + sum((q - s[r])*B[r] for r in s)
    D = sum(B[r] for r in s)
    Dlt = sum(B[r] for r in s if s[r] <= q-1)
    aq = sum(B[r] for r in s if s[r] == q)
    C = comb(n+q-2, q-1)
    G = n*A - q*D + C - n*n
    R = (n-1)*(n + Dlt) - q*aq + comb(n+q-3, q-1)
    return G, R, s, A, D, aq

for (q,n) in [(8,8),(8,7),(8,6),(8,5),(8,4),(8,3),(9,9),(9,8),(9,7),(10,10),(12,5),(12,11)]:
    bestG = None; bestR = None
    N = 90
    for a in range(0, N+1):
        for b in range(0, N+1):
            u = Fraction(a, N); sg = Fraction(b, N)
            if u + sg >= 1: continue
            G, R, s, A, D, aq = data(q,n,u,sg)
            if bestG is None or G < bestG[0]: bestG = (G,u,sg,s)
            if bestR is None or R < bestR[0]: bestR = (R,u,sg,s)
    print(f"q={q} n={n}: minG={bestG[0]} at u={bestG[1]} sig={bestG[2]} levels={list(bestG[3].values())}")
    print(f"          minR={bestR[0]} at u={bestR[1]} sig={bestR[2]} levels={list(bestR[3].values())}")
