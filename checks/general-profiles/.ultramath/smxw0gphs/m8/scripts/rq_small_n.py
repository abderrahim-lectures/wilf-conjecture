"""Min truncation defect R_q = (n-1)C - q*alpha_q + C(n+q-3,q-1) for small n, q=8..11, p_{q-1}=0."""
import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv
from math import comb
from collections import defaultdict

for q0 in [8, 9, 10]:
    mmax = 8 if q0 <= 9 else 7
    best = defaultdict(lambda: (10**9, None))
    gmin = defaultdict(lambda: (10**9, None))
    for m in range(3, mmax+1):
        for x in gen_kunz(m, q0, depth=q0):
            iv = inv(m, x)
            if iv['p'][q0-1] != 0: continue
            n = iv['n']
            if n > 5: continue
            C = sum(iv['alpha'][0:q0]); aq = iv['alpha'][q0]
            R = (n-1)*C - q0*aq + comb(n+q0-3, q0-1)
            G = iv['W0'] - (n*n - comb(n+q0-2, q0-1))
            if R < best[n][0]: best[n] = (R, (m, tuple(iv['p'][1:q0]), tuple(iv['alpha']), iv['rho'], G))
            if G < gmin[n][0]: gmin[n] = (G, (m, tuple(iv['p'][1:q0]), tuple(iv['alpha']), iv['rho'], R))
    print(f"q={q0}, m<={mmax}:")
    for n in sorted(best):
        print(f"   n={n}: min R_q = {best[n][0]:6d} (G there = {best[n][1][4]});  min G_q = {gmin[n][0]:6d} (R there = {gmin[n][1][4]})  ex={best[n][1][:3]}")
