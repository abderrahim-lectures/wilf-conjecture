import sys
from itertools import combinations
from ns_tools import concentrated_q4

mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
best = {}
for m in range(3, mmax+1):
    for K in range(2, kmax+1):
        for alpha in range((m+1)//2, m):
            start = max(alpha+1, (m+alpha+1)//2)
            if start >= m: continue
            for rest in combinations(range(start, m), K-1):
                Delta = (alpha,) + rest
                beta = rest[-1]
                for rho in range(0, m-beta):
                    inv = concentrated_q4(m, rho, Delta)
                    if inv is None: continue
                    a=inv['alpha']
                    score = (a[3], a[4], -inv['W0'])
                    key=K
                    if key not in best or score > best[key][0]:
                        best[key]=(score, m, rho, Delta, a, inv['W0'], inv['L'], inv['pq'])
for k in sorted(best): print(k, best[k])
