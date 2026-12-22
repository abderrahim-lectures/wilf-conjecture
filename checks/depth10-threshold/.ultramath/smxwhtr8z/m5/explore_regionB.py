import sys
from itertools import combinations
from ns_tools import concentrated_q4

def regionB(Delta):
    a, b = min(Delta), max(Delta)
    return 2*a >= m_global and 2*b >= m_global + a

mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
stats = {}
worst = []
for m in range(3, mmax+1):
    m_global = m
    for K in range(2, kmax+1):
        # alpha >= ceil(m/2) (region B), beta >= ceil((m+alpha)/2)
        # Delta subset [ceil(m/2), m-1] (rho>=0 => d <= m-rho-1 <= m-1)
        for alpha in range((m+1)//2, m):
            start = max(alpha+1, (m+alpha+1)//2)
            if start >= m: continue
            pool = range(start, m)
            for rest in combinations(pool, K-1):
                Delta = (alpha,) + rest
                beta = rest[-1]
                # need 2beta >= m+alpha, true by start; 2alpha>=m true
                for rho in range(m):
                    # need Delta subset [1, m-rho-1] => rho <= m-1-beta
                    if rho > m-1-beta: continue
                    inv = concentrated_q4(m, rho, Delta)
                    if inv is None: continue
                    key = K
                    s = stats.setdefault(key, [0,0,0,0,0,None])
                    s[0]+=1
                    if inv['W0']<0: s[1]+=1
                    if inv['W']<0: s[2]+=1
                    if inv['alpha'][3]>s[3]: s[3]=inv['alpha'][3]
                    if inv['alpha'][4]>s[4]: s[4]=inv['alpha'][4]
                    if s[5] is None or inv['W0']<s[5][0]:
                        s[5]=(inv['W0'], m, rho, Delta, inv['alpha'])
                    if inv['W0']<0 and len(worst)<20:
                        worst.append((inv['W0'],m,rho,Delta,inv['alpha'],inv['L'],inv['pq'],inv['W']))
print("K: count, negW0, negW, max_a3, max_a4, minW0 tuple")
for k in sorted(stats): print(k, stats[k])
print("worst neg:", worst[:20])
