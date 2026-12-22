from math import gcd
from n2fast import wvec, N_count, eval_case

minW = {}
neg = []
cnt=0
for m in range(3, 31):
    for x in range(m+1, 12*m):
        if x % m == 0: continue
        w = wvec(m,x)
        mx = max(v for v in w if v is not None)
        for q in range(4, 15):
            for c in range((q-1)*m+1, q*m+1):
                if c <= x or c > mx: continue
                r = eval_case(m,x,c)
                if r is None: continue
                G, qq, rho, L, dq, W0 = r
                cnt+=1
                if q not in minW or W0 < minW[q][0]:
                    minW[q] = (W0, m, x, c, rho, L, dq, G)
                if W0 < 0: neg.append((W0,m,x,c,q,rho))
print("cases",cnt,"negative W0 count", len(neg))
if neg: print(sorted(neg)[:20])
for q in sorted(minW): print(q, minW[q])
