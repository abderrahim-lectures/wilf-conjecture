from math import gcd
from fractions import Fraction as Fr
from n2fast import wvec, N_count, eval_case

def formula(m, x, c):
    """W_0 = q*a - 2*sum_{b<a} floor(b*alpha+beta) + beta*m, alpha=x/m, beta=rho/m, a = a_q = |<m,x> cap I_q|"""
    q = -(-c//m); rho = q*m - c
    alpha = Fr(x, m); beta = Fr(rho, m)
    e = m // gcd(x, m)
    # a_q = #{b in [0,e-1] : b*x < (q+1)*m - rho}
    a = sum(1 for b in range(e) if b*x < (q+1)*m - rho)
    S = sum((b*x + rho)//m for b in range(a))
    W0 = q*a - 2*S + rho
    return W0, a, e

bad = 0; tested = 0
worst = None
for m in range(3, 25):
    for x in range(m+1, 12*m):
        if x % m == 0: continue
        w = wvec(m,x); mx = max(v for v in w if v is not None)
        for q in range(3, 12):
            for c in range((q-1)*m+1, q*m+1):
                if c <= x or c > mx: continue
                r = eval_case(m,x,c)
                if r is None: continue
                G, qq, rho, L, dq, W0 = r
                W0f, a, e = formula(m,x,c)
                tested += 1
                if W0f != W0:
                    bad += 1
                    if bad < 10: print("MISMATCH", m,x,c,q, W0, W0f, a, e)
                if worst is None or W0 < worst[0]: worst = (W0, m, x, c, q, rho)
print("tested", tested, "bad", bad, "min W0", worst)
