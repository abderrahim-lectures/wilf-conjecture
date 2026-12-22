"""Exact verification of every step of the n=2 proof (integers only)."""
from math import gcd, comb

def check(m, x, c):
    """Return (ok, detail). S = <m,x> u [c,inf) with m<x<c, x not multiple of m."""
    q = -(-c//m); rho = q*m - c
    g = gcd(x, m); e = m//g
    Lb = [(b*x + rho)//m for b in range(e)]
    a = sum(1 for v in Lb if v <= q)
    W0 = q*a - 2*sum(Lb[:a]) + rho
    assert W0 == 2*sum(max(0,q-v) for v in Lb) - q*a + rho
    # Step 6: |L| = sum_{b<a}(q-Lb) ; d_q = a
    # Step 7: T = m(q+1) - (a-1)x - rho ; s_b = bx+rho-m*Lb
    T = m*(q+1) - (a-1)*x - rho
    assert T >= 1, ("T<1", m,x,c,T)
    if a < e:
        assert T <= x, ("T>x", m,x,c,T,x)
    s = [ (b*x + rho) - m*Lb[b] for b in range(a)]
    assert all(0 <= v < m for v in s)
    # W0 = a(T/m - 1 - rho/m) + 2*sum(s)/m + rho   -> multiply by m: m*W0 = a(T-m-rho) + 2 sum(s) + rho*m
    assert m*W0 == a*(T - m - rho) + 2*sum(s) + rho*m, (m,x,c)
    # pairing
    for b in range(a):
        tot = s[b] + s[a-1-b]
        assert (tot - (rho - T)) % m == 0, (m,x,c,b)
    t = (rho - T) % m
    Np = sum(1 for b in range(a) if s[b] + s[a-1-b] == t + m)
    assert 2*sum(s) == a*t + m*Np, (m,x,c)
    assert (T + t - rho) % m == 0
    k = (T + t - rho)//m
    assert k >= 0
    assert W0 == Np + rho - a*(1-k), (m,x,c,W0,Np,rho,a,k)
    # final inequalities
    if k >= 1:
        assert W0 >= 0
    else:
        assert k == 0 and T <= rho and t == rho - T
        small = sum(1 for b in range(a) if s[b] + s[a-1-b] == t)
        assert W0 == rho - small
        assert small <= t + 1 <= rho   # distinctness: s_b distinct, all <= t
        assert W0 >= T - 1 >= 0
    return W0, dict(m=m,x=x,c=c,q=q,rho=rho,e=e,a=a,T=T,t=t,k=k,Np=Np,W0=W0)

if __name__ == '__main__':
    # exhaustive small check
    cnt = 0; minW = None
    for m in range(3, 14):
        for x in range(m+1, 8*m):
            if x % m == 0: continue
            for q in range(2, 10):
                for c in range((q-1)*m+1, q*m+1):
                    if c <= x: continue
                    if not ((c-1) < 0): 
                        pass
                    r = check(m, x, c)
                    cnt += 1
                    if minW is None or r[0] < minW[0]: minW = r
    print("checked", cnt, "cases; min W0 =", minW)
    print("ALL IDENTITIES AND INEQUALITIES OK")
