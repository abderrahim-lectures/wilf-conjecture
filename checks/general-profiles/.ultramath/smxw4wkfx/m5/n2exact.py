from math import gcd
def n2_invariants(m, x, c):
    """Exact n=2 invariants of S = <m,x> u [c,inf) (assumes x>m, x not mult of m, x<c, c-1 not in <m,x>)."""
    q = -(-c//m); rho = q*m - c
    e = m // gcd(x, m)
    Lb = [(b*x + rho)//m for b in range(e)]
    a = sum(1 for v in Lb if v <= q)
    L = sum(max(0, q - v) for v in Lb)
    W0 = q*a - 2*sum(Lb[:a]) + rho
    assert W0 == 2*L - q*a + rho
    return dict(q=q, rho=rho, e=e, Lb=Lb, a=a, L=L, W0=W0)

def n2_ok(m, x, c):
    """validity: conductor c (i.e. c-1 not in <m,x>)"""
    e = m // gcd(x, m)
    # w[r] = minimal bx = r mod m
    w = {}
    for b in range(e):
        w[(b*x) % m] = b*x
    t = c-1
    r = t % m
    if r in w and w[r] <= t: return False
    return True

if __name__ == '__main__':
    import random
    random.seed(999)
    worst = None; tested = 0; neg = []
    for trial in range(500000):
        m = random.randint(3, 150); q = random.randint(3, 40)
        x = random.randint(m+1, max(m+1,(q-1)*m))
        if x % m == 0: continue
        c = random.randint(max(x+1,(q-1)*m+1), q*m)
        if c <= x or not n2_ok(m,x,c): continue
        r = n2_invariants(m,x,c)
        tested += 1
        if r['W0'] < 0: neg.append((m,x,c,r['q'],r['rho'],r['W0']))
        if worst is None or r['W0'] < worst[0]: worst = (r['W0'], m, x, c, r['q'], r['rho'])
    print("tested", tested, "neg", len(neg), "worst", worst)
    if neg: print(sorted(neg)[:10])
    # systematic small search
    worst = None; tested=0
    for m in range(3, 25):
        for x in range(m+1, 14*m):
            if x % m == 0: continue
            for q in range(3, 14):
                for c in range((q-1)*m+1, q*m+1):
                    if c <= x: continue
                    if not n2_ok(m,x,c): continue
                    r = n2_invariants(m,x,c)
                    tested += 1
                    if worst is None or r['W0'] < worst[0]: worst=(r['W0'],m,x,c,q,r['rho'],r['a'],r['e'])
    print("systematic tested", tested, "worst", worst)
