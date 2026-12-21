# Exact enumerator of numerical semigroups by multiplicity via Kunz coordinates.
# Pure Python ints. No floats.
from collections import Counter, defaultdict

def gen_kunz(m, maxx):
    """Yield all valid Kunz vectors with 1<=x_i<=maxx (as tuple x_1..x_{m-1})."""
    x = [0]*m
    def rec(i):
        if i == m:
            yield tuple(x[1:])
            return
        for v in range(1, maxx+1):
            x[i] = v
            ok = True
            for a in range(1, i+1):
                xa = x[a]
                for b in range(1, i+1):
                    s = a + b
                    if s < m:
                        t = s
                        if t <= i and x[t] > xa + x[b]:
                            ok = False; break
                    elif s > m:
                        t = s - m
                        if t <= i and x[t] > xa + x[b] + 1:
                            ok = False; break
                if not ok: break
            if ok:
                yield from rec(i+1)
        x[i] = 0
    yield from rec(1)

def invariants(m, x):
    """x = (x_1,...,x_{m-1}). Return dict of exact invariants (assumes valid Kunz)."""
    w = [0] + [i + m*x[i-1] for i in range(1, m)]
    c = max(w) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    wpos = w[1:]
    sums = set()
    for a in wpos:
        for b in wpos:
            sums.add(a+b)
    P = [m] + [a for a in wpos if a not in sums]
    Pset = set(P)
    def lvl(a): return (a + rho)//m
    pj = Counter(lvl(a) for a in P)
    X_lv = Counter(lvl(a) for a in wpos)
    p = [pj.get(j,0) for j in range(1, q+1)]
    n = sum(p[:-1]); e = len(P)
    if q == 1:
        # special q=1 convention: S = {0} u [m,inf), P = [m,2m), X = {0} u [m+1,2m)
        LS = 1; dq = 0; alpha = []
        Lp = 0; W = 0; W0 = 0
        assert n == 0 and e == m
    else:
        alpha = [X_lv.get(j,0) for j in range(1, q)] + [X_lv.get(q,0) - pj.get(q,0)]
        dq = 1 + sum(alpha)
        LS = sum((c - 1 - wi)//m + 1 for wi in w if wi < c)
        Lp = sum((j-1)*p[j-1] for j in range(2, q))
        W = e*LS - c
        W0 = n*LS - q*dq + rho
        assert dq == m - p[-1], (m,x,dq,p)
        assert LS == sum((q-i)*a for i, a in enumerate([1]+alpha[:q-1])), (m,x,LS,alpha,q)
        assert W == W0 + p[-1]*(LS - q), (m,x,W,W0)
    return dict(m=m, x=x, w=tuple(w), c=c, q=q, rho=rho, P=tuple(sorted(P)), e=e,
                p=tuple(p), alpha=tuple(alpha), n=n, dq=dq, LS=LS, Lp=Lp, W=W, W0=W0)

def enum_depth(m, q, maxx=None):
    if maxx is None: maxx = q
    for x in gen_kunz(m, maxx):
        inv = invariants(m, x)
        if inv['q'] == q:
            yield inv

if __name__ == "__main__":
    import sys, time
    for m in [3,4,5,6,7,8,9]:
        t0=time.time(); cnt=0; byq=Counter()
        for x in gen_kunz(m, 4):
            inv = invariants(m, x)
            cnt += 1; byq[inv['q']] += 1
        print(f"m={m}: {cnt} total (maxx=4), q-counts {dict(sorted(byq.items()))}, {time.time()-t0:.2f}s")
