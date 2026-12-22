"""Type-cap / level-range LP relaxation for slack = W0 - Phi_q(n).

Profile: c[u] = number of elements of B = (P cap L) \ {m} at level u (u=1..q-1).
c[1] = p_1 - 1, c[u] = p_u (u>=2).  sum c = n-1.  L_p = sum (u-1) c[u].

For a multiset type m=(m_1..m_{q-1}) of size r=sum m_u, level-sum S=sum u*m_u,
n_1 = m_1:
  Sigma_delta + rho in [ (1-r+n_1)*rho , r*m - (r-1)*rho )
  t = S + floor((Sigma_delta+rho)/m) in [ S + floor(L) , S + ceil(U) - 1 ]
  with L = (1-r+n_1)*alpha, U = r - (r-1)*alpha, alpha = rho/m.
  cap(type) = prod_u C(c[u]+m_u-1, m_u).
By summing caps over types whose range contains t we get cap_{t,r}.

Then slack = K_q(n) + rho - n L_p + sum_{t,r} [n(q-t)-q] beta_{t,r}
with rho >= alpha*(n + D), D = sum beta.
=> min over beta: K_q(n) + alpha*n - n*L_p + sum_{c<0} c(t,r)*cap_{t,r},  c(t,r)=n(q-t)-q+alpha.
Minimized over alpha in [0,1) (piecewise linear, breakpoints rational).
"""
from fractions import Fraction as F
from math import comb
from itertools import product

def K(q, n):
    return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n

def types(c, q):
    """yield (m_tuple, r, S, n_1, cap) for all multisets of size 2..q over levels with c[u]>0"""
    levels = [u for u in range(1, q) if c[u] > 0]
    # enumerate count vectors over levels
    def rec(idx, remaining, cur):
        if idx == len(levels):
            r = sum(cur.values())
            if 2 <= r <= q:
                yield dict(cur)
            return
        u = levels[idx]
        for k in range(0, min(remaining, q) + 1):
            cur[u] = k
            yield from rec(idx+1, remaining - k, cur)
        del cur[u]
    for m in rec(0, q, {}):
        r = sum(m.values())
        S = sum(u*k for u, k in m.items())
        n1 = m.get(1, 0)
        cap = 1
        for u, k in m.items():
            cap *= comb(c[u] + k - 1, k)
        yield (tuple(sorted(m.items())), r, S, n1, cap)

def caps_at(alpha, c, q):
    """return dict (t,r) -> cap"""
    out = {}
    for (mt, r, S, n1, cap) in types(c, q):
        L = (1 - r + n1) * alpha
        U = r - (r - 1) * alpha
        # t in [S + floor(L), S + ceil(U) - 1]
        import math
        lo = S + math.floor(L)
        hi = S + math.ceil(U) - 1
        for t in range(max(r, lo), min(q, hi) + 1):
            out[(t, r)] = out.get((t, r), 0) + cap
    return out

def lp_value(alpha, q, n, c):
    caps = caps_at(alpha, c, q)
    Lp = sum((u - 1) * c[u] for u in c if u >= 2)
    val = F(K(q, n)) + alpha * n - n * Lp
    for (t, r), cap in caps.items():
        coef = n * (q - t) - q + alpha
        if coef < 0:
            val += coef * cap
    return val

def breakpoints(q, nmax):
    """candidate alpha breakpoints: where L or U is an integer for some type"""
    pts = set([F(0), F(1)])
    for r in range(2, q + 1):
        for n1 in range(0, r + 1):
            # L = (1-r+n1)*alpha integer: alpha = k/|1-r+n1|
            d = abs(1 - r + n1)
            if d > 0:
                for k in range(0, d + 1):
                    pts.add(F(k, d))
            # U = r - (r-1)alpha integer: alpha = (r - k)/(r-1)
            for k in range(0, r + 1):
                pts.add(F(r - k, r - 1))
    return sorted(x for x in pts if 0 <= x <= 1)

def scan(q, n, verbose=False):
    best = None
    bps = breakpoints(q, n)
    # compositions of n into q-1 parts with p1>=1 -> c[1]=p1-1>=0, c[u]=p_u
    def comps(total, parts, prefix=()):
        if parts == 1:
            yield prefix + (total,)
            return
        for v in range(total + 1):
            yield from comps(total - v, parts - 1, prefix + (v,))
    for p in comps(n, q - 1):
        c = {u: p[u - 1] for u in range(1, q)}
        c[1] = p[0] - 1
        if c[1] < 0:
            continue
        # candidate alphas: all breakpoints; evaluate at each (open intervals -> take right endpoints?)
        # lp_value is piecewise linear in alpha with breakpoints at bps; min at a breakpoint (or limit)
        for a in bps:
            v = lp_value(a, q, n, c)
            if best is None or v < best[0]:
                best = (v, a, p)
    return best

if __name__ == '__main__':
    import sys
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for n in range(1, (int(sys.argv[2]) if len(sys.argv) > 2 else 6) + 1):
        v, a, p = scan(q, n)
        print("q=%d n=%d  LPmin=%s = %.3f at alpha=%s profile p=%s" % (q, n, v, float(v), a, p))
