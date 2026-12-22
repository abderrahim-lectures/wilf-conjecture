#!/usr/bin/env python3
"""Own exact model builder for the base (p_{q-1}=0) type/level/band relaxation.

Everything is built with Python integers and fractions.Fraction; no floating
point enters any coefficient.  The construction follows definitions:
  B = (P cap L)\{m}; b_1=p_1-1, b_u=p_u (u>=2);
  types tau = multisets of r levels from active levels, capacity c_tau;
  variables x_{tau,j} >= 0 for levels j in the cell window;
  constraints: type capacities, degree caps B_r=binom(n+r-2,r),
    condensed Macaulay bands r h_r^(w) <= (h_1^(w)+r-1) h_{r-1}^(w);
  objective L_Phi = K_q(n)-n L_p + lam*n + extra
                    + sum (n(q-j)-q+lam) x_{tau,j}.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

def ffloor(x):
    x = F(x)
    return x.numerator // x.denominator

def fceil(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)

def Phi(q, n):
    return n*n - comb(n+q-2, q-1)

def Bfun(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def Kfun(q, n):
    return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n

def farey_breakpoints(q):
    """All reduced breakpoints a/b with 1<=b<=q-1, 0<=a<=b."""
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b+1)))

def cell_list(q):
    """Closed points and open intervals between consecutive breakpoints."""
    B = farey_breakpoints(q)
    out = []
    for i in range(len(B)-1):
        a, b = B[i], B[i+1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def build_model(p, lam, mu, is_open, q):
    p = tuple(int(x) for x in p)
    n = sum(p)
    assert len(p) == q-1 and n >= 1 and p[0] >= 1
    lam = F(lam); mu = F(mu)
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    # b_u multiplicities of levels in B = (P cap L)\{m}
    b = {1: p[0]-1}
    for u in range(2, q):
        b[u] = p[u-1]
    b = {u: v for u, v in b.items() if v > 0}
    supports = sorted(b)
    # enumerate types by level multiset
    types = []
    for r in range(2, q+1):
        for cu in combinations_with_replacement(supports, r):
            cnt = {}
            for u in cu:
                cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items():
                cap *= comb(b[u]+k-1, k)
            n1 = cnt.get(1, 0)
            S = sum(cu)
            c1 = n1 - r + 1  # = n_1(tau)+1-r
            if c1 >= 0:
                tmin = S + ffloor(F(c1)*lam)
            else:
                tmin = S + ffloor(F(c1)*mu)
            tmax = S + fceil(F(r) - F(r-1)*lam) - 1
            lo = max(r, tmin, 2)
            hi = min(q, tmax)
            if lo <= hi:
                types.append((r, tuple(sorted(cnt.items())), cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5]+1):
            vars_.append((ti, j))
    N = len(vars_)
    if is_open:
        extra = F(1) if lam == 0 else F(1, lam.denominator)
    else:
        extra = F(0)
    const = F(Kfun(q, n)) - n*Lp + lam*n + extra
    cvec = [F(n*(q-j) - q) + lam for (ti, j) in vars_]
    rows = []
    def addrow(d, ub):
        dd = {i: F(v) for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, F(ub)))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            addrow({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q+1):
        if r in byr:
            addrow({i: 1 for i in byr[r]}, comb(n+r-2, r))
    # h_1^{(w)} = sum_{j<=min(w,q-1)} p_j - 1  (p_{q-1}=0)
    def h1(w):
        return sum(p[j-1] for j in range(1, min(w, q-1)+1)) - 1
    # band membership: variable (ti,j) of degree r belongs to h_r^{(w)}
    # iff r <= j <= min(q, r+w-1), i.e. w >= j-r+1.
    for w in range(1, q+1):
        H1 = h1(w)
        # build each band row once
        hrow = {}
        for r in range(2, q+1):
            cur = {i: 1 for i, (ti, j) in enumerate(vars_)
                   if types[ti][0] == r and r <= j <= min(q, r+w-1)}
            hrow[r] = cur
        for r in range(2, q+1):
            cur = hrow[r]
            if r == 2:
                if cur:
                    addrow({i: 2*v for i, v in cur.items()}, (H1+1)*H1)
            else:
                prev = hrow[r-1]
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r*v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1+r-1)*v
                addrow(e, 0)
    return dict(const=const, c=cvec, rows=rows, N=N, vars=vars_, types=types,
                n=n, p=p, q=q, lam=lam, mu=mu, is_open=is_open, Lp=Lp, b=b)

if __name__ == '__main__':
    # smoke test
    q=11; p=[9,1]+[0]*8
    m=build_model(p,F(0),F(0),False,q)
    print('N',m['N'],'rows',len(m['rows']),'const',m['const'])
