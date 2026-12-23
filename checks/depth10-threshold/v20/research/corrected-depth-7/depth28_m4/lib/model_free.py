#!/usr/bin/env python3
"""Cell-free base relaxation for p_{q-1}=0 at general depth q.

All model data (const, c, rows, ubs, N) are Python integers.
The relaxation drops the lambda/rho cell terms and takes the union of all
cell windows for j, so one LP certificate proves the bound for all
alpha = rho/m in [0,1).

Definitions follow results/depth9-all-profiles.md sec. 2.1 and
results/general-profiles.md Lemma 1.1-1.2.
"""
from math import comb, gcd

def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def profiles(n, q):
    """p_1+...+p_{q-2}=n, p_1>=1 (p_{q-1}=0)."""
    assert q >= 4
    def rec(level, rem):
        if level == q - 2:
            yield (rem,)
            return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def profile_cache(p, q):
    """Types surviving the cell-free window, in the same order as the
    all-cell enumeration filtered by max(r,S+min(0,c1),2) <= min(q,S+r-1).

    Free window condition: S + min(0, c1) <= q with c1 = n_1 + 1 - r.
    For k=n_1 >= r-1 this is S <= q; for k <= r-2 it is
    1 + k + sum_{u>=2} (u-1) n_u <= q.
    """
    p = tuple(p)
    n = sum(p)
    assert len(p) == q - 2 and p[0] >= 1
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q - 1))
    b = {1: p[0] - 1}
    for j in range(2, q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    b1 = b.get(1, 0)
    supports = [u for u in sorted(b) if u >= 2]
    cand = []
    for r in range(2, q + 1):
        kmax = r if b1 > 0 else 0
        for k in range(kmax + 1):
            rem = r - k
            if rem > 0 and not supports:
                continue
            big = (k >= r - 1)
            bound = q - k if big else q - 1 - k
            cap1 = comb(b1 + k - 1, k) if k > 0 else 1
            c1 = k + 1 - r
            init = {1: k} if k > 0 else {}

            def rec(idx, left, wsum, S, cnt, cap):
                if left == 0:
                    cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                    return
                if idx >= len(supports):
                    return
                u = supports[idx]
                w = u if big else u - 1
                maxj = min(left, (bound - wsum) // w) if w > 0 else left
                nxt = supports[idx + 1] if idx + 1 < len(supports) else None
                for j in range(maxj + 1):
                    printv = cnt
                    if j > 0:
                        printv[u] = j
                    if nxt is not None:
                        wn = nxt if big else nxt - 1
                        if wsum + j * w + (left - j) * wn <= bound:
                            rec(idx + 1, left - j, wsum + j * w, S + u * j,
                                printv, cap * (comb(b[u] + j - 1, j) if j > 0 else 1))
                    else:
                        if left - j == 0:
                            rec(idx + 1, 0, wsum + j * w, S + u * j, printv,
                                cap * (comb(b[u] + j - 1, j) if j > 0 else 1))
                    if j > 0:
                        del printv[u]
            rec(0, rem, 0, k, dict(init), cap1)
    return dict(n=n, Lp=Lp, b=b, cand=cand, p=p)

def build_free(p, q, cache=None):
    """Cell-free relaxation: union window over all cells, rho>=0."""
    if cache is None:
        cache = profile_cache(p, q)
    n = cache['n']; Lp = cache['Lp']
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        lo = max(r, S + min(0, c1), 2)
        hi = min(q, S + r - 1)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    const = Kfun(q, n) - n * Lp
    coeff = [n * (q - j) - q for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, ub))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, q - 1)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, q + 1) for r in range(2, q + 1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    return dict(const=const, c=coeff, rows=rows, N=N, n=n, p=tuple(p),
                Lp=Lp, q=q, types=types, vars=vars_)
