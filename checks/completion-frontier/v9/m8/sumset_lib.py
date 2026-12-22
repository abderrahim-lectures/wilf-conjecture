#!/usr/bin/env python3
"""Exact-integer library for the sumset/Kneser level criterion and the
q=19..25, C=42..44 residual closure.

All arithmetic is Python integer arithmetic.  No floating point is used
in any certificate assertion.

The Kneser level criterion restates Theorem 2.1 of
results/realisability-additive.md in the cumulative-level notation of the
completion report, and is re-proved in REPORT.md.  Partition statistics,
the B_match max-flow bound, the structural kills and the exact Kunz-CNF
encoding adapt the already-audited implementation
research/completion-pq-gapj-4/m3/middle_lib.py (same exact predicates).
"""
from collections import Counter, deque

# ---------------------------------------------------------------------------
# admissibility predicate (Lemma 1.1 of results/completion-pq-gapj.md)
# ---------------------------------------------------------------------------
def feas_simple(a, b, c, q):
    """c=0 denotes the zero-deficit target; c>0 a positive deficit value."""
    s0 = a + b - q
    if c < 0 or c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a >= q - 1 or b >= q - 1):
        return False
    return True


# ---------------------------------------------------------------------------
# partitions
# ---------------------------------------------------------------------------
def partitions_iter(n, maxpart):
    prefix = []
    def rec(rem, mx):
        if rem == 0:
            yield tuple(prefix)
            return
        top = min(rem, mx)
        for x in range(top, 0, -1):
            prefix.append(x)
            yield from rec(rem - x, x)
            prefix.pop()
    yield from rec(n, min(n, maxpart))


# ---------------------------------------------------------------------------
# exact partition statistics
# ---------------------------------------------------------------------------
_STAT_TABLES = {}

def _stat_tables(q):
    tab = _STAT_TABLES.get(q)
    if tab is not None:
        return tab
    posmask = [[0] * q for _ in range(q)]
    zero = [[0] * q for _ in range(q)]
    for a in range(1, q):
        for b in range(a, q):
            mask = 0
            for c in range(1, q):
                if feas_simple(a, b, c, q):
                    mask |= (1 << c)
            posmask[a][b] = mask
            posmask[b][a] = mask
            z = 1 if feas_simple(a, b, 0, q) else 0
            zero[a][b] = z
            zero[b][a] = z
    tab = (posmask, zero)
    _STAT_TABLES[q] = tab
    return tab

def partition_stats(lam, q):
    """Return (h, Ppos, Pany)."""
    cnt = [0] * q
    for x in lam:
        cnt[x] += 1
    vals = [v for v in range(1, q) if cnt[v]]
    pm, zm = _stat_tables(q)
    present_mask = 0
    for v in vals:
        present_mask |= (1 << v)
    Ppos = 0
    Pany = 0
    nv = len(vals)
    for ii in range(nv):
        a = vals[ii]
        na = cnt[a]
        mult = na * (na + 1) // 2
        pos = (pm[a][a] & present_mask) != 0
        zer = zm[a][a] != 0
        if pos:
            Ppos += mult
        if pos or zer:
            Pany += mult
        for jj in range(ii + 1, nv):
            b = vals[jj]
            mult = na * cnt[b]
            pos = (pm[a][b] & present_mask) != 0
            zer = zm[a][b] != 0
            if pos:
                Ppos += mult
            if pos or zer:
                Pany += mult
    return len(lam), Ppos, Pany

def negative_m_interval(Ppos, Pany, h, q, L):
    """Every integer m>=max(20,h+2) with m*(L-q) - min(Pany, Ppos+m-1-h)*L < 0."""
    Delta = L - q
    m0 = max(20, h + 2)
    msat = Pany - Ppos + h + 1
    out = []
    if msat >= m0:
        A = (h + 1 - Ppos) * L
        lo = max(m0, A // q + 1)
        hi = msat
        if lo <= hi:
            out.extend(range(lo, hi + 1))
    lo = max(m0, msat + 1)
    hi = (Pany * L - 1) // Delta
    if lo <= hi:
        out.extend(range(lo, hi + 1))
    return out


# ---------------------------------------------------------------------------
# exact bipartite matching bound B_match
# ---------------------------------------------------------------------------
class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]
    def add(self, u, v, cap):
        self.g[u].append([v, cap, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])
    def flow(self, s, t):
        ans = 0
        n = self.n
        while True:
            lv = [-1] * n
            lv[s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, cap, rev in self.g[u]:
                    if cap > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1
                        dq.append(v)
            if lv[t] < 0:
                return ans
            it = [0] * n
            def dfs(u, f):
                if u == t:
                    return f
                gu = self.g[u]
                while it[u] < len(gu):
                    e = gu[it[u]]
                    v, cap, rev = e
                    if cap > 0 and lv[v] == lv[u] + 1:
                        d = dfs(v, f if f < cap else cap)
                        if d:
                            e[1] -= d
                            self.g[v][rev][1] += d
                            return d
                    it[u] += 1
                return 0
            while True:
                f = dfs(s, 10**9)
                if not f:
                    break
                ans += f

def bmatch_bound(lam, q, m):
    cnt = [0] * q
    for x in lam:
        cnt[x] += 1
    vals = [v for v in range(1, q) if cnt[v]]
    hh = len(lam)
    z = m - 1 - hh
    pairs = []
    nv = len(vals)
    for ii in range(nv):
        a = vals[ii]
        na = cnt[a]
        pairs.append((a, a, na * (na + 1) // 2))
        for jj in range(ii + 1, nv):
            b = vals[jj]
            pairs.append((a, b, na * cnt[b]))
    P = len(pairs)
    Tn = nv + 1
    S = 0
    base_pair = 1
    base_target = 1 + P
    T = 1 + P + Tn
    din = Dinic(T + 1)
    for i, (a, b, mult) in enumerate(pairs):
        din.add(S, base_pair + i, mult)
        for j, c in enumerate(vals):
            if feas_simple(a, b, c, q):
                din.add(base_pair + i, base_target + j, mult)
        if feas_simple(a, b, 0, q):
            din.add(base_pair + i, base_target + nv, mult)
    for j, c in enumerate(vals):
        din.add(base_target + j, T, cnt[c])
    din.add(base_target + nv, T, z)
    return din.flow(S, T)


# ---------------------------------------------------------------------------
# proved structural kills (L22 residue doubling, T2 closure-subgroup,
# T3 two-large-part dichotomy)
# ---------------------------------------------------------------------------
def structural_kill(lam, q, m, Delta, L, T):
    reasons = []
    t = q - 1
    Lmax = lam[0]
    if lam.count(Lmax) == 1:
        u = t - Lmax
        Dmax = lam[1] if len(lam) > 1 else 0
        if u >= 0 and Lmax > Dmax and 2 * Dmax < t and t > Dmax + 2 * u + 3:
            if m % 2 == 1:
                reasons.append("L22_odd")
            elif m // 2 - 1 < T:
                reasons.append("L22_even")
    R = [x for x in lam if 2 * x >= t]
    rest = [x for x in lam if 2 * x < t]
    a2 = rest[0] if rest else 0
    k = len(R)
    if k >= 1 and 2 * a2 < t:
        if 2 * R[-1] > q + a2 + 2:
            d = k + 1
            if m % d != 0:
                reasons.append("T2_nodiv_d%d" % d)
            elif m - m // d - 1 < T:
                reasons.append("T2_bound_d%d" % d)
        if k == 2:
            dx, dy = R[0], R[1]
            A, B = q - dx, q - dy
            if a2 < q - 2 * A - 2 and a2 < q - A - B - 2:
                if m % 3 != 0:
                    reasons.append("T3_nodiv3")
                elif 2 * m // 3 - 1 < T:
                    reasons.append("T3_bound")
    return reasons


# ---------------------------------------------------------------------------
# Kneser level-sumset criterion
# ---------------------------------------------------------------------------
def level_sizes(lam, q):
    """S[r] = |L_r| = 1 + #{i: d_i >= q-r} for 0<=r<=q-1."""
    cnt = Counter(lam)
    S = [0] * q
    S[0] = 1
    cur = 1
    for r in range(1, q):
        cur += cnt.get(q - r, 0)
        S[r] = cur
    return S

def divisors(m):
    ds = []
    d = 1
    while d * d <= m:
        if m % d == 0:
            ds.append(d)
            if d * d != m:
                ds.append(m // d)
        d += 1
    return sorted(ds)

def allowed_divs(m, rho):
    """Divisors d|m, d<m, with (m/d) not dividing r*=m-1-rho."""
    rstar = m - 1 - rho
    return [d for d in divisors(m) if d < m and rstar % (m // d) != 0]

def kdc_violation(S, q, m, rho):
    """Return (a,b,r,S_r,bounds) if S violates the two-level Kneser
    divisor criterion for every allowed divisor at some a,b with
    a,b>=1 and r=a+b+1<=q-1.  Return None otherwise."""
    ds = allowed_divs(m, rho)
    if not ds:
        return None
    for a in range(1, q):
        for b in range(a, q - 1 - a):
            r = a + b + 1
            if r > q - 1:
                break
            sr = S[r]
            allfail = True
            bounds = []
            for d in ds:
                bound = d * ((S[a] + d - 1) // d + (S[b] + d - 1) // d - 1)
                bounds.append((d, bound))
                if bound <= sr:
                    allfail = False
                    break
            if allfail:
                return (a, b, r, sr, bounds)
    return None

def kdc_kill_item(lam, q, m):
    """Return (killed, alive_rhos, witnesses) for all rho in [0,m-2]."""
    S = level_sizes(lam, q)
    alive = []
    witnesses = {}
    for rho in range(m - 1):
        w = kdc_violation(S, q, m, rho)
        if w is None:
            alive.append(rho)
        else:
            witnesses[rho] = w
    return (len(alive) == 0, alive, witnesses)

def svoray_kill(m, T):
    """Svoray 2026 Theorem A(3): at most four minimal generators below c
    implies Wilf.  Hence a counterexample has n=|P cap L|>=5 and
    D=m-e<=m-n<=m-5, so T>m-5 is impossible."""
    return T > m - 5


# ---------------------------------------------------------------------------
# exact Kunz-CNF encoding (copied/adapted from the audited m3 library)
# ---------------------------------------------------------------------------
def _at_most(lits, k, nxt, clauses):
    n = len(lits)
    if k < 0:
        clauses.append([])
        return nxt
    if k >= n:
        return nxt
    if k == 0:
        for x in lits:
            clauses.append([-x])
        return nxt
    if n == 1:
        return nxt
    s = [[nxt + i * k + j for j in range(k)] for i in range(n - 1)]
    nxt += (n - 1) * k
    add = clauses.append
    add([-lits[0], s[0][0]])
    for j in range(1, k):
        add([-s[0][j]])
    for i in range(1, n - 1):
        add([-lits[i], s[i][0]])
        add([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            add([-lits[i], -s[i - 1][j - 1], s[i][j]])
            add([-s[i - 1][j], s[i][j]])
        add([-lits[i], -s[i - 1][k - 1]])
    add([-lits[n - 1], -s[n - 2][k - 1]])
    return nxt

def build_kunz_cnf(lam, q, m, rho, T):
    h = len(lam)
    rstar = m - 1 - rho
    if h > m - 1 or m - 1 - h < 1:
        return None
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam)
    vals = sorted(cnt.keys())
    allvals = vals + [0]
    clauses = []
    var = {}
    nxt = 1
    dom = {}
    for r in range(1, m):
        if r == rstar:
            allowed = [0]
        else:
            allowed = [v for v in allvals if b[r] - v >= 1]
        if r == rstar and 0 not in allowed:
            return None
        dom[r] = allowed
        for v in allowed:
            var[(r, v)] = nxt
            nxt += 1
        if not allowed:
            return None
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in dom[r]])
        dr = dom[r]
        for i in range(len(dr)):
            for j in range(i + 1, len(dr)):
                clauses.append([-var[(r, dr[i])], -var[(r, dr[j])]])
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c:
            return None
        nxt = _at_most(lits, c, nxt, clauses)
        nxt = _at_most([-x for x in lits], len(lits) - c, nxt, clauses)
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            bi, bj, bt = b[i], b[j], b[t]
            for u in dom[i]:
                ki = bi - u
                for v in dom[j]:
                    if i == j and u != v:
                        continue
                    kj = bj - v
                    lhs = ki + kj + eps
                    for w in dom[t]:
                        kt = bt - w
                        if lhs < kt:
                            if i == j and (i, u) == (t, w):
                                clauses.append([])
                            elif i == j:
                                clauses.append([-var[(i, u)], -var[(t, w)]])
                            else:
                                clauses.append([-var[(i, u)], -var[(j, v)], -var[(t, w)]])
    y = {}
    for r in range(1, m):
        y[r] = nxt
        nxt += 1
    byr = {r: [] for r in range(1, m)}
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            for u in dom[i]:
                ki = b[i] - u
                for v in dom[j]:
                    if i == j and u != v:
                        continue
                    kj = b[j] - v
                    lhs = ki + kj + eps
                    w = b[t] - lhs
                    if (t, w) not in var:
                        continue
                    z = nxt
                    nxt += 1
                    zi = var[(i, u)]
                    zj = var[(j, v)]
                    zt = var[(t, w)]
                    clauses.append([-z, zi])
                    clauses.append([-z, zj])
                    clauses.append([-z, zt])
                    clauses.append([-zi, -zj, -zt, z])
                    clauses.append([-z, y[t]])
                    byr[t].append(z)
    for r in range(1, m):
        if byr[r]:
            clauses.append([-y[r]] + byr[r])
        else:
            clauses.append([-y[r]])
    ys = [y[r] for r in range(1, m)]
    nxt = _at_most([-z for z in ys], len(ys) - T, nxt, clauses)
    return nxt - 1, clauses, var, y, dom, b

def decode_and_check_kunz(model, var, dom, b, q, m, rho, lam, T):
    inv = {v: k for k, v in var.items()}
    d = {}
    for x in model:
        if x in inv:
            r, v = inv[x]
            if r in d:
                return (False, None, None, d, None, "duplicate value for residue")
            d[r] = v
    if len(d) != m - 1:
        return (False, None, None, d, None, "missing residue")
    for r in range(1, m):
        if d[r] not in dom[r]:
            return (False, None, None, d, None, "domain violation")
    rstar = m - 1 - rho
    if d.get(rstar) != 0:
        return (False, None, None, d, None, "rstar nonzero deficit")
    if Counter(d[r] for r in range(1, m) if d[r] > 0) != Counter(lam):
        return (False, None, None, d, None, "multiplicity mismatch")
    k = {r: b[r] - d[r] for r in range(1, m)}
    for r in range(1, m):
        if k[r] < 1:
            return (False, None, None, d, None, "k<1")
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[t]:
                return (False, None, None, d, None, "Kunz inequality failed")
    w = {0: 0}
    for r in range(1, m):
        w[r] = r + m * k[r]
    dec = set()
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            r = s % m
            if r != 0 and s == w[r]:
                dec.add(r)
    D = len(dec)
    Delta = sum(lam)
    c = q * m - rho
    e = m - D
    Lval = q + Delta
    W = e * Lval - c
    ok = (D >= T)
    return (ok, D, W, d, dec, None if ok else "D<T")
