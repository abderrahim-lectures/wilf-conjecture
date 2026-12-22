#!/usr/bin/env python3
"""Self-contained exact-arithmetic library for the middle-depth completion
frontier (q=19..25).  All assertions use Python integers only.

Mathematical inputs (restated and machine-checked where finite):
  * deficit partition lambda of Delta = |L|-q; parts in [1,q-1];
  * exact identity W = m*Delta + rho - D*(q+Delta), rho in [0,m-2];
  * admissible-pair predicate (Lemma 1.1 of completion-pq-gapj.md):
        s0=a+b-q, c in {s0-1,s0,s0+1}, c>=0,
        and c=s0+1 => a,b <= q-2;
  * B3 = min(P_any, P_pos + m-1-h) and exact matching bound B_match;
  * residue-doubling Lemma 2.2, closure-subgroup Theorem 2, two-large
    dichotomy Theorem 3 (hypotheses checked exactly);
  * exact Kunz-CNF encoding for residual cases.
"""
from collections import Counter, deque

# ---------------------------------------------------------------------------
# admissibility predicates
# ---------------------------------------------------------------------------
def feas_simple(a, b, c, q):
    """c=0 denotes the zero-deficit target; c>0 a positive deficit value."""
    s0 = a + b - q
    if c < 0 or c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a >= q - 1 or b >= q - 1):
        return False
    return True

def feas_bit(a, b, c, q, selfpair):
    eta = a + b - c - q
    if eta not in (-1, 0, 1):
        return False
    def deltas(d):
        return (0,) if d == q - 1 else (0, 1)
    for da in deltas(a):
        if selfpair:
            if da not in deltas(b):
                continue
            dbs = (da,)
        else:
            dbs = deltas(b)
        for db in dbs:
            for dc in deltas(c):
                for eps in (0, 1):
                    if eta != eps + dc - da - db:
                        continue
                    if eps == 0 and (da + db >= 1) and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def check_predicate_equivalence(qmax=25):
    """Exhaustively verify the simplified predicate against the bit predicate
    for all q<=qmax, 0<=a<=b<=q-1, 0<=c<=q-1, both self-pair flags."""
    n = 0
    for q in range(2, qmax + 1):
        for a in range(q):
            for b in range(a, q):
                for c in range(q):
                    for sp in (False, True):
                        if sp and a != b:
                            continue
                        if feas_bit(a, b, c, q, sp) != feas_simple(a, b, c, q):
                            raise AssertionError(("predicate mismatch", q, a, b, c, sp))
                        n += 1
    return n

# ---------------------------------------------------------------------------
# partitions (nonincreasing positive tuples, parts <= maxpart)
# ---------------------------------------------------------------------------
def partitions_bounded(n, maxpart):
    out = []
    def rec(rem, mx, prefix):
        if rem == 0:
            out.append(tuple(prefix))
            return
        for x in range(min(rem, mx), 0, -1):
            prefix.append(x)
            rec(rem - x, x, prefix)
            prefix.pop()
    rec(n, min(n, maxpart), [])
    return out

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
# exact statistics of a deficit partition
# ---------------------------------------------------------------------------
_STAT_TABLES = {}

def _stat_tables(q):
    tab = _STAT_TABLES.get(q)
    if tab is not None:
        return tab
    # posmask[a][b] = bitmask of positive targets c in 1..q-1 admissible to (a,b)
    # zero[a][b] = 1 if zero target admissible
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
    """Return (h, Ppos, Pany) for partition lam at depth q (exact ints)."""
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
        # self value pair (a,a): total unordered occurrence pairs = na*(na+1)//2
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
    """Return list of every integer m>=max(20,h+2) with
       m*(L-q) - min(Pany, Ppos+m-1-h)*L < 0.
    Exact integer interval computation, no scanning beyond the range."""
    Delta = L - q
    m0 = max(20, h + 2)
    msat = Pany - Ppos + h + 1
    out = []
    # regime 1: m0 <= m <= msat, B3 = Ppos + m - 1 - h
    if msat >= m0:
        A = (h + 1 - Ppos) * L
        lo = max(m0, A // q + 1)
        hi = msat
        if lo <= hi:
            out.extend(range(lo, hi + 1))
    # regime 2: m >= max(m0, msat+1), B3 = Pany
    lo = max(m0, msat + 1)
    hi = (Pany * L - 1) // Delta
    if lo <= hi:
        out.extend(range(lo, hi + 1))
    return out

# ---------------------------------------------------------------------------
# Dinic max flow for exact bipartite matching bound B_match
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

def bmatch_bound(lam, q, m, Ppos=None, Pany=None, h=None):
    """Exact bipartite maximum matching bound on D (source-pair occurrences
    by value pair -> positive target occurrences + z zero targets)."""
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
        tot_self = na * (na + 1) // 2
        # all self value pairs have identical adjacency; combine
        pairs.append((a, a, tot_self))
        for jj in range(ii + 1, nv):
            b = vals[jj]
            pairs.append((a, b, na * cnt[b]))
    P = len(pairs)
    Tn = nv + 1  # positive values + zero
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
# structural kills (exact hypotheses)
# ---------------------------------------------------------------------------
def structural_kill(lam, q, m, Delta, L, T):
    """Return list of exact kill reasons if a proved structural bound gives
    D < T (or impossibility).  Empty list if no structural kill applies."""
    # lam assumed nonincreasing
    reasons = []
    t = q - 1
    # ---- Lemma 2.2 (residue-doubling) ----
    Lmax = lam[0]
    if lam.count(Lmax) == 1:
        u = t - Lmax
        Dmax = lam[1] if len(lam) > 1 else 0
        if u >= 0 and Lmax > Dmax and 2 * Dmax < t and t > Dmax + 2 * u + 3:
            if m % 2 == 1:
                reasons.append("L22_odd")
            else:
                Dmax_bound = m // 2 - 1
                if Dmax_bound < T:
                    reasons.append("L22_even")
    # ---- large set R ----
    R = [x for x in lam if 2 * x >= t]
    rest = [x for x in lam if 2 * x < t]
    a2 = rest[0] if rest else 0
    k = len(R)
    if k >= 1 and 2 * a2 < t:
        # Theorem 2 (closure-subgroup): R union {0} subgroup iff pairwise sums
        # (repetition allowed) exceed q + a2 + 2.
        if 2 * R[-1] > q + a2 + 2:
            d = k + 1
            if m % d != 0:
                reasons.append("T2_nodiv_d%d" % d)
            else:
                Dmax_bound = m - m // d - 1
                if Dmax_bound < T:
                    reasons.append("T2_bound_d%d" % d)
        # Theorem 3 (two-large-part dichotomy), k=2
        if k == 2:
            dx, dy = R[0], R[1]  # lam nonincreasing
            A = q - dx
            B = q - dy
            if a2 < q - 2 * A - 2 and a2 < q - A - B - 2:
                if m % 3 != 0:
                    reasons.append("T3_nodiv3")
                else:
                    Dmax_bound = 2 * m // 3 - 1
                    if Dmax_bound < T:
                        reasons.append("T3_bound")
    return reasons

# ---------------------------------------------------------------------------
# exact Kunz-CNF encoding for residual checks
# ---------------------------------------------------------------------------
def _at_most(lits, k, nxt, clauses):
    """Correct Sinz sequential at-most-k encoding for literals lits.
    Returns next free variable index.  Handles k=0 and k>=n explicitly."""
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
        # k >= 1 >= n handled above; unreachable
        return nxt
    # s[i][j] (0<=i<=n-2, 0<=j<k): "at least j+1 of lits[0..i] are true"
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
    """Exact CNF: exists Kunz assignment (k_r=b_r-d_r, k_r>=1, r*=m-1-rho,
    d_{r*}=0, multiplicities exactly those of lam, full Kunz inequalities)
    with at least T decomposable nonzero residues."""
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
    # exactly one value per residue
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in dom[r]])
        dr = dom[r]
        for i in range(len(dr)):
            for j in range(i + 1, len(dr)):
                clauses.append([-var[(r, dr[i])], -var[(r, dr[j])]])
    # exact multiplicities of positive values
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c:
            return None
        nxt = _at_most(lits, c, nxt, clauses)
        nxt = _at_most([-x for x in lits], len(lits) - c, nxt, clauses)
    # full Kunz inequalities k_i+k_j+eps >= k_t for t=(i+j)%m != 0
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
    # decomposition equality indicator z for each valid triple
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
    # at least T of ys true == at most (m-1-T) of negations true
    nxt = _at_most([-z for z in ys], len(ys) - T, nxt, clauses)
    return nxt - 1, clauses, var, y, dom, b

def decode_and_check_kunz(model, var, dom, b, q, m, rho, lam, T):
    """Independently verify a SAT model: decode d, check multiplicities,
    Kunz inequalities, d_{r*}=0, and compute exact D and W. Returns
    (ok, D, W, d, dec, error)."""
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
