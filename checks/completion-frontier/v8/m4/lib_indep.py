#!/usr/bin/env python3
"""Independent exact-integer library for small-depth deficit-partition layers.

Mathematical inputs (exact integer arithmetic only):
  S numerical semigroup, q=ceil(c/m), rho=qm-c in [0,m-2], |L|=L=q+Delta,
  Kunz coordinates k_r (w_r=r+m k_r), b_r=q for r<=m-1-rho else q-1,
  d_r=b_r-k_r>=0, d_{r*}=0, r*=m-1-rho.  Then:
    Delta=sum_{r=1}^{m-1} d_r, h=|{r:d_r>0}|,
    W = m*Delta + rho - D*(q+Delta) = e|L|-c,
  where D=m-e=# decomposable nonzero Apery elements.  A counterexample W<0
  forces m>=20 (Kliem-Stump), h<=m-2, and
    D >= T := floor(m*Delta / L) + 1.
  For a deficit partition lambda (positive d_r), D <= B3 and D <= Bmatch:
    B3 = min(P_any, P_pos + (m-1-h)),
    Bmatch = max matching of source-pair occurrences to target slots.
  Source pair (a,b) admissible to target value c iff feas_simple(a,b,c,q).
  Also uses proved structural lemmas (checked hypotheses):
    L22 residue-doubling (corrected-q1112 / m8 Lemma 2.2),
    T2 closure-subgroup theorem (m1/smxx4r9hm Theorem 2),
    T3 two-large-part dichotomy (m1/smxx4r9hm Theorem 3).

All arithmetic is Python int.  No floats anywhere.
"""
from collections import Counter, deque


# ---------------------------------------------------------------------------
# partitions
# ---------------------------------------------------------------------------
def partitions_noninc(n, maxpart):
    """Yield all partitions of n as nonincreasing positive tuples with parts <= maxpart."""
    pref = []
    def rec(rem, mx):
        if rem == 0:
            yield tuple(pref)
            return
        top = min(rem, mx)
        for x in range(top, 0, -1):
            pref.append(x)
            yield from rec(rem - x, x)
            pref.pop()
    yield from rec(n, min(n, maxpart))


# ---------------------------------------------------------------------------
# admissibility predicate
# ---------------------------------------------------------------------------
def feas_bit(a, b, c, q, selfpair):
    """Raw bit predicate from Kunz equality w_u+w_v=w_t.

    a,b,c are deficit values in 0..q-1; c=0 means a zero-deficit target;
    delta_x = 1_{x > r*} with delta_{q-1}=0 forced (since d=q-1 => k=1,b=q).
    """
    eta = a + b - c - q
    if eta not in (-1, 0, 1):
        return False
    def deltas(d):
        return (0,) if d == q - 1 else (0, 1)
    da_vals = deltas(a)
    db_vals = deltas(b)
    for da in da_vals:
        if selfpair:
            if da not in db_vals:
                continue
            db_iter = (da,)
        else:
            db_iter = db_vals
        for db in db_iter:
            for dc in deltas(c):
                for eps in (0, 1):
                    if eta != eps + dc - da - db:
                        continue
                    # order constraints (1.2) of completion-pq-gapj.md:
                    # eps=0, delta_u+delta_v>=1 => delta_r=1
                    if eps == 0 and (da + db >= 1) and dc != 1:
                        continue
                    # eps=1, not(delta_u=delta_v=1) => delta_r=0
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False


def feas_simple(a, b, c, q):
    """Simplified admissibility: s0=a+b-q, c in {s0-1,s0,s0+1}, c>=0,
    and c=s0+1 => a,b<=q-2.  c=0 denotes zero-deficit target."""
    s0 = a + b - q
    if c < 0 or c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a >= q - 1 or b >= q - 1):
        return False
    return True


def check_predicate_equivalence(qmax=25):
    """Exhaustively check feas_bit == feas_simple for all q<=qmax."""
    n = 0
    for q in range(2, qmax + 1):
        for a in range(q):
            for b in range(a, q):
                for c in range(q):
                    for sp in (False, True):
                        if sp and a != b:
                            continue
                        x = feas_bit(a, b, c, q, sp)
                        y = feas_simple(a, b, c, q)
                        if x != y:
                            raise AssertionError(("predicate mismatch", q, a, b, c, sp, x, y))
                        n += 1
    return n


# ---------------------------------------------------------------------------
# partition statistics
# ---------------------------------------------------------------------------
_TABLES = {}

def _tables(q):
    tab = _TABLES.get(q)
    if tab is not None:
        return tab
    pos = [[0] * q for _ in range(q)]
    zero = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(a, q):
            mask = 0
            for c in range(1, q):
                if feas_simple(a, b, c, q):
                    mask |= 1 << c
            pos[a][b] = mask
            pos[b][a] = mask
            z = 1 if feas_simple(a, b, 0, q) else 0
            zero[a][b] = z
            zero[b][a] = z
    _TABLES[q] = (pos, zero)
    return pos, zero


def part_stats(lam, q):
    """Exact (h, P_pos, P_any) for partition lam at depth q."""
    cnt = Counter(lam)
    vals = sorted(cnt)
    present = 0
    for v in vals:
        present |= 1 << v
    pos, zero = _tables(q)
    Ppos = Pany = 0
    nv = len(vals)
    for ii in range(nv):
        a = vals[ii]
        na = cnt[a]
        mult = na * (na + 1) // 2  # unordered pairs with repetition among na residues
        p = (pos[a][a] & present) != 0
        z = zero[a][a] != 0
        if p:
            Ppos += mult
        if p or z:
            Pany += mult
        for jj in range(ii + 1, nv):
            b = vals[jj]
            mult = na * cnt[b]
            p = (pos[a][b] & present) != 0
            z = zero[a][b] != 0
            if p:
                Ppos += mult
            if p or z:
                Pany += mult
    return len(lam), Ppos, Pany


# ---------------------------------------------------------------------------
# max-flow matching bound B_match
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
        g = self.g
        n = self.n
        while True:
            lv = [-1] * n
            lv[s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, cap, rev in g[u]:
                    if cap > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1
                        dq.append(v)
            if lv[t] < 0:
                return ans
            it = [0] * n
            def dfs(u, f):
                if u == t:
                    return f
                gu = g[u]
                while it[u] < len(gu):
                    e = gu[it[u]]
                    v, cap, rev = e
                    if cap > 0 and lv[v] == lv[u] + 1:
                        d = dfs(v, f if f < cap else cap)
                        if d:
                            e[1] -= d
                            g[v][rev][1] += d
                            return d
                    it[u] += 1
                return 0
            while True:
                f = dfs(s, 10**18)
                if not f:
                    break
                ans += f


def match_bound(lam, q, m):
    """Exact maximum-flow upper bound B_match on D (integer capacities)."""
    cnt = Counter(lam)
    vals = sorted(cnt)
    h = len(lam)
    z = m - 1 - h
    if z < 0:
        return None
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
    Tn = nv + 1  # positive target values + zero target
    S = 0
    bp = 1
    bt = 1 + P
    T = 1 + P + Tn
    din = Dinic(T + 1)
    for idx, (a, b, mult) in enumerate(pairs):
        din.add(S, bp + idx, mult)
        for j, c in enumerate(vals):
            if feas_simple(a, b, c, q):
                din.add(bp + idx, bt + j, mult)
        if feas_simple(a, b, 0, q):
            din.add(bp + idx, bt + nv, mult)
    for j, c in enumerate(vals):
        din.add(bt + j, T, cnt[c])
    din.add(bt + nv, T, z)
    return din.flow(S, T)


# ---------------------------------------------------------------------------
# structural kills (proved lemmas; only hypotheses checked here)
# ---------------------------------------------------------------------------
def structural_kill(lam, q, m, T):
    """Return list of exact kill reasons from proved structural lemmas."""
    reasons = []
    t = q - 1
    if not lam:
        return reasons
    # L22: residue-doubling lemma.  Unique maximum d=Lmax=q-1-u,
    # Dmax=max(rest), 2Dmax<q-1, q-1>Dmax+2u+3.
    Lmax = lam[0]
    if lam.count(Lmax) == 1:
        u = t - Lmax
        Dmax = lam[1] if len(lam) > 1 else 0
        if u >= 0 and 2 * Dmax < t and t > Dmax + 2 * u + 3:
            if m % 2 == 1:
                reasons.append("L22_odd")
            elif m // 2 - 1 < T:
                reasons.append("L22_even")
    # T2: closure-subgroup theorem.  R={x in lam: 2x>=q-1},
    # a2=max rest (0 if none), 2a2<q-1, and d_r+d_s>q+a2+2 for all r,s in R.
    R = [x for x in lam if 2 * x >= t]
    rest = [x for x in lam if 2 * x < t]
    a2 = rest[0] if rest else 0  # lam nonincreasing
    if R and 2 * a2 < t:
        if 2 * min(R) > q + a2 + 2:
            d = len(R) + 1
            if m % d != 0:
                reasons.append("T2_nodiv_%d" % d)
            elif m - m // d - 1 < T:
                reasons.append("T2_bound_%d" % d)
        # T3: two-large-part dichotomy (k=2).
        if len(R) == 2:
            dx, dy = R  # nonincreasing => dx >= dy
            A = q - dx
            B = q - dy
            if a2 < q - 2 * A - 2 and a2 < q - A - B - 2:
                if m % 3 != 0:
                    reasons.append("T3_nodiv3")
                elif (2 * m) // 3 - 1 < T:
                    reasons.append("T3_bound")
    return reasons


# ---------------------------------------------------------------------------
# negative-m enumeration and layer scan
# ---------------------------------------------------------------------------
def negative_m_list(h, Ppos, Pany, q, L):
    """Every integer m>=max(20,h+2) with m*Delta < B3(m)*L, where
    Delta=L-q and B3(m)=min(Pany, Ppos+m-1-h).  Direct exact loop."""
    Delta = L - q
    if Delta <= 0 or Pany <= 0:
        return []
    m0 = max(20, h + 2)
    mmax = (Pany * L - 1) // Delta
    out = []
    for m in range(m0, mmax + 1):
        B3 = min(Pany, Ppos + m - 1 - h)
        if m * Delta < B3 * L:
            out.append((m, B3))
    return out


def scan_layer(q, L):
    """Exact scan of layer (q,L); returns summary and residuals."""
    Delta = L - q
    assert Delta > 0 and q >= 2
    n_parts = 0
    crude = 0
    bm_kills = 0
    struct_counts = Counter()
    residuals = []
    for lam in partitions_noninc(Delta, q - 1):
        n_parts += 1
        h, Ppos, Pany = part_stats(lam, q)
        for m, B3 in negative_m_list(h, Ppos, Pany, q, L):
            crude += 1
            T = (m * Delta) // L + 1
            if B3 < T:
                raise AssertionError(("B3<T", q, L, lam, m, B3, T))
            Bm = match_bound(lam, q, m)
            if Bm is None:
                raise AssertionError(("Bmatch None", q, L, lam, m))
            if Bm < T:
                bm_kills += 1
                continue
            rs = structural_kill(lam, q, m, T)
            if rs:
                for r in rs:
                    struct_counts[r] += 1
                continue
            residuals.append({
                "q": q, "L": L, "lam": list(lam), "m": m, "T": T,
                "h": h, "Ppos": Ppos, "Pany": Pany, "Bmatch": Bm,
            })
    return {
        "q": q, "L": L, "Delta": Delta, "partitions": n_parts,
        "crude_negative_pairs": crude, "bmatch_kills": bm_kills,
        "structural_kills": sum(struct_counts.values()),
        "structural_counts": dict(struct_counts),
        "residual_pairs": len(residuals),
        "rho_tasks": sum(r["m"] - 1 for r in residuals),
        "residuals": residuals,
    }
