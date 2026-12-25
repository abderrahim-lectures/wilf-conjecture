#!/usr/bin/env python3
"""Exact value-level deficit-partition wall checker (direction d6, member m3).

This module works ONLY with formal deficit partitions lambda = (d_r : d_r > 0)
and the value-level bipartite relaxation B_match(q, lambda, m).  It does NOT
use numerical semigroups, Kunz coordinates, or Apéry sets, except for the
combinatorial bit predicate coming from the deficit identities.

All assertions use exact integer arithmetic.
"""
from collections import Counter, deque


# ---------------------------------------------------------------------------
# Exact admissibility predicates
# ---------------------------------------------------------------------------
def deltas(d, q):
    """Possible type bits delta_r in {0,1} for a residue of deficit d.
    A part d=q-1 forces k_r=1 and b_r=q, hence delta=0."""
    return (0,) if d == q - 1 else (0, 1)


def admissible_bits(a, b, c, q, selfpair):
    """Original exact bit predicate for a source pair (a,b) -> target c.

    There exist bits da,db,dc in deltas(.) and eps in {0,1} with
        a+b-c-q = eps + dc - da - db
    and the order constraints (1.2) of results/completion-pq-gapj.md:
        eps=0 and da+db>=1  => dc=1
        eps=1 and not(da=db=1) => dc=0
    For a self-pair (same residue) da=db is required.
    """
    eta = a + b - c - q
    if eta < -1 or eta > 1:
        return False
    for da in deltas(a, q):
        for db in deltas(b, q):
            if selfpair and da != db:
                continue
            for dc in deltas(c, q):
                for eps in (0, 1):
                    if eta != eps + dc - da - db:
                        continue
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False


def admissible_simplified(a, b, c, q):
    """Lemma 1.1 simplified value predicate (valid for c>=0)."""
    if a < 0 or b < 0 or c < 0 or a > q - 1 or b > q - 1 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and not (a <= q - 2 and b <= q - 2):
        return False
    return True


def admissible(a, b, c, q, selfpair=False):
    """Public predicate: exact bit predicate (untyped)."""
    return admissible_bits(a, b, c, q, selfpair)


# ---------------------------------------------------------------------------
# Exact integer max flow (Dinic)
# ---------------------------------------------------------------------------
class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]

    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])

    def flow(self, s, t):
        fl = 0
        n, g = self.n, self.g
        while True:
            lev = [-1] * n
            lev[s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, c, _ in g[u]:
                    if c > 0 and lev[v] < 0:
                        lev[v] = lev[u] + 1
                        dq.append(v)
            if lev[t] < 0:
                return fl
            it = [0] * n

            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(g[u]):
                    e = g[u][it[u]]
                    v, c, rev = e
                    if c > 0 and lev[v] == lev[u] + 1:
                        ret = dfs(v, min(f, c))
                        if ret:
                            e[1] -= ret
                            g[v][rev][1] += ret
                            return ret
                    it[u] += 1
                return 0

            while True:
                f = dfs(s, 10 ** 9)
                if not f:
                    break
                fl += f


def _residual_dual(din, s, sink, source_nodes, target_nodes):
    """Return (alpha,beta) integral min-cut cover and verify feasibility."""
    reach = [False] * din.n
    reach[s] = True
    dq = deque([s])
    while dq:
        u = dq.popleft()
        for v, c, _ in din.g[u]:
            if c > 0 and not reach[v]:
                reach[v] = True
                dq.append(v)
    alpha = {name: (0 if reach[node] else 1) for node, name in source_nodes}
    beta = {name: (1 if reach[node] else 0) for node, name in target_nodes}
    return alpha, beta


# ---------------------------------------------------------------------------
# Untyped value-level matching B(q,lambda,m)
# ---------------------------------------------------------------------------
def source_groups(lam, q):
    """All untyped source-pair occurrence groups (a,b,selfpair,capacity)."""
    n = Counter(lam)
    vals = sorted(n)
    groups = []
    for ai, a in enumerate(vals):
        na = n[a]
        groups.append((a, a, True, na))
        if na >= 2:
            groups.append((a, a, False, na * (na - 1) // 2))
        for bi in range(ai + 1, len(vals)):
            b = vals[bi]
            groups.append((a, b, False, na * n[b]))
    return n, vals, groups


def match_B(lam, q, m, return_dual=False):
    """Exact B_match(q,lambda,m) by integer max flow.

    h=len(lam), z=m-1-h >=0 zero-deficit targets, positive target c has
    capacity multiplicity n_c.  Returns B, or (B, cert) if return_dual.
    Returns None if m < h+1.
    """
    lam = tuple(lam)
    n, vals, groups = source_groups(lam, q)
    h = len(lam)
    if m < h + 1:
        return None
    z = m - 1 - h
    pos_targets = [c for c in vals if c > 0]
    src = []
    for a, b, sp, cap in groups:
        admpos = [c for c in pos_targets if admissible(a, b, c, q, sp)]
        admzero = admissible(a, b, 0, q, sp)
        if admpos or (admzero and z > 0):
            src.append((a, b, sp, cap, admpos, admzero))
    P = len(src)
    T = len(pos_targets) + (1 if z > 0 else 0)
    S = 0
    sbase = 1
    tbase = 1 + P
    sink = 1 + P + T
    din = Dinic(sink + 1)
    for i, (a, b, sp, cap, admpos, admzero) in enumerate(src):
        din.add(S, sbase + i, cap)
        for c in admpos:
            j = pos_targets.index(c)
            din.add(sbase + i, tbase + j, cap)
        if admzero and z > 0:
            din.add(sbase + i, tbase + len(pos_targets), cap)
    for j, c in enumerate(pos_targets):
        din.add(tbase + j, sink, n[c])
    if z > 0:
        din.add(tbase + len(pos_targets), sink, z)
    B = din.flow(S, sink)
    if not return_dual:
        return B

    # Build integral dual cover and verify alpha+beta>=1 on admissible edges,
    # and cut capacity = B.  We do this directly from the min cut.
    reach = [False] * (sink + 1)
    reach[S] = True
    dq = deque([S])
    while dq:
        u = dq.popleft()
        for v, c, _ in din.g[u]:
            if c > 0 and not reach[v]:
                reach[v] = True
                dq.append(v)
    alpha = [0 if reach[sbase + i] else 1 for i in range(P)]
    beta = [1 if reach[tbase + j] else 0 for j in range(T)]
    for i, (a, b, sp, cap, admpos, admzero) in enumerate(src):
        for c in admpos:
            j = pos_targets.index(c)
            assert alpha[i] + beta[j] >= 1
        if admzero and z > 0:
            assert alpha[i] + beta[len(pos_targets)] >= 1
    cut = sum(src[i][3] * alpha[i] for i in range(P))
    for j, c in enumerate(pos_targets):
        cut += n[c] * beta[j]
    if z > 0:
        cut += z * beta[len(pos_targets)]
    assert cut == B, (cut, B)
    return B, {
        "q": q, "m": m, "Delta": sum(lam), "h": h, "z": z,
        "B": B, "cut": cut,
        "alpha": alpha, "beta": beta,
        "src": src, "pos_targets": pos_targets,
        "source_capacity_total": sum(g[3] for g in groups),
    }


def B0_Binf(lam, q):
    """B0 = B(z=0), Binf = B(z sufficiently large)."""
    lam = tuple(lam)
    h = len(lam)
    P = h * (h + 1) // 2
    B0 = match_B(lam, q, h + 1)
    Binf = match_B(lam, q, h + 1 + P)
    return B0, Binf


def min_margin_partition(lam, q, M=20):
    """Exact minimum over m>=M of W_bound=m*Delta-B(q,lambda,m)(q+Delta).

    By the critical-m theorem (verified in check_critical_m.py),
        B(z) = min(Binf, B0+z),
        m* = max(M, h+1+Binf-B0),
        W_min = m*Delta - Binf(q+Delta).
    """
    lam = tuple(lam)
    h = len(lam)
    Delta = sum(lam)
    B0, Binf = B0_Binf(lam, q)
    Z = Binf - B0
    m_star = h + 1 + Z
    m = max(M, m_star)
    B = match_B(lam, q, m)
    assert B == Binf, (B, Binf, lam, q, m, Z)
    W = m * Delta - B * (q + Delta)
    return {
        "q": q, "h": h, "Delta": Delta, "B0": B0, "Binf": Binf,
        "Z": Z, "m_star": m_star, "m": m, "B": B, "W_min": W,
    }


def direct_margin(lam, q, m):
    """Direct W_bound for a single (q,lambda,m), with exact dual certificate."""
    res = match_B(lam, q, m, return_dual=True)
    if res is None:
        return None
    B, cert = res
    Delta = sum(lam)
    return {
        "q": q, "m": m, "Delta": Delta, "h": len(lam),
        "z": m - 1 - len(lam), "B": B,
        "W": m * Delta - B * (q + Delta),
        "dual_cut": cert["cut"],
    }


# ---------------------------------------------------------------------------
# Typed (delta-bit aware) value-level relaxation
# ---------------------------------------------------------------------------
def typed_valid(pos_types, z0, z1, m, q):
    """Check that a typed value counts assignment is formally valid.

    pos_types[a] = (n0,n1) counts of residues with positive deficit a and
    type bits 0/1.  z0,z1 counts of zero-deficit targets of type 0/1.
    Validity: n_{q-1,1}=0; z0>=1; total type1 <= m-2; total residues m-1.
    """
    h = sum(n0 + n1 for n0, n1 in pos_types.values())
    assert z0 >= 0 and z1 >= 0 and z0 >= 1
    assert h + z0 + z1 == m - 1
    for a, (n0, n1) in pos_types.items():
        assert n0 >= 0 and n1 >= 0 and n0 + n1 >= 1
        if a == q - 1:
            assert n1 == 0, "deficit q-1 cannot have type 1"
    rho = sum(n1 for _, n1 in pos_types.values()) + z1
    assert 0 <= rho <= m - 2
    return rho


def typed_admissible(a, ta, b, tb, c, tc, q, selfpair):
    """Admissibility with fixed type bits (da=ta, db=tb, dc=tc)."""
    if selfpair and ta != tb:
        return False
    eta = a + b - c - q
    if eta < -1 or eta > 1:
        return False
    for eps in (0, 1):
        if eta != eps + tc - ta - tb:
            continue
        if eps == 0 and ta + tb >= 1 and tc != 1:
            continue
        if eps == 1 and not (ta == 1 and tb == 1) and tc != 0:
            continue
        return True
    return False


def typed_match_B(pos_types, z0, z1, q, m, return_dual=False):
    """Exact max typed b-matching for fixed typed counts."""
    typed_valid(pos_types, z0, z1, m, q)
    vals = sorted(a for a, (n0, n1) in pos_types.items() if n0 + n1 > 0)
    # Source pair groups (a,ta,b,tb,selfpair,cap)
    groups = []
    for ai, a in enumerate(vals):
        n0, n1 = pos_types[a]
        nt = [n0, n1]
        for ta in (0, 1):
            if nt[ta] > 0:
                groups.append((a, ta, a, ta, True, nt[ta]))
        for ta in (0, 1):
            for tb in range(ta, 2):
                if ta == tb:
                    cap = nt[ta] * (nt[ta] - 1) // 2
                else:
                    cap = nt[0] * nt[1]
                if cap > 0:
                    groups.append((a, ta, a, tb, False, cap))
        for bi in range(ai + 1, len(vals)):
            b = vals[bi]
            mb = [pos_types[b][0], pos_types[b][1]]
            for ta in (0, 1):
                for tb in (0, 1):
                    cap = nt[ta] * mb[tb]
                    if cap > 0:
                        groups.append((a, ta, b, tb, False, cap))
    # Positive typed targets
    pos_targets = []
    for c in vals:
        n0, n1 = pos_types[c]
        for tc in (0, 1):
            if (n0, n1)[tc] > 0:
                pos_targets.append((c, tc))
    zero_targets = []
    if z0 > 0:
        zero_targets.append((0, 0))
    if z1 > 0:
        zero_targets.append((0, 1))
    src = []
    for a, ta, b, tb, sp, cap in groups:
        admpos = [ct for ct in pos_targets
                  if typed_admissible(a, ta, b, tb, ct[0], ct[1], q, sp)]
        admzero = [ct for ct in zero_targets
                   if typed_admissible(a, ta, b, tb, 0, ct[1], q, sp)]
        if admpos or admzero:
            src.append((a, ta, b, tb, sp, cap, admpos, admzero))
    P = len(src)
    T = len(pos_targets) + len(zero_targets)
    S = 0
    sbase = 1
    tbase = 1 + P
    sink = 1 + P + T
    din = Dinic(sink + 1)
    for i, (a, ta, b, tb, sp, cap, admpos, admzero) in enumerate(src):
        din.add(S, sbase + i, cap)
        for ct in admpos:
            j = pos_targets.index(ct)
            din.add(sbase + i, tbase + j, cap)
        for ct in admzero:
            j = len(pos_targets) + zero_targets.index(ct)
            din.add(sbase + i, tbase + j, cap)
    for j, ct in enumerate(pos_targets):
        c, tc = ct
        din.add(tbase + j, sink, pos_types[c][tc])
    for j, ct in enumerate(zero_targets):
        capz = z0 if ct[1] == 0 else z1
        din.add(tbase + len(pos_targets) + j, sink, capz)
    B = din.flow(S, sink)
    if not return_dual:
        return B
    reach = [False] * (sink + 1)
    reach[S] = True
    dq = deque([S])
    while dq:
        u = dq.popleft()
        for v, c, _ in din.g[u]:
            if c > 0 and not reach[v]:
                reach[v] = True
                dq.append(v)
    alpha = [0 if reach[sbase + i] else 1 for i in range(P)]
    beta = [1 if reach[tbase + j] else 0 for j in range(T)]
    for i, (a, ta, b, tb, sp, cap, admpos, admzero) in enumerate(src):
        for ct in admpos:
            assert alpha[i] + beta[pos_targets.index(ct)] >= 1
        for ct in admzero:
            assert alpha[i] + beta[len(pos_targets) + zero_targets.index(ct)] >= 1
    cut = sum(src[i][5] * alpha[i] for i in range(P))
    for j, ct in enumerate(pos_targets):
        c, tc = ct
        cut += pos_types[c][tc] * beta[j]
    for j, ct in enumerate(zero_targets):
        cut += (z0 if ct[1] == 0 else z1) * beta[len(pos_targets) + j]
    assert cut == B, (cut, B)
    return B, {"B": B, "cut": cut, "alpha": alpha, "beta": beta,
               "src": src, "pos_targets": pos_targets,
               "zero_targets": zero_targets}
