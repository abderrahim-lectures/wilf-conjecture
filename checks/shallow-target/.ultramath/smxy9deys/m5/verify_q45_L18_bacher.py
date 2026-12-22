#!/usr/bin/env python3
"""Exact resolution of open_q4_q5_L18 via Bacher's conductor<=200 theorem.

All arithmetic is exact Python integer arithmetic (no floating point).
Run from the repository root:

    python3 research/easy-axiom-2/m5/verify_q45_L18_bacher.py

What is checked here (exact finite computation):
  * all deficit partitions lambda of Delta=L-q for (q,L)=(4,18),(5,18);
  * the exact B3/B_match filters of research/completion-pq-gapj-2;
  * the resulting survivor list is exactly 173 + 37 (lambda,m) pairs;
  * every survivor satisfies q*m <= 176;
  * hence every (lambda,m,rho) task has conductor c=q*m-rho <= 176 < 200.

External input (located primary source): Bacher, arXiv:2604.25051v11
(2026-12-02), abstract and Section 6.3, states and proves (by exhaustive
pruned tree search, no conjectures) that Wilf's conjecture holds for all
numerical semigroups of conductor <= 200.  Consequently every semigroup
with q in {4,5}, |L|=18 has W>=0: if its (lambda,m) is not a survivor,
the exact integer inequalities below already give W>=0; if it is a
survivor, its conductor is <=176 and Bacher's theorem gives W>=0.
"""
from collections import Counter, deque
import json

# ----------------------------------------------------------------------
# Exact admissibility predicate (0.3), reproduced from
# research/completion-pq-gapj/fast_b3.py and match_b3.py.
# ----------------------------------------------------------------------
def adm(a, b, c, q):
    s0 = a + b - q
    if c == 0:
        if s0 not in (-1, 0, 1):
            return False
        return not (s0 == -1 and (a > q - 2 or b > q - 2))
    if c not in (s0 - 1, s0, s0 + 1) or c < 0:
        return False
    if c == s0 + 1 and (a > q - 2 or b > q - 2):
        return False
    return True


def partitions(n, mx=None):
    if n == 0:
        yield ()
        return
    if mx is None or mx > n:
        mx = n
    for x in range(mx, 0, -1):
        for rest in partitions(n - x, min(x, n - x)):
            yield (x,) + rest


def b3_counts(lam, q):
    """Exact (P_pos, P_any) of fast_b3.py."""
    mult = Counter(lam)
    vals = sorted(mult)
    Ppos = Pany = 0
    def adm_zero(a, b):
        s0 = a + b - q
        return (s0 in (-1, 0, 1)) and (s0 != -1 or (a <= q - 2 and b <= q - 2))
    def adm_pos(a, b):
        s0 = a + b - q
        for c in (s0 - 1, s0, s0 + 1):
            if c >= 1 and c in mult:
                if c == s0 + 1 and (a > q - 2 or b > q - 2):
                    continue
                return True
        return False
    for i, a in enumerate(vals):
        na = mult[a]
        if adm_pos(a, a):
            Ppos += na; Pany += na
        elif adm_zero(a, a):
            Pany += na
        if na >= 2:
            mlt = na * (na - 1) // 2
            if adm_pos(a, a):
                Ppos += mlt; Pany += mlt
            elif adm_zero(a, a):
                Pany += mlt
        for b in vals[i + 1:]:
            mlt = na * mult[b]
            if adm_pos(a, b):
                Ppos += mlt; Pany += mlt
            elif adm_zero(a, b):
                Pany += mlt
    return Ppos, Pany


class Dinic:
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]
    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])
    def flow(self, s, t):
        ans = 0
        while True:
            lv = [-1] * self.n; lv[s] = 0; dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, c, r in self.g[u]:
                    if c > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1; dq.append(v)
            if lv[t] < 0:
                return ans
            it = [0] * self.n
            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(self.g[u]):
                    e = self.g[u][it[u]]; v, c, r = e
                    if c > 0 and lv[v] == lv[u] + 1:
                        d = dfs(v, min(f, c))
                        if d:
                            e[1] -= d; self.g[v][r][1] += d; return d
                    it[u] += 1
                return 0
            while True:
                f = dfs(s, 10 ** 18)
                if not f:
                    break
                ans += f


def b_counts_and_match(lam, q, m):
    """Exact (P_pos, P_any, B_match, h) of match_b3.py."""
    mult = Counter(lam); vals = sorted(mult)
    h = len(lam); z = m - 1 - h
    pairs = []
    for i, a in enumerate(vals):
        na = mult[a]
        pairs.append((a, a, na))
        if na >= 2:
            pairs.append((a, a, na * (na - 1) // 2))
        for b in vals[i + 1:]:
            pairs.append((a, b, na * mult[b]))
    Ppos = Pany = 0
    targets = vals + [0]
    for a, b, mlt in pairs:
        pos = any(adm(a, b, c, q) for c in vals)
        zer = adm(a, b, 0, q)
        if pos:
            Ppos += mlt
        if pos or zer:
            Pany += mlt
    S = 0; T = 1 + len(pairs) + len(targets)
    din = Dinic(T + 1)
    for i, (a, b, mlt) in enumerate(pairs):
        node = 1 + i; din.add(S, node, mlt)
        for j, c in enumerate(targets):
            if adm(a, b, c, q):
                din.add(node, 1 + len(pairs) + j, mlt)
    for j, c in enumerate(targets):
        cap = z if c == 0 else mult[c]
        din.add(1 + len(pairs) + j, T, cap)
    Bm = din.flow(S, T)
    return Ppos, Pany, Bm, h


def main():
    cases = [(4, 18), (5, 18)]
    survivors = []
    counts = {}
    max_qm = 0
    for q, L in cases:
        Delta = L - q
        surv_q = []
        for lam in partitions(Delta, q - 1):
            Ppos, Pany = b3_counts(lam, q)
            h = len(lam)
            m0 = max(20, h + 2)
            # For m >= 2*Pany+5, m*Delta - Pany*L > 0:
            # q=4: 14*(2P+5)-18P = 10P+70 > 0
            # q=5: 13*(2P+5)-18P = 8P+65 > 0.
            assert (2 * Delta - L) * Pany + 5 * Delta > 0
            for m in range(m0, max(m0, 2 * Pany + 5)):
                B = min(Pany, Ppos + m - 1 - h)
                if m * Delta - B * L >= 0:
                    continue                    # crude B bound proves W>=0
                T = (m * Delta) // L + 1
                Ppos2, Pany2, Bm, h2 = b_counts_and_match(lam, q, m)
                assert (Ppos2, Pany2, h2) == (Ppos, Pany, h)
                if Bm < T:
                    continue                    # matching bound proves W>=0
                surv_q.append((tuple(lam), m, Ppos, Pany, Bm, T))
                max_qm = max(max_qm, q * m)
        counts[q] = len(surv_q)
        survivors.extend((q, L) + s for s in surv_q)

    assert counts == {4: 173, 5: 37}, counts
    assert len(survivors) == 210
    assert max_qm == 176, max_qm

    # Every survivor (hence every (lambda,m,rho) task, since
    # rho in [0,m-2] and c = q*m-rho) has conductor <= q*m <= 176.
    for q, L, lam, m, Ppos, Pany, Bm, T in survivors:
        assert q * m <= 176
        for rho in range(0, m - 1):
            c = q * m - rho
            assert c <= 176

    out = {
        "survivor_pairs_q4": counts[4],
        "survivor_pairs_q5": counts[5],
        "total_survivor_pairs": len(survivors),
        "max_qm": max_qm,
        "max_conductor_any_rho": max_qm,
        "Bacher_bound": 200,
        "criterion": "c <= 176 <= 200, Bacher arXiv:2604.25051v11 Sec. 6.3",
        "sample_survivors": [
            {"q": q, "lam": list(lam), "m": m, "B_match": Bm, "T": T}
            for (q, L, lam, m, Ppos, Pany, Bm, T) in survivors[:3]
        ],
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    print("SUMMARY: survivor_pairs_q4=%d survivor_pairs_q5=%d total=%d max_qm=%d <=200"
          % (counts[4], counts[5], len(survivors), max_qm))
    print("OPEN_Q4_Q5_L18 RESOLVED VIA BACHER c<=200: all 210 surviving (lambda,m) pairs have q*m<=176")

if __name__ == '__main__':
    main()
