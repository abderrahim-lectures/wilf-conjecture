#!/usr/bin/env python3
"""Exact numerical-semigroup and series-invariant core.

All arithmetic uses Python integers (no floating point).  A numerical
semigroup S is represented by its multiplicity m and its Apéry vector
w[0..m-1] (w[r] = min{x in S : x == r mod m}); membership is exact:
x in S iff x >= w[x % m].
"""
from functools import lru_cache
from math import comb
import heapq


def apery_from_generators(gens):
    """Exact Apéry vector w.r.t. min(gens), by Dijkstra on Z/mZ."""
    gens = sorted(set(int(g) for g in gens if g > 0))
    if not gens:
        raise ValueError("no positive generators")
    m = gens[0]
    INF = None
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if dist[r] != d:
            continue
        for g in gens[1:]:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    if any(x is None for x in dist):
        raise ValueError("generators do not generate Z/mZ")
    return m, dist


class Semigroup:
    """Numerical semigroup from minimal generators (or multiplicity + Apéry)."""

    def __init__(self, gens=None, m=None, apery=None):
        if gens is not None:
            self.gens_input = sorted(set(int(g) for g in gens if g > 0))
            self.m, w = apery_from_generators(self.gens_input)
        else:
            self.m = int(m)
            w = [int(x) for x in apery]
            if len(w) != self.m or w[0] != 0:
                raise ValueError("bad Apéry vector")
            if any((w[r] - r) % self.m != 0 or w[r] < r for r in range(self.m)):
                raise ValueError("bad Apéry congruence")
        self.w = list(w)
        # Frobenius = max(Ap) - m, conductor = F+1 = max(Ap)-m+1
        self.F = max(self.w) - self.m
        self.c = self.F + 1
        self.genus = sum(1 for x in range(1, self.c) if not self.contains(x))
        # min2[r] = min positive sum of two nonzero S elements == r (mod m)
        INF = 10 ** 18
        min2 = [INF] * self.m
        ww = self.w
        for a in range(self.m):
            wa = ww[a] + (self.m if a == 0 else 0)
            for b in range(self.m):
                wb = ww[b] + (self.m if b == 0 else 0)
                r = (a + b) % self.m
                v = wa + wb
                if v < min2[r]:
                    min2[r] = v
        self.min2 = min2
        # minimal generators: m plus indecomposable nonzero Apery elements
        P = [self.m]
        for r in range(1, self.m):
            if min2[r] > ww[r]:
                P.append(ww[r])
        self.P = sorted(P)
        self.e = len(self.P)

    def contains(self, x):
        if x < 0:
            return False
        return x >= self.w[x % self.m]

    def is_canonical_generators(self):
        """Check P as computed is a minimal generating set (every non-m element in Ap)."""
        return all(self.w[x % self.m] == x for x in self.P if x != self.m)

    # ---- series invariants ----
    def invariants(self):
        m, c = self.m, self.c
        if c == 0:  # N
            q = 0; rho = 0
        else:
            q = (c + m - 1) // m
            rho = q * m - c
        L = [x for x in range(c) if self.contains(x)]
        ell = len(L)
        P = self.P
        PinL = [x for x in P if x < c]
        n = len(PinL)
        # levels I_j = [j*m-rho, (j+1)*m-rho)
        def level(x):
            if rho <= x < m - rho:
                return 1
            # general: j = floor((x+rho)/m), but I_0 contains 0 and maybe? For x>=1
            return (x + rho) // m
        # Apéry set X = {w[r]}, d_q = |(S_+ + S_+) cap I_q|
        # compute D explicitly from sums of positive elements < c+m
        # any x in I_q=[c,c+m) is in D iff it is sum of two positive S elements
        # minimal positive element is m, so sum of two positive S elements >= 2m.
        dq = 0
        Dq = []
        for x in range(c, c + m):
            if self.min2[x % m] <= x:
                dq += 1
                Dq.append(x)
        # profile p_j = |P cap I_j| for 1..q (P_q are generators >= c)
        p = [0] * (q + 1)
        for x in P:
            j = level(x)
            if 0 <= j <= q:
                p[j] += 1
        # alpha_j = |X_j cap ...|; for j<=q-1 |X cap I_j|, alpha_q = |X_q \ P|
        alpha = [0] * (q + 1)
        if q >= 1:
            alpha[0] = 1  # X_0 = {0}? Check: X=Ap has m elements; w[0]=0 in I_0? I_0=[-rho,m-rho) contains 0 and saves? yes w[0]=0.
        for r in range(1, m):
            j = level(self.w[r])
            if 0 <= j <= q - 1:
                alpha[j] += 1
        # level-q Apéry elements excluding top primitives
        Pq = set(x for x in P if level(x) == q)
        Xq = [self.w[r] for r in range(1, m) if level(self.w[r]) == q]
        alpha[q] = sum(1 for x in Xq if x not in Pq)
        p_q = p[q] if q >= 1 else 0
        H = sum(alpha[:q]) if q >= 1 else 1
        W0 = n * ell - q * dq + rho
        W = self.e * ell - c
        # consistency checks (q>=2; q=1 is the degenerate S={0} union [m,inf))
        if q >= 2:
            assert sum(p[1:q + 1]) == self.e, (p, self.e)
            assert sum(p[1:q]) == n, (p, n)
            assert dq == m - p_q, (dq, m, p_q)
            assert H == m - alpha[q] - p_q, (H, m, alpha, p)
            assert W == W0 + p_q * (ell - q), (W, W0, p_q, ell, q)
            assert ell == sum((q - i) * alpha[i] for i in range(q)), (ell, alpha, q)
        else:
            assert dq == 0 and W == W0
        return dict(m=m, c=c, F=self.F, e=self.e, ell=ell, n=n, q=q, rho=rho,
                    d_q=dq, W0=W0, W=W, p=p, alpha=alpha,
                    P=P, L=L, PinL=PinL, Dq=Dq, a2=(P[1] if len(P) > 1 else None))

    # ---- Spirito S3 objects ----
    def s3_data(self):
        inv = self.invariants()
        c, m = self.c, self.m
        a2 = inv['a2']
        # partition of P\{m}; note generators could equal c+m? no, <c+m
        P1 = [a for a in self.P if a != m and 3 * a > c + m and 2 * a < c + m]
        P2 = [a for a in self.P if a != m and 2 * a >= c + m and 3 * a < 2 * (c + m)]
        P3 = [a for a in self.P if a != m and 3 * a >= 2 * (c + m) and a < c + m]
        # every non-m generator must lie in exactly one class when a2>(c+m)/3
        A = sorted(set(a % m for a in self.P))
        A1 = sorted(set(a % m for a in P1))
        A2 = sorted(set(a % m for a in P2))
        A3 = sorted(set(a % m for a in P3))
        # sumsets
        def sums(X, Y):
            return sorted(set((x + y) % m for x in X for y in Y))
        Ap = set(self.w)
        Sigma = []
        for a in P1:
            for b in P2:
                if a + b in Ap:
                    Sigma.append((a, b))
        # maximum bipartite matching size sigma (Kuhn)
        adj = {a: [] for a in P1}
        for a, b in Sigma:
            adj[a].append(b)
        match_b = {}
        def dfs(a, seen):
            for b in adj[a]:
                if b in seen:
                    continue
                seen.add(b)
                if b not in match_b or dfs(match_b[b], seen):
                    match_b[b] = a
                    return True
            return False
        sigma = 0
        for a in P1:
            if dfs(a, set()):
                sigma += 1
        return dict(inv=inv, a2=a2, P1=P1, P2=P2, P3=P3,
                    q1=len(P1), q2=len(P2), q3=len(P3),
                    A=A, A1=A1, A2=A2, A3=A3,
                    A1A1=sums(A1, A1), A1A2=sums(A1, A2),
                    Sigma=Sigma, sigma=sigma)


def semigroups_by_genus(G):
    """All numerical semigroups of genus <= G, exact via Kunz vectors.

    genus(S) = sum_{r=1}^{m-1} k_r for the Kunz coordinates w[r]=m*k_r+r,
    and m <= 2G+1.  Every Kunz vector is checked for all closure inequalities.
    Returns a list of Semigroup objects (includes N at genus 0).
    """
    G = int(G)
    out = [Semigroup(m=1, apery=[0])]
    for m in range(2, 2 * G + 2):
        k = [0] * m

        def partial_ok(i):
            # all pairs a,b in 1..i (a<=b), target residue <= i or 0
            for a in range(1, i + 1):
                for b in range(a, i + 1):
                    s = a + b
                    if s < m:
                        if s <= i and k[a] + k[b] < k[s]:
                            return False
                    else:
                        s -= m
                        if s != 0 and s <= i and k[a] + k[b] + 1 < k[s]:
                            return False
            return True

        def dfs(i, rem):
            if i == m:
                w = [0] + [m * k[r] + r for r in range(1, m)]
                out.append(Semigroup(m=m, apery=w))
                return
            for val in range(1, rem + 1):
                k[i] = val
                if partial_ok(i):
                    dfs(i + 1, rem - val)
            k[i] = 0

        dfs(1, G)
    return out


def kunz_semigroups(m, max_k=20, max_q=None):
    """Enumerate all numerical semigroups of multiplicity m with Kunz
    coordinates k_r in 1..max_k (and max k_r <= max_q if given)."""
    m = int(m)
    if m == 1:
        yield Semigroup(m=1, apery=[0])
        return
    K = max_k if max_k is not None else 20
    k = [0] * m

    def partial_ok(i):
        for a in range(1, i + 1):
            for b in range(a, i + 1):
                s = a + b
                if s < m:
                    if s <= i and k[a] + k[b] < k[s]:
                        return False
                else:
                    s -= m
                    if s != 0 and s <= i and k[a] + k[b] + 1 < k[s]:
                        return False
        return True

    def dfs(i):
        if i == m:
            w = [0] + [m * k[r] + r for r in range(1, m)]
            yield Semigroup(m=m, apery=w)
            return
        for val in range(1, K + 1):
            if max_q is not None and val > max_q:
                break
            k[i] = val
            if partial_ok(i):
                yield from dfs(i + 1)
        k[i] = 0

    yield from dfs(1)


def kunz_semigroups(m, max_k=None, max_q=None):
    """Enumerate all Kunz vectors for multiplicity m with k_i<=max_k and
    q'=max_i k_i <= max_q (or exact depth q = max k_i). Returns list of Semigroup."""
    m = int(m)
    if m == 1:
        yield Semigroup(m=1, apery=[0])
        return
    # k[0]=0; k[i] in 1..K
    K = max_k if max_k is not None else 20
    k = [0] * m
    res = []

    def valid_partial(i):
        # check inequalities among assigned indices 1..i
        for a in range(1, i + 1):
            for b in range(a, i + 1):
                s = a + b
                if s < m:
                    if s <= i and k[a] + k[b] < k[s]:
                        return False
                else:
                    s -= m
                    if s == 0:
                        continue
                    if s <= i and k[a] + k[b] + 1 < k[s]:
                        return False
        return True

    def dfs(i):
        if i == m:
            w = [0] + [m * k[r] + r for r in range(1, m)]
            yield Semigroup(m=m, apery=w)
            return
        for val in range(1, K + 1):
            if max_q is not None and val > max_q:
                break
            k[i] = val
            if valid_partial(i):
                yield from dfs(i + 1)
        k[i] = 0

    # generator cannot be shared with yield from recursion inside nested? fine
    return dfs(1)


if __name__ == "__main__":
    S = Semigroup(gens=[4, 7])
    print(S.P, S.invariants())
