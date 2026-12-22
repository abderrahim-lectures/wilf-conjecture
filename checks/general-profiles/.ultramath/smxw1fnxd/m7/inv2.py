#!/usr/bin/env python3
"""Exact invariants of S = <gens> union [c, infinity) (c optional). Fast version."""
from math import comb
import heapq


def apery_from_gens(gens):
    gens = sorted(set(gens))
    m = gens[0]
    INF = 10**18
    w = [INF] * m
    w[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > w[r]:
            continue
        for g in gens:
            nd = d + g
            nr = nd % m
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return m, w


class Semigroup:
    """S = <gens> union [c,inf).  If c is None, compute c = conductor of <gens>."""

    def __init__(self, gens, c=None):
        gens = sorted(set(gens))
        m, w = apery_from_gens(gens)
        if c is None:
            c = max(w) - m + 1
        else:
            rch = bytearray(c)
            rch[0] = 1
            for x in range(c):
                if rch[x]:
                    for g in gens:
                        if x + g < c:
                            rch[x + g] = 1
            for res in range(m):
                x = res
                while x < c and not rch[x]:
                    x += m
                if w[res] > x:
                    w[res] = x
            c = max(w) - m + 1
        self.m = m
        self.w = w
        self.c = c
        self.G = gens
        rch = bytearray(c)
        rch[0] = 1
        for x in range(c):
            if rch[x]:
                for g in gens:
                    if x + g < c:
                        rch[x + g] = 1
        self._r = rch
        wpos = sorted(set([v for v in w if v > 0] + [m]))
        self._apos = wpos
        P = []
        for x in range(1, 2 * c):
            if not self.inS(x):
                continue
            dec = False
            for a in wpos:
                if a >= x:
                    break
                if self.inS(x - a):
                    dec = True
                    break
            if not dec:
                P.append(x)
        self.P = P
        self.compute()

    def inS(self, x):
        if x < 0:
            return False
        return x >= self.c or bool(self._r[x])

    def decomposable(self, x):
        if x <= 0 or not self.inS(x):
            return False
        for a in self._apos:
            if a >= x:
                break
            if self.inS(x - a):
                return True
        return False

    def compute(self):
        m, c = self.m, self.c
        X = sorted(self.w)
        q = (c + m - 1) // m
        rho = q * m - c
        self.q, self.rho = q, rho
        P = self.P
        Pset = set(P)
        PinL = [p for p in P if p < c]
        self.PinL = PinL
        n = len(PinL)
        self.n = n
        p = [0] * (q + 1)
        for x in PinL:
            j = (x + rho) // m
            assert 1 <= j <= q - 1, (x, j, q)
            p[j] += 1
        self.p = p
        alpha = [0] * (q + 1)
        for x in X:
            j = (x + rho) // m
            if j <= q:
                alpha[j] += 1
        alpha_q = sum(1 for x in X if (x + rho) // m == q and x not in Pset)
        self.alpha_full = alpha[:]
        alpha[q] = alpha_q
        self.alpha = alpha[:q] + [alpha_q]
        Lcnt = sum(1 for x in range(c) if self.inS(x))
        self.L = Lcnt
        dq = sum(1 for x in range(c, c + m) if self.decomposable(x))
        self.d_q = dq
        self.W0 = n * Lcnt - q * dq + rho
        self.Phi = -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))
        assert self.Phi == n * n - comb(n + q - 2, q - 1)
        self.slack = self.W0 - self.Phi
        B = [x for x in PinL if x != m]
        self.B = B
        maxx = max(X)
        INF = 10**9
        minlen = [INF] * (maxx + 1)
        minlen[0] = 0
        Bs = sorted(B)
        for s in range(1, maxx + 1):
            best = INF
            for b in Bs:
                if b > s:
                    break
                v = minlen[s - b] + 1
                if v < best:
                    best = v
            minlen[s] = best
        beta = {}
        for x in X:
            if x == 0 or x == m:
                continue
            j = (x + rho) // m
            if j <= 1:
                continue
            if j == q and x in Pset:
                continue
            l = minlen[x]
            if 2 <= l < INF:
                beta[(j, l)] = beta.get((j, l), 0) + 1
        self.beta = beta
        T = {}
        for (j, r), v in beta.items():
            T[r] = T.get(r, 0) + v
        self.T = T
        self.Lp = sum((j - 1) * p[j] for j in range(1, q))
        self.Delta = self.W0 - self.Phi - rho + n * self.Lp
        val = n * (n - 1) * (q - 1) + sum(
            -q * T.get(r, 0) + n * sum((q - j) * beta.get((j, r), 0) for j in range(2, q + 1))
            for r in range(2, q + 1))
        assert self.Delta == val - self.Phi, (self.Delta, val - self.Phi)
        assert dq == n + sum(T.values())
        assert Lcnt == sum((q - i) * self.alpha_full[i] for i in range(q))
        self.h = {}
        for r in range(2, q + 1):
            for w in range(1, q - r + 1):
                self.h[(r, w)] = sum(beta.get((j, r), 0) for j in range(r, min(q, r + w - 1) + 1))

    def fmt(self):
        return (f"m={self.m} c={self.c} q={self.q} rho={self.rho} n={self.n} p={tuple(self.p[1:self.q])} "
                f"a={tuple(self.alpha)} |L|={self.L} d_q={self.d_q} W0={self.W0} Phi={self.Phi} "
                f"slack={self.slack} Lp={self.Lp} Delta={self.Delta} T={dict(sorted(self.T.items()))}")


if __name__ == '__main__':
    tests = [((5, 7), 24), ((14, 22, 23), 56), ((19, 26, 27), 90),
             ((4677, 5681, 5682, 5737, 5747), 52794)]
    for gs, c in tests:
        S = Semigroup(gs, c)
        print(S.fmt())
        print("   P=", S.P, "beta=", dict(sorted(S.beta.items())))
