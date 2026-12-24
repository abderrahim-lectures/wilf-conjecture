#!/usr/bin/env python3
"""Exact numerical-semigroup invariants for second-type-gaps D5.

All arithmetic is exact integer arithmetic (no floats anywhere).
A numerical semigroup is represented either by its finite gap set G
(S = N \\ G, 0 in S) or by a finite generating set.
"""
from heapq import heappush, heappop
from math import gcd


class GapSemigroup:
    """Numerical semigroup given by its finite set of gaps."""
    __slots__ = ("gaps", "F", "m", "g", "c", "_w", "_P")

    def __init__(self, gaps):
        self.gaps = frozenset(gaps)
        assert all(isinstance(x, int) and x >= 1 for x in self.gaps)
        self.F = max(self.gaps) if self.gaps else -1
        self.g = len(self.gaps)
        self.m = 1
        while self.m in self.gaps:
            self.m += 1
        self.c = self.F + 1
        self._w = None
        self._P = None

    def contains(self, x):
        if x < 0:
            return False
        return x not in self.gaps

    def apery(self):
        if self._w is not None:
            return self._w
        m = self.m
        w = [None] * m
        w[0] = 0
        pq = [(0, 0)]
        gens = [x for x in self.primitive() if x % m != 0]
        while pq:
            d, r = heappop(pq)
            if w[r] is not None and w[r] < d:
                continue
            for g in gens:
                nd = d + g
                nr = (r + g) % m
                if w[nr] is None or nd < w[nr]:
                    w[nr] = nd
                    heappush(pq, (nd, nr))
        self._w = w
        return w

    def primitive(self):
        if self._P is not None:
            return self._P
        gaps = self.gaps
        def inS(x):
            return x >= 0 and (x == 0 or x not in gaps)
        P = []
        # minimal generators are <= F + m (for N: P = [1])
        if not gaps:
            self._P = (1,)
            return self._P
        lim = self.F + self.m
        for x in range(1, lim + 1):
            if not inS(x):
                continue
            decomposable = False
            for a in range(1, x // 2 + 1):
                if inS(a) and inS(x - a):
                    decomposable = True
                    break
            if not decomposable:
                P.append(x)
        self._P = tuple(P)
        return self._P

    def primitive_via_apery(self):
        """Independent primitive computation from the Apery set."""
        if not self.gaps:
            return (1,)
        w = self.apery()
        m = self.m
        P = [m]
        # w[r] is primitive iff no r1+r2 = r mod m with w[r1]+w[r2] == w[r]
        for r in range(1, m):
            wr = w[r]
            dec = False
            for r1 in range(1, m):
                r2 = (r - r1) % m
                if r2 == 0:
                    continue
                if w[r1] + w[r2] == wr:
                    dec = True
                    break
            if not dec and wr not in P:
                # w[r] could equal m? no r nonzero
                P.append(wr)
        return tuple(sorted(set(P)))

    def pseudo_frobenius(self):
        """PF(S) = {w - m : w maximal in Ap(S,m) under y - x in S}."""
        if not self.gaps:
            return ()
        w = self.apery()
        m = self.m
        vals = sorted(set(w))
        PF = []
        for wi in vals:
            maximal = True
            for wj in vals:
                if wj == wi:
                    continue
                diff = wj - wi
                if diff > 0 and self.contains(diff):
                    maximal = False
                    break
            if maximal:
                PF.append(wi - m)
        PF = tuple(sorted(set(PF)))
        # consistency: PF are gaps with f+s in S for all s in S\{0}
        for f in PF:
            assert f in self.gaps, (f, self.gaps)
            assert (f + m) not in self.gaps
        return PF

    def invariants(self):
        F = self.F
        if F == -1:
            return dict(S="N", F=-1, c=0, g=0, m=None, ell=0, e=0, n=0,
                        P=(), d=0, q=0, rho=0, W=0, W0=0, Wform=0,
                        t=0, delta=0, A_gp=0, eps=0, PF=(),
                        d_q=0, p_q=0, two_le_2ell=True, wilf=True,
                        ap=True, elementary=False, irr=False,
                        almost_sym=False)
        m, c, g = self.m, self.c, self.g
        gaps = self.gaps
        L = [x for x in range(0, c) if x not in gaps]
        ell = len(L)
        P = self.primitive()
        P2 = self.primitive_via_apery()
        assert P == P2, (P, P2)
        e = len(P)
        n = sum(1 for x in P if x < c)
        q = (c + m - 1) // m
        rho = q * m - c
        d = c - 2 * ell
        W = e * ell - c
        # A_gp and eps from gaps
        A_gp = 0
        eps = 0
        for x in range(1, F + 1):
            if x in gaps and (F - x) in gaps:
                if x < F - x:
                    A_gp += 1
                elif x == F - x:
                    eps = 1
        assert d == 2 * A_gp + eps, (d, A_gp, eps)
        assert 0 <= eps <= 1
        PF = self.pseudo_frobenius()
        t = len(PF)
        delta = d - (t - 1)
        assert delta >= 0, (d, t)
        # W = (e-2)*ell - d
        assert W == (e - 2) * ell - d
        # AP criterion
        ap = True
        for x in range(1, F + 1):
            if x in gaps and (F + m + 1 - x) in gaps:
                ap = False
                break
        elementary = F < 2 * m
        irr = (2 * g == (F + 1 if F % 2 == 1 else F + 2))
        # lemma19: ceil((F+1)/2) = g
        assert irr == ((F + 2) // 2 == g)
        almost_sym = (2 * ell + t == F + 2)
        w = self.apery()
        p_q = sum(1 for x in P if x >= c)
        # e = n + p_q and d_q = m - p_q for every non-N semigroup
        assert e == n + p_q, (e, n, p_q)
        d_q = m - p_q
        W0 = n * ell - q * d_q + rho
        assert W == W0 + p_q * (ell - q)
        assert W == e * ell - c
        return dict(S=sorted(set(gaps)), F=F, c=c, g=g, m=m, ell=ell, e=e, n=n,
                    P=P, d=d, q=q, rho=rho, W=W, Wform=(e - 2) * ell - d,
                    t=t, delta=delta, A_gp=A_gp, eps=eps, PF=PF,
                    d_q=d_q, p_q=p_q, W0=W0,
                    ap=ap, elementary=elementary, irr=irr,
                    almost_sym=almost_sym,
                    two_le_2ell=(d <= 2 * ell),
                    wilf=(W >= 0))


def enumerate_by_genus(max_genus):
    """Exact tree enumeration of all numerical semigroups of genus <= max_genus."""
    counts = {}
    all_sg = []

    def children(sg):
        msg = sg.primitive()
        F = sg.F
        for x in msg:
            if x > F:
                yield GapSemigroup(sg.gaps | {x})

    # N (gaps empty) special children: primitive is (1,)
    start = GapSemigroup(frozenset())
    counts[0] = 1
    all_sg.append(start)
    # BFS
    frontier = [start]
    g = 0
    while g < max_genus:
        nxt = []
        for sg in frontier:
            for ch in children(sg):
                nxt.append(ch)
        g += 1
        counts[g] = len(nxt)
        all_sg.extend(nxt)
        frontier = nxt
    return all_sg, counts


if __name__ == "__main__":
    # quick self-test through genus 10
    sg_list, counts = enumerate_by_genus(10)
    exp = {0:1,1:1,2:2,3:4,4:7,5:12,6:23,7:39,8:67,9:118,10:204}
    assert counts == exp, counts
    print("genus counts OK", counts, "total", len(sg_list))
