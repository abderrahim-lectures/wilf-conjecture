#!/usr/bin/env python3
"""Exact reference implementation for numerical-semigroup invariants (Wilf project).

Conventions (project):
  m = multiplicity, c = conductor, q = ceil(c/m), rho = q*m - c,
  A = Ap(S,m) (length m, A[r] == r mod m, A[0]=0),
  I_i = [i*m-rho, (i+1)*m-rho) for i=0..q  (S_q = [c, c+m)),
  raw_alpha_i = |A cap I_i|,  sum_i raw_alpha_i = m,
  P = primitive (minimal generator) set, e = |P|,
  n = |P cap L|, L = S cap [0,c), p_q = |P cap S_q|,
  d_q = |D cap S_q| = m - p_q, d = |A cap D| = m - e,
  delta(A*) = sum_{a in A*} delta(a) = |L| - q,
  W = e|L| - c, W0 = n|L| - q*d_q + rho = n*delta(A*) - q*d + rho.
All arithmetic is exact integer arithmetic.
"""
from math import gcd
import heapq

def apery_from_gens(gens):
    """Apery set A[r] = min{s in <gens> : s == r mod m} by Dijkstra on Z/m."""
    gens = sorted(set(int(g) for g in gens if g > 0))
    m = min(gens)
    if m == 1:
        return (0,)
    assert gcd(*gens) == 1, "gcd of generators must be 1"
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if dist[r] is not None and dist[r] < d:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(x is not None for x in dist)
    return tuple(dist)

def kunz_to_apery(x):
    """x = (x_1,...,x_{m-1}) Kunz coordinates -> Apery tuple."""
    m = len(x) + 1
    A = [0] * m
    for i in range(1, m):
        A[i] = i + int(x[i - 1]) * m
    return tuple(A)

def apery_to_kunz(A):
    m = len(A)
    assert A[0] == 0
    return tuple((A[i] - i) // m for i in range(1, m))

def valid_kunz(x):
    """Kunz inequalities for x=(x_1,...,x_{m-1})."""
    m = len(x) + 1
    if any(v < 1 for v in x):
        return False
    xi = [0] + list(x)
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            if s < m:
                if xi[i] + xi[j] < xi[s]:
                    return False
            elif s > m:
                if xi[i] + xi[j] + 1 < xi[s - m]:
                    return False
    return True

class NS:
    """Numerical semigroup given by its Apery set w.r.t. its multiplicity."""
    def __init__(self, apery):
        A = tuple(int(v) for v in apery)
        m = len(A)
        assert m >= 1 and A[0] == 0
        for r in range(m):
            assert A[r] >= 0 and A[r] % m == r, (r, A[r], m)
        for i in range(m):
            for j in range(m):
                if A[i] + A[j] < A[(i + j) % m]:
                    raise ValueError("not an Apery set")
        self.A = A
        self.m = m
        self.maxA = max(A)
        self.c = self.maxA - m + 1
        self.q = (self.c + m - 1) // m if self.c > 0 else 0
        self.rho = self.q * m - self.c
        # D cap A = decomposable Apery elements = (A* + A*) cap A
        Aset = set(A)
        dec = set()
        Apos = sorted(a for a in A if a > 0)
        for b in Apos:
            for cval in Apos:
                s = b + cval
                if s > self.maxA:
                    break
                if s in Aset:
                    dec.add(s)
        self.A_dec = dec
        self.d = len(dec)          # |A cap D| = m - e
        self.P = sorted(set([m] + [a for a in A if a > 0 and a not in dec]))
        self.e = len(self.P)
        assert self.e == m - self.d
        self.L_size = sum(self.delta(a) for a in A) if self.q > 0 else (1 if m == 1 else 0)
        self.delta_star = self.L_size - self.q
        self.n = sum(1 for p in self.P if p < self.c)
        self.p_q = sum(1 for p in self.P if p >= self.c)
        assert self.n + self.p_q == self.e
        self.d_q = m - self.p_q
        self.raw_alpha = [0] * (self.q + 1)
        for a in A:
            i = (a + self.rho) // m
            assert 0 <= i <= self.q and i * m - self.rho <= a < (i + 1) * m - self.rho
            self.raw_alpha[i] += 1
        assert sum(self.raw_alpha) == m
        self.W = self.e * self.L_size - self.c
        self.W0 = self.n * self.L_size - self.q * self.d_q + self.rho
        # identities checked here on every constructed semigroup
        assert self.W == self.W0 + self.p_q * (self.L_size - self.q)
        assert self.W == self.W0 + self.p_q * self.delta_star
        assert self.W == self.e * self.delta_star - self.q * self.d + self.rho
        assert self.W0 == self.n * self.delta_star - self.q * self.d + self.rho
        assert self.q * self.W == self.L_size * self.W0 - (self.L_size - self.q) * (self.n * self.L_size - self.c)
        if self.q > 0:
            assert self.d_q == sum(self.raw_alpha[:-1]) + (self.raw_alpha[-1] - self.p_q)
        self.p = [0] * (self.q + 1)
        for pval in self.P:
            j = (pval + self.rho) // m
            if 0 <= j <= self.q:
                self.p[j] += 1
        self.profile = tuple(self.p[1:self.q]) if self.q >= 1 else ()
        self._primitive_verified = False

    def delta(self, a):
        """delta(a) = ceil((c-a)/m): unique integer with a + delta(a)*m in [c, c+m-1]."""
        if self.c == 0:
            return 0
        return (self.c - a + self.m - 1) // self.m

    def contains(self, s):
        if s < 0:
            return False
        r = s % self.m
        return s >= self.A[r]

    def verify_primitives(self):
        """Brute-force check that P = {s in S* : s <= c+m-1, s not a sum of two S*}."""
        if self._primitive_verified:
            return True
        if self.m == 1:
            self._primitive_verified = True
            return True
        m, c = self.m, self.c
        top = c + m - 1
        Sset = {s for s in range(0, top + 1) if self.contains(s)}
        prim = set()
        for s in sorted(Sset):
            if s == 0:
                continue
            if not any((s - a) in Sset for a in range(m, s - m + 1) if a in Sset):
                prim.add(s)
        assert sorted(prim) == self.P, (sorted(prim), self.P)
        self._primitive_verified = True
        return True

    def summary(self):
        return dict(m=self.m, c=self.c, q=self.q, rho=self.rho, e=self.e,
                    n=self.n, p_q=self.p_q, L=self.L_size, d_q=self.d_q,
                    d=self.d, delta_star=self.delta_star,
                    raw_alpha=tuple(self.raw_alpha), profile=self.profile,
                    W=self.W, W0=self.W0, P=tuple(self.P), A=self.A)

def apery_from_gens_and_conductor(gens, c):
    """Apery set of S = <gens> U [c, inf). Requires gens to generate a semigroup
    whose conductor is <= c? Not necessary: S = <gens> U [c,inf) is a numerical
    semigroup iff gcd(gens)=1 (then all large integers in <gens>) and c >= m.
    A[r] = min(A_<gens>[r], smallest n >= c with n == r mod m)."""
    Ag = apery_from_gens(gens)
    m = min(gens)
    A = []
    for r in range(m):
        cand = c + ((r - c) % m)
        A.append(min(Ag[r], cand))
    return tuple(A)

def ns_from_gens_and_conductor(gens, c):
    return NS(apery_from_gens_and_conductor(gens, c))

def ns_from_gens(gens):
    return NS(apery_from_gens(gens))

def ns_from_kunz(x):
    return NS(kunz_to_apery(x))

if __name__ == "__main__":
    tests = [
        ([3, 7], dict(c=12, q=4, rho=0, e=2, n=2, p_q=0, L=6, d_q=3, W=0, W0=0)),
        ([4, 5, 7], dict(c=7, q=2, rho=1, e=3, n=2, p_q=1, L=3, d_q=3, W=2, W0=1)),
    ]
    for gens, exp in tests:
        s = ns_from_gens(gens)
        s.verify_primitives()
        d = s.summary()
        print(gens, {k: d[k] for k in ('m','c','q','rho','e','n','p_q','L','d_q','d','delta_star','raw_alpha','profile','W','W0')})
        for k, v in exp.items():
            assert d[k] == v, (gens, k, d[k], v)
    for gens, c in (([14, 22, 23], 56), ([60, 91, 94, 98], 240), ([19, 26, 27], 90),
                    ([4677, 5681, 5682, 5737, 5747], 52794), ([2000, 2239, 2240], 38380)):
        s = ns_from_gens_and_conductor(gens, c)
        d = s.summary()
        print(gens, c, {k: d[k] for k in ('m','c','q','rho','e','n','p_q','L','d_q','d','delta_star','raw_alpha','profile','W','W0')})
    print("self-test OK")
