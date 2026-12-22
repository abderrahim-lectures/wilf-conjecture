"""Exact invariants of a numerical semigroup given by a generator list and conductor.

All arithmetic is exact Python integer arithmetic.
"""
from math import comb, gcd
from itertools import combinations_with_replacement

def normalize_gens(gens, c):
    """S = <gens> U [c, inf).  Return canonical minimal generator list (sorted)."""
    gens = sorted(set(gens))
    if not gens:
        raise ValueError
    m = gens[0]
    # compute S below c, then primitives
    S = reach(gens, c)
    # minimal generating set of S (those not a sum of two nonzero elements)
    Sset = set(S)
    P = []
    for s in sorted(S):
        if s == 0:
            continue
        dec = False
        for a in sorted(S):
            if a == 0:
                break
            if a > s:
                break
            if s - a in Sset and s - a > 0 and s - a < s:
                dec = True
                break
        if not dec:
            P.append(s)
    return P

def reach(gens, c):
    """All elements of <gens> that are < c (0 included)."""
    gens = sorted(set(gens))
    seen = {0}
    frontier = [0]
    while frontier:
        nf = []
        for x in frontier:
            for g in gens:
                y = x + g
                if y < c and y not in seen:
                    seen.add(y)
                    nf.append(y)
        frontier = nf
    return sorted(seen)

def apery(gens, m):
    """Apéry set w.r.t. m: w[r] = min{ s in S : s = r mod m }, as dict residue -> value."""
    import heapq
    INF = float('inf')
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(d < INF for d in dist)
    return [int(d) for d in dist]

class NS:
    """Numerical semigroup S = <gens> U [c, inf) with gens the minimal generators (some may be >= c)."""
    def __init__(self, gens, c):
        self.c = c
        gens = sorted(set(gens))
        self.m = gens[0]
        m = self.m
        S = reach(gens, c + m + 1)
        assert c in S and (c - 1) not in S, (gens, c)
        self.Sbelow = S
        Sset = set(S)
        P = []
        for s in S:
            if s == 0:
                continue
            if s >= c + m:
                break
            dec = False
            for a in S:
                if a == 0:
                    continue
                if a >= s:
                    break
                if (s - a) in Sset and (s - a) > 0:
                    dec = True
                    break
            if not dec:
                P.append(s)
        self.P = P
        self.e = len(P)
        self.q = -(-c // m)
        self.rho = self.q * m - c
        self.X = apery(P, m)
        self.L = [s for s in S if s < c]
        self.absL = len(self.L)
        self.A = [p for p in P if p < c]
        self.n = len(self.A)
        self.alpha = [0] * (self.q + 1)
        self.p = [0] * (self.q + 1)
        Pset = set(P)
        for x in self.X:
            j = self.level(x)
            if 0 <= j <= self.q - 1:
                self.alpha[j] += 1
            elif j == self.q and x not in Pset:
                self.alpha[self.q] += 1
        for p in self.A:
            self.p[self.level(p)] += 1
        self.pq = sum(1 for x in self.P if self.level(x) == self.q)
        Iq = list(range(self.q * m - self.rho, (self.q + 1) * m - self.rho))
        Spos = set(s for s in S if s > 0)
        Dq = 0
        for t in Iq:
            found = False
            for a in sorted(Spos):
                if a > t:
                    break
                if (t - a) in Spos:
                    found = True
                    break
            if found:
                Dq += 1
        self.dq = Dq
        self.W0 = self.n * self.absL - self.q * self.dq + self.rho
        self.W = self.e * self.absL - c
        self.Phi = self.n ** 2 - comb(self.n + self.q - 2, self.q - 1)
        self.slack = self.W0 - self.Phi
        self.Lp = sum((j - 1) * self.p[j] for j in range(1, self.q))
        self.Delta = self.W0 - self.Phi - self.rho + self.n * self.Lp
        B = [a for a in self.A if a != m]
        self.beta = {}
        levels = {}
        for x in self.X:
            levels.setdefault(self.level(x), []).append(x)
        target = []
        for j in range(2, self.q):
            for x in levels.get(j, []):
                target.append((j, x))
        for x in levels.get(self.q, []):
            if x not in Pset:
                target.append((self.q, x))
        for (j, x) in target:
            r = self._min_summands(x, B)
            if r is not None:
                self.beta[(j, r)] = self.beta.get((j, r), 0) + 1
        self.T = {}
        for (j, r), v in self.beta.items():
            self.T[r] = self.T.get(r, 0) + v
        self.Dtot = sum(v for r, v in self.T.items() if r >= 2)

    def _min_summands(self, x, B):
        if x in B:
            return 1
        cur = set(B)
        for r in range(2, self.q + 1):
            nxt = set()
            for s in cur:
                for b in B:
                    nxt.add(s + b)
            if x in nxt:
                return r
            cur = nxt
            if not cur:
                return None
        return None

    def level(self, x):
        # x in I_j = [jm - rho, (j+1)m - rho)  <=> j = floor((x+rho)/m)
        return (x + self.rho) // self.m

    def profile(self):
        return tuple(self.p[1:self.q])

    def h(self, r, w):
        """h_r^{(w)} = sum_{j=r}^{min(q, r+w-1)} beta_{j,r}"""
        return sum(v for (j, rr), v in self.beta.items() if rr == r and r <= j <= min(self.q, r + w - 1))

    def check_identities(self):
        out = {}
        out['alpha_sum_eq_dq'] = (sum(self.alpha), self.dq)
        out['absL_formula'] = (self.absL, sum((self.q - i) * self.alpha[i] for i in range(self.q)))
        out['n_eq_p_sum'] = (self.n, sum(self.p[1:self.q]))
        out['alpha1_eq_p1m1'] = (self.alpha[1], self.p[1] - 1)
        # Delta from definition: Delta = (q-1)n(n-1) + sum_{r>=2} sum_i (n(q-i)-q) beta_{i,r} - Phi_q(n)
        n, q = self.n, self.q
        tot = (q - 1) * n * (n - 1)
        for (i, r), v in self.beta.items():
            if r >= 2:
                tot += (n * (q - i) - q) * v
        out['Delta_def_vs_formula'] = (tot - self.Phi, self.Delta)
        # also W0 formula from alpha
        out['W0_from_alpha'] = (q * (n - 1) + sum((n * (q - i) - q) * self.alpha[i] for i in range(1, q)) - q * self.alpha[q], self.W0 - self.rho)
        out['W0_decomp'] = (self.Phi + self.Delta + self.rho - n * self.Lp, self.W0)
        return out
