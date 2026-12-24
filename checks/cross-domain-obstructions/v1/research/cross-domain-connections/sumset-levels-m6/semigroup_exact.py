#!/usr/bin/env python3
"""Exact numerical-semigroup / Apry level-set toolkit (Python ints only).

Conventions (project record):
  m, c, q=ceil(c/m), rho=q*m-c, X=Ap(S,m), levels ell_i=floor((w_i+rho)/m),
  X_j = X cap I_j, I_j=[j*m-rho,(j+1)*m-rho), alpha_j=|X_j| (j<=q-1),
  alpha_q=|X_q \\ P|, d_q=sum_{i=0}^q alpha_i=m-p_q,
  A_j = {w_i - j*m : level(w_i)=j} (shifted exact level set),
  L_r = {i in Z/mZ : ell_i <= r} (cumulative level set), |L_r|=1+sum_{j<=r} alpha_j,
  L = S cap [0,c), |L| = sum_{r=0}^{q-1}|L_r|,
  D = (L+L) cap [c,c+m) = (S*+S*) cap [c,c+m), d_q=|D|, p_q=m-d_q,
  W0 = n*|L| - q*d_q + rho, W = W0 + p_q*(|L|-q) = e*|L|-c.
No floating point anywhere.
"""
from math import comb, gcd

def kunz_valid(k):
    m = len(k)
    if k[0] != 0: return False
    for a in range(1, m):
        ka = k[a]
        if ka < 1: return False
        for b in range(a, m):
            s = a + b
            if s >= m:
                r = s - m; extra = 1
            else:
                r = s; extra = 0
            if r == 0: continue
            if k[r] > ka + k[b] + extra:
                return False
    return True

class Semigroup:
    def __init__(self, m, k):
        assert len(k) == m and k[0] == 0
        assert kunz_valid(k), "invalid Kunz vector"
        self.m = m
        self.k = tuple(k)
        self.w = tuple(k[i]*m + i for i in range(m))
        self.maxw = max(self.w)
        assert self.maxw == max(i + k[i]*m for i in range(m))
        # r* = residue of max Apry element
        self.rstar = self.w.index(self.maxw)
        self.rho = (m - 1 - self.rstar) % m
        # q = (maxw + rho)//m
        self.q = (self.maxw + self.rho)//m
        self.c = self.q*m - self.rho
        assert self.maxw == self.c + m - 1
        self.ell = tuple((self.w[i] + self.rho)//m for i in range(m))
        self.eps = tuple(1 if i + self.rho >= m else 0 for i in range(m))
        assert self.ell[0] == 0 and self.ell[self.rstar] == self.q
        # levels and shifted exact level sets A_j = {w_i - jm : ell_i = j}
        self.level_res = [tuple(i for i in range(m) if self.ell[i] == j) for j in range(self.q+1)]
        self.A = [tuple(self.w[i] - j*m for i in range(m) if self.ell[i] == j) for j in range(self.q+1)]
        # alpha_j for j<=q-1, alpha_q = # decomposable level-q
        # determine decomposable Apry elements: w_i = w_a + w_b with a,b nonzero residues
        w = self.w
        nonzero = [w[i] for i in range(1, m)]
        nzset = set(nonzero)
        prim = [False]*m
        prim[0] = False
        self.decomp = [False]*m
        for i in range(1, m):
            wi = w[i]
            found = False
            for a in range(1, m):
                wa = w[a]
                if wa >= wi: continue
                if (wi - wa) in nzset:
                    found = True; break
            self.decomp[i] = found
            prim[i] = not found
        # m itself is primitive (residue 0 is special: w_0=0, m not in Ap)
        self.prim_res = [i for i in range(1, m) if prim[i]]
        self.p = [0]*(self.q+1)  # p_j for 1..q-1 ; top p_q computed below
        for i in self.prim_res:
            lev = self.ell[i]
            if lev <= self.q-1:
                self.p[lev] += 1
        # p_1 includes m
        if self.q >= 1:
            self.p[1] += 1
        self.n = sum(self.p[1:self.q])  # primitives in L
        self.alpha = [0]*(self.q+1)
        self.alpha[0] = 1
        for j in range(1, self.q):
            self.alpha[j] = len(self.level_res[j])
        # top level: alpha_q = number of decomposable Apry elements at level q
        self.alpha[self.q] = sum(1 for i in self.level_res[self.q] if self.decomp[i])
        # D = (L+L) cap [c,c+m)
        inS = lambda x: x >= w[x % m]
        self.L = tuple(x for x in range(self.c) if inS(x))
        self.Lset = frozenset(self.L)
        self.D = tuple(s for s in range(self.c, self.c + self.m)
                       if inS(s) and any(inS(a) and inS(s-a) for a in range(1, s)))
        self.Dset = frozenset(self.D)
        self.dq = len(self.D)
        self.pq = self.m - self.dq
        # check identities
        if self.q >= 2:
            assert self.dq == sum(self.alpha), (self.dq, self.alpha, self.q, self.k)
        else:
            assert self.dq == 0 and self.alpha == [1, 0], (self.dq, self.alpha)
        if self.q >= 2:
            assert self.pq == len(self.level_res[self.q]) - self.alpha[self.q], (self.pq, self.level_res[self.q], self.alpha)
        # top primitives p_q:
        self.p[self.q] = self.pq
        # |L| identity
        if self.q >= 2:
            assert len(self.L) == sum((self.q - j)*self.alpha[j] for j in range(self.q)), \
                (len(self.L), self.alpha, self.q)
        self.absL = len(self.L)
        self.W0 = self.n*self.absL - self.q*self.dq + self.rho
        self.e = self.n + self.pq
        self.W = self.e*self.absL - self.c
        assert self.W == self.W0 + self.pq*(self.absL - self.q) or self.q == 1
        # cumulative level sets in Z/mZ
        self.Lcum = [frozenset(i for i in range(m) if self.ell[i] <= r) for r in range(self.q+1)]
        if self.q >= 2:
            for r in range(self.q+1):
                assert len(self.Lcum[r]) == (1 + sum(self.alpha[1:r+1])) if r <= self.q-1 else self.m

    def Ares(self, j):
        """Residues of exact level j."""
        return frozenset(self.level_res[j])

    def carry(self, i, j):
        """kappa(i,j) for residues i,j (no mod reduction of i+j)."""
        m, rho = self.m, self.rho
        c0 = (i + j) % m
        delta = 1 if i + j >= m else 0
        return self.eps[c0] + delta - self.eps[i] - self.eps[j]

    def profile(self):
        return tuple(self.p[1:self.q])

def Bfun(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def Phifun(q, n):
    return n*n - comb(n+q-2, q-1) if q >= 2 else 0

def mu_extremal(m, a, b):
    """min |A+B| over subsets of Z/mZ of sizes a,b (Kneser extremal formula)."""
    if a == 0 or b == 0: return 0
    best = m
    # divisors h of m
    for h in range(1, m+1):
        if m % h == 0:
            val = h*((a + h - 1)//h + (b + h - 1)//h - 1)
            if val < best: best = val
    return min(best, m)

def sumset_size(m, A, B):
    return len({(a+b) % m for a in A for b in B})

def apery_from_gens(gens):
    import heapq
    m = min(gens)
    dist = [None]*m; dist[0] = 0
    h = [(0,0)]
    while h:
        d,r = heapq.heappop(h)
        if dist[r] != d: continue
        for g in gens:
            nr = (r+g) % m; nd = d+g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd; heapq.heappush(h,(nd,nr))
    return m, tuple(dist)

def semigroup_from_gens(gens):
    m, dist = apery_from_gens(gens)
    k = [0]*m
    for i in range(1,m):
        assert (dist[i]-i) % m == 0
        k[i] = (dist[i]-i)//m
    return Semigroup(m, k)

def semigroup_from_truncated_gens(gens, c):
    """S = (<gens> cap [0,c)) union [c,inf); requires c = q*m - rho and c-1 notin <gens> and closure."""
    m, dist = apery_from_gens(gens)
    # compute Apry of S directly: for each residue, smallest element >= dist[r] (same) if <c+m and such that...
    # S membership: x in S iff x<c and x in <gens>, or x>=c. Apry w_r = min{x>=dist[r] : x in S} where for x>=c all in S, so w_r = min(dist[r] if dist[r]<c else dist[r], ...)
    # Actually smallest element of S in residue r = dist[r] if dist[r]<c else the smallest >=c in residue r.
    w=[]
    for r in range(m):
        if dist[r] < c:
            w.append(dist[r])
        else:
            # smallest x >= c with x % m == r
            x = c + ((r - c) % m)
            w.append(x)
    assert max(w) == c + m - 1, (max(w), c+m-1, m, c, [ (r,dist[r],w[r]) for r in range(m)][:10])
    k = [ (w[i]-i)//m for i in range(m) ]
    return Semigroup(m, k)

if __name__ == '__main__':
    S = semigroup_from_truncated_gens([61,86,87], 549)
    print('q',S.q,'rho',S.rho,'|L|',S.absL,'n',S.n,'p',S.p,'alpha',S.alpha,'W0',S.W0,'W',S.W)
    print('levels',S.ell)
    print('A sets',S.A)
