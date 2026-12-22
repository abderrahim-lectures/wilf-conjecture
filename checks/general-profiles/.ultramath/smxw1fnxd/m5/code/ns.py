from math import comb

def enumerate_kunz(m, max_sum=None):
    """Enumerate Kunz vectors (x_1..x_{m-1}) for numerical semigroups of multiplicity m.
    x_i=(w_i-i)/m, conditions:
      x_i>=1; x_i+x_j>=x_{i+j} (i+j<m); x_i+x_j+1>=x_{i+j-m} (i+j>=m)."""
    if m == 1:
        yield ()
        return
    if max_sum is None:
        max_sum = m*(m-1)//2
    x = [0]*m
    def rec(i, currsum):
        if i == m:
            yield tuple(x[1:])
            return
        ub = max_sum - currsum
        # RHS index i: pairs a+b=i
        for a in range(1, (i//2)+1):
            b = i - a
            if b < i:
                ub = min(ub, x[a] + x[b])
        # pairs (a,i) with a+i>=m: x_a+x_i+1>=x_{a+i-m}; gives lower bounds not upper
        # but if a<i and a+i>=m, RHS index a+i-m < i: constraint on v lower
        lb = 1
        for a in range(1, i+1):
            s = a + i
            if s >= m:
                xa = x[a] if a < i else v_placeholder if False else 0
                # for a==i: 2v+1>=x[s-m] -> v >= ceil((x[s-m]-1)/2)
                if a == i:
                    lb = max(lb, (x[s-m]-1 + 1)//2 if x[s-m]-1>0 else 1)
                else:
                    lb = max(lb, x[s-m] - x[a] - 1)
        for v in range(lb, ub+1):
            ok = True
            for a in range(1, i+1):
                s = a + i
                if s >= m:
                    xa = x[a] if a < i else v
                    if xa + v + 1 < x[s-m]:
                        ok = False; break
            if not ok:
                continue
            x[i] = v
            yield from rec(i+1, currsum+v)
        x[i] = 0
    yield from rec(1, 0)

class Semigroup:
    def __init__(self, m, x, compute_beta=False):
        self.m = m
        self.x = (0,) + tuple(x)
        self.w = [i + m*self.x[i] for i in range(m)]
        self.c = max(self.w) - m + 1
        self.q = (self.c + m - 1)//m
        self.rho = self.q*m - self.c
        self.g = sum(self.x)
        self.nL = self.c - self.g
        self.inS = lambda s: s >= self.w[s % m]
        Pset = set(self.w)
        Xp = [w for w in self.w if w != 0]
        sums = set()
        for a in Xp:
            for b in Xp:
                sums.add(a+b)
        self.P = sorted([m] + [w for w in Xp if w not in sums])
        self.Pset = set(self.P)
        self.e = len(self.P)
        self.n = sum(1 for p in self.P if p < self.c)
        self.pq = sum(1 for p in self.P if p >= self.c)
        q = self.q
        def lev(s): return (s + self.rho)//m
        alpha = [0]*(q+1)
        alpha[0] = 1
        for i, w in enumerate(self.w):
            if i == 0: continue
            j = lev(w)
            if j <= q-1:
                alpha[j] += 1
            else:
                if w not in self.Pset:
                    alpha[q] += 1
        self.alpha = alpha
        self.dq = sum(alpha)
        self.W0 = self.n*self.nL - q*self.dq + self.rho
        p = [0]*(q+1)
        for g in self.P:
            if g < self.c:
                j = lev(g)
                p[j] += 1
        self.p = p  # indices 0..q
        self.Lp = sum((j-1)*p[j] for j in range(1,q))
        self.beta = None
        self.T = None
        if compute_beta:
            self.compute_beta()

    def compute_beta(self):
        m, q, rho = self.m, self.q, self.rho
        def lev(s): return (s + self.rho)//m
        B = [g for g in self.P if g < self.c and g != m]
        Xset = set(self.w)
        Pset = self.Pset
        minr = {}
        current = {0}
        for r in range(1, q+1):
            nxt = set()
            for a in current:
                for b in B:
                    nxt.add(a+b)
            current = nxt
            for v in current:
                if v in Xset and v not in minr:
                    minr[v] = r
        beta = [[0]*(q+1) for _ in range(q+1)]
        for v,r in minr.items():
            if r < 2: continue
            j = lev(v)
            if j <= q-1:
                beta[j][r] += 1
            elif j == q and v not in Pset:
                beta[q][r] += 1
        self.beta = beta
        self.T = [sum(beta[j][r] for j in range(r, q+1)) for r in range(q+1)]

def Phi(q, n):
    if n < 0: return 0
    val = -comb(n,3)
    for r in range(4, q):
        val -= comb(n+r-2, r)
    return val

def Bfun(n, r):
    return comb(n+r-2, r)

def h_band(beta, q, r, w):
    return sum(beta[j][r] for j in range(r, min(q, r+w-1)+1))

def delta_of(sg):
    q, n = sg.q, sg.n
    beta, T = sg.beta, sg.T
    return n*(n-1)*(q-1) + sum(-q*T[r] + n*sum(h_band(beta,q,r,w) for w in range(1,q-r+1)) for r in range(2,q+1)) - Phi(q,n)
