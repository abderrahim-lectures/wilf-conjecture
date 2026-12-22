#!/usr/bin/env python3
"""Self-contained exact integer library for deficit partition layers.
All arithmetic Python ints.  No floats."""
from collections import Counter, deque

def partitions(n, mx=None):
    if n == 0:
        yield ()
        return
    if mx is None or mx > n:
        mx = n
    for x in range(mx, 0, -1):
        for rest in partitions(n - x, min(x, n - x)):
            yield (x,) + rest

def adm(a, b, c, q):
    """Simplified necessary admissibility (0.3): if w_i+w_j=w_t with
    deficits a,b,c then adm(a,b,c,q) holds.  c=0 denotes a zero-deficit
    target residue."""
    s0 = a + b - q
    if c == 0:
        if s0 not in (-1, 0, 1):
            return False
        return not (s0 == -1 and (a > q - 2 or b > q - 2))
    if c < 0 or c > q - 1:
        return False
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a > q - 2 or b > q - 2):
        return False
    return True

class Dinic:
    __slots__ = ('n','g')
    def __init__(self, n):
        self.n = n
        self.g = [[] for _ in range(n)]
    def add(self, u, v, c):
        self.g[u].append([v, c, len(self.g[v])])
        self.g[v].append([u, 0, len(self.g[u]) - 1])
    def flow(self, s, t):
        ans = 0
        g = self.g; n = self.n
        while True:
            lv = [-1] * n
            lv[s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for v, c, r in g[u]:
                    if c > 0 and lv[v] < 0:
                        lv[v] = lv[u] + 1
                        dq.append(v)
            if lv[t] < 0:
                return ans
            it = [0] * n
            def dfs(u, f):
                if u == t:
                    return f
                while it[u] < len(g[u]):
                    e = g[u][it[u]]
                    v, c, r = e
                    if c > 0 and lv[v] == lv[u] + 1:
                        d = dfs(v, min(f, c))
                        if d:
                            e[1] -= d
                            g[v][r][1] += d
                            return d
                    it[u] += 1
                return 0
            while True:
                f = dfs(s, 10**9)
                if not f:
                    break
                ans += f

def pair_data(lam, q):
    """Exact (h, Ppos, Pany, pairs) for partition lam at depth q."""
    mult = Counter(lam)
    vals = sorted(mult)
    h = len(lam)
    pairs = []
    for i, a in enumerate(vals):
        na = mult[a]
        pairs.append((a, a, na))                      # i=i doublings
        if na >= 2:
            pairs.append((a, a, na * (na - 1) // 2))  # i<j same deficit
        for b in vals[i + 1:]:
            pairs.append((a, b, na * mult[b]))
    Ppos = Pany = 0
    for a, b, mlt in pairs:
        pos = any(adm(a, b, c, q) for c in vals)
        zer = adm(a, b, 0, q)
        if pos:
            Ppos += mlt
        if pos or zer:
            Pany += mlt
    return h, Ppos, Pany, pairs

def b_match(lam, q, m):
    """Exact bipartite matching upper bound B_match <= B3 <= Pany.
    Source nodes = pair occurrences; targets = residue deficit values
    with capacities mult[c] (c>0) and z=m-1-h (c=0)."""
    h, Ppos, Pany, pairs = pair_data(lam, q)
    mult = Counter(lam)
    targets = sorted(mult) + [0]
    z = m - 1 - h
    if z < 0:
        return None, h, Ppos, Pany
    nn = 1 + len(pairs) + len(targets) + 1
    S = 0; T = nn - 1
    din = Dinic(nn)
    for i, (a, b, mlt) in enumerate(pairs):
        node = 1 + i
        din.add(S, node, mlt)
        for j, c in enumerate(targets):
            if adm(a, b, c, q):
                din.add(node, 1 + len(pairs) + j, mlt)
    for j, c in enumerate(targets):
        cap = z if c == 0 else mult[c]
        din.add(1 + len(pairs) + j, T, cap)
    return din.flow(S, T), h, Ppos, Pany

def layer_stats(q, L, verbose=False):
    Delta = L - q
    rows = []
    n_parts = 0
    n_negpairs = 0
    n_matched = 0
    n_tasks = 0
    pairs_neg = []
    for lam in partitions(Delta, q - 1):
        n_parts += 1
        h, Ppos, Pany, pairs = pair_data(lam, q)
        m0 = max(20, h + 2)
        if Pany == 0:
            continue
        mmax = (Pany * L - 1) // Delta
        for m in range(m0, mmax + 1):
            B = min(Pany, Ppos + m - 1 - h)
            if m * Delta >= B * L:
                continue
            n_negpairs += 1
            T = (m * Delta) // L + 1
            Bm, _, _, _ = b_match(lam, q, m)
            if Bm < T:
                n_matched += 1
                continue
            n_tasks += (m - 1)  # rho=0..m-2
            pairs_neg.append((lam, m, T, B, Bm))
    if verbose:
        print(f"q={q} L={L} Delta={Delta} partitions={n_parts} negpairs={n_negpairs} matched={n_matched} tasks={n_tasks}")
    return dict(q=q, L=L, Delta=Delta, n_parts=n_parts, n_negpairs=n_negpairs,
                n_matched=n_matched, n_tasks=n_tasks, pairs_neg=pairs_neg)

if __name__ == '__main__':
    import sys, time
    for arg in sys.argv[1:]:
        q, L = map(int, arg.split(','))
        t0 = time.time()
        st = layer_stats(q, L, verbose=True)
        print("  elapsed %.2fs, first residual pairs:" % (time.time()-t0))
        for row in st['pairs_neg'][:10]:
            print("   ", row)
        print("  total residual (lam,m):", len(st['pairs_neg']))
