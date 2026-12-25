"""Exact special numerical-semigroup (Kunz vector) evaluator.

Kunz vector k[1..m-1] (list of length m, k[0] unused) represents the Apéry set
  w_i = i + m*k_i,  0 <= i <= m-1, w_0 = 0.
Kunz validity (numerical semigroup):
  k_r <= k_i + k_j + eps,  r=(i+j)%m != 0, eps=floor((i+j)/m).
Special (m | c) iff k_{m-1} >= k_i for all i (equivalently k_{m-1}=max).

Edges of Eliahou's loopy graph G(S) on residues i in 1..m-1:
  edge {i,j} (i<=j) iff r=(i+j)%m != 0 and k_r = k_i + k_j + floor((i+j)/m).
Targets are r for which some edge targets r.  D=|T|, e=m-D.
vm = maximum number of vertices covered by a matching (loops cover one).
All arithmetic exact integers.  Maximum-weight matching via networkx (exact int).
"""
import itertools
from functools import lru_cache


def kunz_valid(k, m):
    for i in range(1, m):
        ki = k[i]
        if ki < 1:
            return False
        for j in range(i, m):
            t = i + j
            r = t % m
            if r == 0:
                continue
            eps = 1 if t >= m else 0
            if k[r] > ki + k[j] + eps:
                return False
    return True


def special(k, m):
    km = k[m - 1]
    return all(k[i] <= km for i in range(1, m))


def graph_data(k, m):
    """Return dict with edges (i,j,i<=j), targets, D, e, loops, V."""
    edges = []
    targets = set()
    active = set()
    loops = set()
    for i in range(1, m):
        ki = k[i]
        for j in range(i, m):
            t = i + j
            r = t % m
            if r == 0:
                continue
            eps = 1 if t >= m else 0
            if k[r] == ki + k[j] + eps:
                edges.append((i, j, r))
                targets.add(r)
                active.add(i)
                active.add(j)
                if i == j:
                    loops.add(i)
    D = len(targets)
    e = m - D
    return dict(edges=edges, targets=targets, D=D, e=e, loops=loops,
                V=active)


def vm_exact(data):
    """Exact vm by max-weight matching (networkx) with integer weights.
    Loops baseline: cover every loopy vertex (weight 1), true edge {i,j}
    gain = (# nonloopy endpoints)."""
    import networkx as nx
    V = sorted(data['V'])
    loopy = data['loops']
    G = nx.Graph()
    G.add_nodes_from(V)
    for (i, j, r) in data['edges']:
        if i == j:
            continue
        wt = (0 if i in loopy else 1) + (0 if j in loopy else 1)
        if wt > 0:
            # no multi-edges in simple graph, keep max
            if G.has_edge(i, j):
                G[i][j]['weight'] = max(G[i][j]['weight'], wt)
            else:
                G.add_edge(i, j, weight=wt)
    mw = 0
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False, weight='weight')
        mw = sum(G[a][b]['weight'] for a, b in M)
    return len(loopy) + mw


def vm_dp(data):
    """Independent bitmask DP for small |V| (exact)."""
    V = sorted(data['V'])
    idx = {v: n for n, v in enumerate(V)}
    nV = len(V)
    if nV == 0:
        return 0
    adj = [[] for _ in range(nV)]
    loopy = data['loops']
    for (i, j, r) in data['edges']:
        if i == j:
            continue
        a, b = idx[i], idx[j]
        wt = (0 if i in loopy else 1) + (0 if j in loopy else 1)
        if wt > 0:
            adj[a].append((b, wt))
            adj[b].append((a, wt))
    full = (1 << nV) - 1
    memo = {}

    def go(mask):
        if mask == 0:
            return 0
        if mask in memo:
            return memo[mask]
        low = mask & -mask
        a = low.bit_length() - 1
        best = go(mask ^ low)
        for b, wt in adj[a]:
            if mask >> b & 1:
                val = wt + go(mask ^ low ^ (1 << b))
                if val > best:
                    best = val
        memo[mask] = best
        return best

    return len(loopy) + go(full)


def evaluate(k, m, use_dp=True):
    d = graph_data(k, m)
    d['vm'] = vm_dp(d) if (use_dp and len(d['V']) <= 18) else vm_exact(d)
    d['margin'] = d['e'] * d['vm'] - 2 * d['D']
    return d


def enumerate_special(m, q):
    """All valid special Kunz vectors with k_{m-1}=q (so max=q), 1<=k_i<=q."""
    out = []

    def rec(pos, k):
        if pos == m - 1:
            # validate full
            if kunz_valid(k, m):
                out.append(tuple(k))
            return
        for v in range(1, q + 1):
            k[pos] = v
            # incremental check against constraints whose max index <= pos
            ok = True
            for i in range(1, pos + 1):
                for j in range(i, pos + 1):
                    t = i + j
                    r = t % m
                    if r == 0 or r > pos:
                        continue
                    eps = 1 if t >= m else 0
                    if k[r] > k[i] + k[j] + eps:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                rec(pos + 1, k)
        k[pos] = 0

    k = [0] * m
    k[m - 1] = q
    rec(1, k)
    return out


def enumerate_general(m, q):
    """All valid Kunz vectors with coordinates in 1..q and max exactly q."""
    out = []

    def rec(pos, k):
        if pos == m:
            if max(k[1:]) == q and kunz_valid(k, m):
                out.append(tuple(k))
            return
        for v in range(1, q + 1):
            k[pos] = v
            ok = True
            for i in range(1, pos + 1):
                for j in range(i, pos + 1):
                    t = i + j
                    r = t % m
                    if r == 0 or r > pos:
                        continue
                    eps = 1 if t >= m else 0
                    if k[r] > k[i] + k[j] + eps:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                rec(pos + 1, k)
        k[pos] = 0

    k = [0] * m
    rec(1, k)
    return out
