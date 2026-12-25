"""Analytic structured-families library for (star): e*vm(G(S)) >= 2|X cap D|.

All assertions use exact integers.  Kunz-vector conventions for SPECIAL
semigroups (rho = 0, c = q*m, k_{m-1} = q):
  w_i = i + k_i*m  (i=1..m-1), w_0 = 0,
  1 <= k_i <= q, k_{m-1} = q,
  Kunz: for 1<=i<=j<=m-1, r=(i+j)%m != 0:  k_r <= k_i+k_j+eps,
  eps = 1 if i+j>m else 0 (i+j=m gives r=0: no constraint).
  depth delta(w_i) = q - k_i.
  An edge {i,j} (i<=j) exists iff i+j != m and k_{r} = k_i+k_j+eps.
  D = set of weights r of edges; e = m - |D|.
  Star margin = e*vm - 2*|D|.
"""
from fractions import Fraction
import itertools

def valid_special_kunz(k, q):
    m = len(k)
    if m < 2: return False
    if k[0] != 0 or k[m-1] != q: return False
    for i in range(1, m):
        if not (1 <= k[i] <= q): return False
    for i in range(1, m):
        for j in range(i, m):
            t = i + j
            r = t % m
            if r == 0: continue
            eps = 1 if t >= m else 0
            if k[r] > k[i] + k[j] + eps:
                return False
    return True

def kunz_from_w(w):
    """Given a list w[0..m-1] of Apéry elements (w[0]=0, w_i% m == i), return (k,q,c,rho)."""
    m = len(w)
    assert w[0] == 0
    for i in range(1, m):
        assert w[i] % m == i
    k = [0]*m
    for i in range(1, m):
        k[i] = (w[i]-i)//m
    c = max(w) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    return k, q, c, rho

def apery_from_gens(gens):
    import heapq
    m = min(gens)
    dist = [None]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,r = heapq.heappop(pq)
        if d != dist[r]: continue
        for g in gens:
            nr = (r+g) % m
            nd = d+g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq,(nd,nr))
    return dist

def kunz_from_gens(gens):
    return kunz_from_w(apery_from_gens(gens))

def graph_from_kunz(k, q):
    """Return dict with edges, loops, V, D, e, depths, etc.  Indices 1..m-1."""
    m = len(k)
    edges = set(); loops = set(); V = set(); D = set()
    for i in range(1, m):
        for j in range(i, m):
            t = i+j
            if t == m: continue
            r = t % m
            eps = 1 if t > m else 0
            if t < m:
                if k[r] == k[i] + k[j]:
                    edges.add((i,j)); V.add(i); V.add(j); D.add(r)
                    if i==j: loops.add(i)
            else: # t > m
                if k[r] == k[i] + k[j] + 1:
                    edges.add((i,j)); V.add(i); V.add(j); D.add(r)
                    if i==j: loops.add(i)
    e = m - len(D)
    depths = {i: q-k[i] for i in range(1,m)}
    tau = sum(depths.values())
    return dict(m=m, q=q, e=e, D=D, Dsize=len(D), edges=edges, loops=loops,
                V=V, Vsize=len(V), depths=depths, tau=tau)

def vm_integral_dp(V, edges, loops, maxV=26):
    """Exact vertex-maximal matching via subset DP (V must be list of hashables,
    len(V) <= maxV).  Loops cover 1 vertex; true edges cover 2."""
    Vl = list(V)
    n = len(Vl)
    assert n <= maxV, n
    idx = {v:i for i,v in enumerate(Vl)}
    loopmask = 0
    for v in loops:
        loopmask |= 1 << idx[v]
    adj = [0]*n   # bitmask of true neighbors
    for u,v in edges:
        if u==v: continue
        a,b = idx[u], idx[v]
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    full = (1<<n)-1
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def dp(mask):
        if mask == 0: return 0
        # pick lowest vertex
        low = mask & -mask
        i = low.bit_length()-1
        rest = mask ^ low
        best = dp(rest)  # leave i unmatched
        if loopmask & low:
            v = 1 + dp(rest)
            if v > best: best = v
        m2 = adj[i] & rest
        while m2:
            b = m2 & -m2
            v = 2 + dp(rest ^ b)
            if v > best: best = v
            m2 ^= b
        return best
    return dp(full)

def vm_integral_nx(V, edges, loops):
    """Exact integer max-weight matching via networkx (weights 0/1), returns vm."""
    import networkx as nx
    Vl = list(V)
    loopy = set(loops)
    G = nx.Graph(); G.add_nodes_from(Vl)
    for u,v in edges:
        if u==v: continue
        wt = (0 if u in loopy else 1) + (0 if v in loopy else 1)
        if wt > 0:
            G.add_edge(u,v,weight=wt)
    mw = 0
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False)
        mw = sum(G[u][v]['weight'] for u,v in M)
    return len(loopy) + mw

def star_data_from_kunz(k, q, exact='dp'):
    g = graph_from_kunz(k,q)
    V = g['V']
    if exact=='dp' and g['Vsize'] <= 22:
        vm = vm_integral_dp(V, g['edges'], g['loops'])
    else:
        vm = vm_integral_nx(V, g['edges'], g['loops'])
    g['vm'] = vm
    g['margin'] = g['e']*vm - 2*g['Dsize']
    return g

def star_data_from_gens(gens, exact='auto'):
    w = apery_from_gens(gens)
    k,q,c,rho = kunz_from_w(w)
    assert rho == 0, (gens, rho)
    g = star_data_from_kunz(k,q,exact=exact)
    g['w'] = w; g['c'] = c; g['rho'] = rho; g['gens'] = list(gens)
    g['L'] = q + g['tau']
    g['W'] = g['e']*g['L'] - c
    return g

def star_data_from_w(w, exact='auto'):
    k,q,c,rho = kunz_from_w(w)
    assert rho == 0, rho
    g = star_data_from_kunz(k,q,exact=exact)
    g['w']=w; g['c']=c; g['rho']=rho
    g['L']=q+g['tau']; g['W']=g['e']*g['L']-c
    return g

def show(g):
    return dict(m=g['m'], q=g['q'], e=g['e'], D=g['Dsize'], V=g['Vsize'],
                vm=g['vm'], margin=g['margin'], tau=g['tau'],
                W=g.get('W'), loops=len(g['loops']), edges=len(g['edges']))
