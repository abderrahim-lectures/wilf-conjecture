#!/usr/bin/env python3
"""Exact integer utilities for e=4 numerical semigroups, Apéry graphs and divsets."""
import itertools
from functools import lru_cache

def kunz_valid(k, m):
    # k list indexed 0..m-1, k[0]=0 unused; k[1..m-1]>=1
    # w_i = i + m*k[i]; condition w_i+w_j >= w_{(i+j)%m}
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            ki = k[i]; kj = k[j]
            if r == 0:
                continue
            kr = k[r]
            # i + j + m(ki+kj) >= r + m*kr
            # i+j-r = 0 or m
            eps = 1 if (i + j) >= m else 0
            if ki + kj + eps < kr:
                return False
    return True

def enumerate_kunz(m, q, special=False):
    """All Kunz vectors k[1..m-1] in [1,q] with max exactly? Enumerate all in [1,q].
    If special, require k[m-1]==q and max=q (automatically).
    """
    k = [0]*m
    if special:
        k[m-1] = q
        rng_pos = range(1, m-1)
    else:
        rng_pos = range(1, m)
    def rec(pos):
        if pos == m:
            if kunz_valid(k, m):
                yield tuple(k)
            return
        if pos in (0,):
            yield from rec(pos+1); return
        for val in range(1, q+1):
            k[pos] = val
            yield from rec(pos+1)
        k[pos] = 0
    if special:
        if m == 1:
            yield (0,)
            return
        if m == 2:
            if kunz_valid(k,2): yield tuple(k)
            return
        yield from rec(1)
    else:
        if m == 1:
            yield (0,); return
        yield from rec(1)

def apery_from_kunz(k, m):
    return [i + m*k[i] for i in range(m)]

def apery_from_gens(gens):
    import heapq
    m = min(gens)
    INF = 10**30
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r+g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq,(nd,nr))
    assert all(x < INF for x in dist)
    return dist

def graph_data_from_apery(w):
    """w[0..m-1] Apéry values. X = {w[1..m-1]}. Returns dict with dec set (indices r such that w_r is sum of two nonzero Apéry),
    vertices set of indices, loops set of indices, edges set pairs (i,j) with i<=j, representation pairs."""
    m = len(w)
    val_to_idx = {w[i]: i for i in range(m)}
    dec = set()
    active = set()
    loops = set()
    edges = set()
    reprs = {}  # r -> list (i,j) nonzero, w_i+w_j=w_r
    for i in range(1,m):
        for j in range(i,m):
            s = w[i]+w[j]
            r = val_to_idx.get(s)
            if r is not None:
                if r==0: continue # cannot, sum positive not 0
                dec.add(r)
                active.add(i); active.add(j)
                edges.add((i,j))
                if i==j: loops.add(i)
                reprs.setdefault(r, []).append((i,j))
    return dict(dec=dec, V=active, L=loops, E=edges, reprs=reprs, val_to_idx=val_to_idx)

def vm_exact(V, edges, loops, method='auto'):
    """Exact vertex-maximal matching number via loops baseline + max-weight matching."""
    import networkx as nx
    V = sorted(V)
    vid = {v:i for i,v in enumerate(V)}
    n = len(V)
    loops = set(loops)
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for (u,v) in edges:
        if u==v: continue
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            a,b = vid[u], vid[v]
            if G.has_edge(a,b):
                if wt > G[a][b]['weight']:
                    G[a][b]['weight'] = wt
            else:
                G.add_edge(a,b, weight=wt)
    def dp_solve():
        adj = [[] for _ in range(n)]
        for a,b in G.edges():
            wt = G[a][b]['weight']
            adj[a].append((b,wt)); adj[b].append((a,wt))
        memo = {0:0}
        def dp(mask):
            if mask in memo: return memo[mask]
            low = mask & -mask
            i = low.bit_length()-1
            best = dp(mask ^ low)
            for j,wt in adj[i]:
                if (mask>>j)&1:
                    val = wt + dp(mask ^ low ^ (1<<j))
                    if val > best: best = val
            memo[mask]=best
            return best
        return dp((1<<n)-1)
    if method == 'dp' or (method=='auto' and n <= 16):
        val = dp_solve()
    else:
        M = nx.max_weight_matching(G, maxcardinality=False, weight='weight')
        val = sum(G[a][b]['weight'] for a,b in M)
    return len(loops) + val

def invariants_from_apery(w):
    m = len(w)
    gd = graph_data_from_apery(w)
    d = len(gd['dec'])
    e = m - d
    vm = vm_exact(gd['V'], gd['E'], gd['L'])
    return dict(m=m, w=w, e=e, d=d, vm=vm, margin=e*vm-2*d, **gd)

def invariants_from_kunz(k,m):
    return invariants_from_apery(apery_from_kunz(k,m))

def invariants_from_gens(gens):
    w = apery_from_gens(gens)
    out = invariants_from_apery(w)
    out['gens'] = tuple(gens)
    return out

# ---------------- full divset model construction ----------------
def canonical_full_model_from_apery(w, tie='lex'):
    """Construct Eliahou Prop 2.14 canonical full divset model for Apéry list w.
    Returns dict X, Pstar (values), prim_idx, f map, reduced X (without filling unused units)."""
    m = len(w)
    inv = invariants_from_apery(w)
    dec = sorted(inv['dec'])
    Pidx = [i for i in range(1,m) if i not in inv['dec']]
    Pvals = [w[i] for i in Pidx]
    assert len(Pvals)==inv['e']-1
    maxA = max(w)
    # dp shortest factorization by primitive values: best[v] = tuple of primitive positions (ascending) or None
    best = [None]*(maxA+1)
    best[0] = ()
    for v in range(1, maxA+1):
        cand = None
        for k,pv in enumerate(Pvals):
            if pv > v: continue
            if best[v-pv] is None: continue
            t = tuple(sorted(best[v-pv] + (k,)))
            key = (len(t), t)
            if cand is None or key < (len(cand), cand):
                cand = t
        best[v] = cand
    def vec(t):
        v = [0]*len(Pvals)
        for k in t: v[k]+=1
        return tuple(v)
    Xred = {tuple([0]*len(Pvals))}
    imgs = {tuple([0]*len(Pvals)): 0}
    for r in dec:
        a = w[r]
        t = best[a]
        assert t is not None and len(t)>=2, (w, a, t)
        u = vec(t)
        assert sum(Pvals[k] for k in t)==a
        assert u not in Xred, ('duplicate monomial', w, a, u, imgs.get(u))
        Xred.add(u); imgs[u] = a
        for k in t:
            e = [0]*len(Pvals); e[k]=1; e=tuple(e)
            if e not in Xred:
                Xred.add(e); imgs[e]=Pvals[k]
    # add all unit vectors to get full model
    X = set(Xred)
    for k,pv in enumerate(Pvals):
        e = [0]*len(Pvals); e[k]=1; e=tuple(e)
        if e not in X:
            X.add(e); imgs[e]=pv
    # checks
    for u in X:
        for i in range(len(u)):
            if u[i]>0:
                v=list(u); v[i]-=1; v=tuple(v)
                assert v in X, ('not downset', w, u, i)
    f = {}
    for u in X:
        val = sum(Pvals[k]*u[k] for k in range(len(u)))
        f[u]=val
    assert len(set(f.values()))==len(X)==m, (w, len(X), m, sorted(X))
    assert set(f.values())==set(w), (w, set(f.values())^set(w))
    assert all(val in w for val in f.values())
    return dict(X=X, Xred=Xred, Pvals=Pvals, Pidx=Pidx, f=f, inv=inv)

def graph_from_divset(X):
    """Loopy graph G(X) on arbitrary-variable monomial tuples in X."""
    Xset=set(X)
    Xstar=[u for u in Xset if any(u)]
    V=set(); E=set(); L=set()
    for idx,u in enumerate(Xstar):
        for v in Xstar[idx:]:
            s=tuple(u[k]+v[k] for k in range(len(u)))
            if s in Xset and any(s):
                E.add((u,v)); V.add(u); V.add(v)
                if u==v: L.add(u)
    return dict(V=V, E=E, L=L, D=sum(1 for u in Xset if sum(u)>=2),
                n1=sum(1 for u in Xset if sum(u)==1), Xstar=Xstar)

def divset_invariants(X):
    gd=graph_from_divset(X)
    vm=vm_exact(gd['V'], gd['E'], gd['L'])
    n1=gd['n1']; D=gd['D']
    out=dict(gd); out.update(m=len(X), vm=vm, margin=(n1+1)*vm-2*D)
    return out
