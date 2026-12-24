"""Exact utilities for direction d7 (factorization / Apéry structure).
All arithmetic is exact integer arithmetic. No floating point.
"""
from functools import lru_cache
import heapq

# ---------- numerical semigroup basics ----------
def apery_from_generators(gens):
    """Exact Apéry set Ap(S,m) via Dijkstra on Z/m with edge weights gens."""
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
            nd = d+g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq,(nd,nr))
    assert all(x < INF for x in dist)
    return dist

def apery_from_kunz(k):
    """k[0]=0, k[i]>=1: w_i = i + m*k[i]."""
    m = len(k)
    return [0] + [i + m*k[i] for i in range(1,m)]

def kunz_is_valid(k):
    m = len(k)
    if k[0] != 0: return False
    if any(k[i] < 1 for i in range(1,m)): return False
    for i in range(1,m):
        for j in range(i,m):
            t = i+j; r = t % m
            if r == 0: continue
            eps = 1 if t >= m else 0
            if k[r] > k[i]+k[j]+eps: return False
    return True

def invariants_from_apery(w):
    """Given Apéry list w of length m (w[0]=0, w[i]=i mod m, w[i]>=m for i>0),
    return exact dict of invariants of S (does NOT require checking Kunz validity)."""
    m = len(w)
    X = set(w[1:])
    assert len(X) == m-1 and 0 not in X
    idx = {x:r for r,x in enumerate(w)}
    D = set(); edges = set(); loops = set(); V = set()
    for i in range(1,m):
        for j in range(i,m):
            s = w[i] + w[j]
            if s in X:
                r = idx[s]
                assert w[r] == s and r != 0
                D.add(s)
                a,b = w[i],w[j]
                if a > b: a,b = b,a
                edges.add((a,b))
                V.add(w[i]); V.add(w[j])
                if i == j:
                    loops.add(w[i])
    d = len(D); e = m - d
    vm = vm_exact(V, edges, loops)
    c = max(w) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    tau = sum((c - x + m - 1)//m for x in X)  # exact delta(x)=ceil((c-x)/m), valid for all rho
    return dict(m=m, c=c, q=q, rho=rho, X=X, D=D, d=d, e=e, V=V,
                edges=edges, loops=loops, vm=vm, margin=e*vm-2*d, tau=tau)

def vm_exact(V, edges, loops):
    """Exact vertex-maximal matching number of a loopy graph (integers only).
    Uses vm = #loops + max weight matching on true edges, weight = #non-loopy endpoints."""
    V = sorted(V)
    n = len(V)
    if n == 0: return 0
    pos = {v:i for i,v in enumerate(V)}
    loopy = set(loops)
    adj = [[] for _ in range(n)]
    for a,b in edges:
        if a == b: continue
        wt = (0 if a in loopy else 1) + (0 if b in loopy else 1)
        if wt > 0:
            ia,ib = pos[a],pos[b]
            adj[ia].append((ib,wt)); adj[ib].append((ia,wt))
    full = (1<<n)-1
    memo = {}
    def dp(mask):
        if mask == 0: return 0
        if mask in memo: return memo[mask]
        i = (mask & -mask).bit_length()-1
        best = dp(mask & ~(1<<i))
        for j,wt in adj[i]:
            if (mask>>j) & 1:
                val = wt + dp(mask & ~(1<<i) & ~(1<<j))
                if val > best: best = val
        memo[mask] = best
        return best
    return len(loopy) + dp(full)

def vm_bruteforce(V, edges, loops):
    """Independent brute force over all matchings (for small graphs, control check)."""
    V = sorted(V); n = len(V)
    pos = {v:i for i,v in enumerate(V)}
    items = []  # (mask, weight) loops weight 1, true edges weight 2
    for v in loops:
        items.append((1<<pos[v], 1))
    for a,b in edges:
        if a != b:
            items.append(((1<<pos[a])|(1<<pos[b]), 2))
    best = 0
    def rec(k, used, val):
        nonlocal best
        if val > best: best = val
        if k == len(items): return
        rec(k+1, used, val)
        mask,w = items[k]
        if used & mask == 0:
            rec(k+1, used|mask, val+w)
    rec(0,0,0)
    return best

def generators_from_invariants(m, X, D):
    """P = {m} union (X \\ D)."""
    return sorted([m] + sorted(set(X) - set(D)))

def factorizations(z, gens):
    """All unordered factorizations of z over positive generators gens (sorted tuples)."""
    gens = sorted(gens)
    out = []
    def rec(rem, start, cur):
        if rem == 0:
            out.append(tuple(cur)); return
        for k in range(start, len(gens)):
            g = gens[k]
            if g > rem: break
            rec(rem-g, k, cur+[g])
    rec(z, 0, [])
    return out

def deg_map(V, edges, loops):
    """N_G(v) = {y in X : v+y in X}; here given edges already encode adjacency.
    deg(v) = number of neighbours including itself if loop."""
    nb = {v:set() for v in V}
    for a,b in edges:
        nb[a].add(b)
        if a != b:
            nb[b].add(a)
    return {v:len(nb[v]) for v in V}
