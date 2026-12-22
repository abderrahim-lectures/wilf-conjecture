"""Exact n=5 invariants: Apery set, canonical lex diagram, kappa, K, |L|.
All arithmetic uses Python integers only (no floats)."""
from itertools import combinations_with_replacement
import heapq

def apery_dist(m, small):
    """dist[r] = minimal element of H=<m, small> congruent to r mod m (Dijkstra)."""
    INF = None
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        for p in small:
            v = (u+p) % m
            nd = d+p
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq,(nd,v))
    return dist

def lexmin_vec(A, small):
    """Lexicographically smallest x in N^4 with sum x_i small[i] == A. (x_0 most significant)"""
    k = len(small)
    # can[i][t] = representable using small[i:]
    # simple recursion with memo on (i,t)
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def can(i, t):
        if t == 0: return True
        if i == k: return False
        p = small[i]
        for c in range(0, t//p + 1):
            if can(i+1, t - c*p):
                return True
        return False
    x = [0]*k
    t = A
    for i in range(k):
        p = small[i]
        for c in range(0, t//p + 1):
            if can(i+1, t - c*p):
                x[i] = c
                t -= c*p
                break
        else:
            raise ValueError("unreachable")
    assert t == 0
    return tuple(x)

def kappa(x, p, m):
    s = 0
    for xi, pi in zip(x, p):
        s += (xi*pi) % m
    return s // m

def diagram(m, small, M):
    """All canonical lex-min words x with w(x) <= M, w(x) in Ap(H,m)."""
    dist = apery_dist(m, small)
    words = []
    for r in range(m):
        A = dist[r]
        if A is None or A > M:
            continue
        x = lexmin_vec(A, small) if A > 0 else tuple([0]*len(small))
        words.append((x, A, kappa(x, small, m)))
    return words

def Phi(m, small, M):
    """Phi(M) = sum_{x in I_H, w(x)<=M} (floor((M-w(x))/m) - kappa(x))."""
    W = diagram(m, small, M)
    return sum((M - A)//m - k for (x,A,k) in W)

def invariants(m, small, c):
    M = c + m - 1
    W = diagram(m, small, M)
    K = sum(k for (x,A,k) in W)
    L = sum((M - A)//m for (x,A,k) in W)
    return dict(m=m, c=c, M=M, K=K, L=L, nwords=len(W))
