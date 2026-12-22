import heapq

def apery_from_generators(gens):
    """gens: iterable of positive integers whose gcd is 1; m = min(gens).
    Returns sorted Ap(S,m) (list of length m)."""
    gens = sorted(set(gens))
    m = gens[0]
    dist = {0: 0}
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist.get(r, 10**18):
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist.get(nr, 10**18):
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return [dist[r] for r in range(m)]

def semigroup_with_conductor(gens, c):
    gens = sorted(set(gens))
    m = gens[0]
    tail = list(range(c, c + m))
    return apery_from_generators(gens + tail)
