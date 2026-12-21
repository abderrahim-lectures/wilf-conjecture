"""Fast exact invariants and beta numbers via bytearray bitsets + big-int bitset sumsets.
All arithmetic exact Python ints."""
import heapq
from collections import Counter
from array import array

def apery(gens, m):
    dist = [None]*m; dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,r = heapq.heappop(pq)
        if d != dist[r]: continue
        for a in gens:
            nr = (r+a) % m
            nd = d + a
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq,(nd,nr))
    return dist

def bitset_from_elems(elems, maxv):
    ba = bytearray(maxv//8 + 2)
    for x in elems:
        ba[x >> 3] |= 1 << (x & 7)
    return ba

def as_int(ba):
    return int.from_bytes(ba, 'little')

def bit_test(ba, x):
    return (ba[x >> 3] >> (x & 7)) & 1

def xorsum_bitsets(B, maxv, rmax):
    """Return list R where R[r] is bytearray bitset of r-fold sums (multiset, repetition allowed) up to maxv."""
    R = [None]*(rmax+1)
    cur = 1  # bit 0
    R[0] = bitset_from_elems([0], maxv)
    mask = (1 << (maxv+1)) - 1
    for r in range(1, rmax+1):
        nxt = 0
        for b in B:
            nxt |= cur << b
        nxt &= mask
        cur = nxt
        R[r] = bytearray(cur.to_bytes(maxv//8 + 2, 'little'))
    return R

def invariants_constructed(m, zs, q, rho):
    """S = <m, m+z_i> u [qm-rho, inf); z_i in (0, m-rho)."""
    c = q*m - rho
    gens = [m] + [m + z for z in zs]
    w = apery(gens, m)
    w = [min(w[r], c + ((r - c) % m)) for r in range(m)]
    maxX = max(w)
    assert maxX == c + m - 1
    Xpos = [x for x in w if x > 0]
    L = [x for x in Xpos if x < c]
    Xba = bitset_from_elems(Xpos, maxX + m)
    Xint = as_int(Xba)
    D = 0
    for a in L:
        D |= Xint << a
    mask = (1 << (maxX + 1)) - 1
    D &= mask
    Dba = bytearray(D.to_bytes(maxX//8 + 2, 'little'))
    P = [m] + [x for x in Xpos if not bit_test(Dba, x)]
    Pset = set(P)
    B = [x for x in P if x < c and x != m]
    n = sum(1 for x in P if x < c); e = len(P)
    # minimal length wrt B via r-fold sumsets
    R = xorsum_bitsets(B, maxX, q)
    beta = Counter(); alpha = Counter(); p = Counter()
    for x in Xpos:
        j = (x + rho)//m
        alpha[j] += 1
        if x not in Pset:
            r = None
            for t in range(2, q+1):
                if bit_test(R[t], x):
                    r = t; break
            assert r is not None, x
            beta[(j, r)] += 1
    for x in P:
        p[(x + rho)//m] += 1
    LS = sum((c - 1 - wi)//m + 1 for wi in w if wi < c)
    alpha_q = alpha.get(q,0) - p.get(q,0)
    dq = 1 + sum(alpha.get(j,0) for j in range(1,q)) + alpha_q
    assert dq == m - p.get(q,0), (dq, m, p.get(q,0))
    W = e*LS - c; W0 = n*LS - q*dq + rho
    assert W == W0 + p.get(q,0)*(LS - q)
    assert LS == sum((q-i)*a for i,a in enumerate([1]+[alpha.get(j,0) for j in range(1,q)]))
    return dict(m=m, c=c, q=q, rho=rho, P=tuple(P), B=tuple(B), n=n, e=e, LS=LS, dq=dq,
                W=W, W0=W0, p=tuple(p.get(j,0) for j in range(1,q+1)),
                alpha=tuple(alpha.get(j,0) for j in range(1,q+1)),
                beta=dict(beta), w=tuple(w), maxX=maxX)
