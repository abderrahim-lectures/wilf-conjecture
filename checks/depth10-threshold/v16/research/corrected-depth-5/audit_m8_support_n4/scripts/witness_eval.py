#!/usr/bin/env python3
"""From-definitions exact verification of a numerical semigroup
S = <m, gens> U [c, inf), c = q*m - rho, using exact integer Dijkstra
(Apery set) and an exact primitive decomposition check.

All arithmetic is Python int.  No floating point.
"""
import heapq

def eval_semigroup_gens(m, q, rho, gens, verbose=False):
    c = q * m - rho
    gens = sorted(set(gens))
    if any(g <= 0 or g >= c for g in gens):
        return None
    if any(g % m == 0 for g in gens):
        return None
    INF = 10**60
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    arcs = [(g % m, g) for g in gens]
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        for r, g in arcs:
            v = (u + r) % m
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    w = [0] * m
    for r in range(m):
        top = c + ((r - c) % m)
        w[r] = min(dist[r], top)
    # membership y in S iff y >= 0 and y >= w[y % m]
    def inS(y):
        return y >= w[y % m]
    # conductor exactly c: c-1 not in S
    if inS(c - 1):
        return None
    # exact primitive elements: m and primitive Apery elements.
    ap_elems = sorted(set(w[r] for r in range(m) if w[r] > 0))
    prims = [m]
    for x in ap_elems:
        if x == m:
            continue
        dec = False
        for p in prims:
            if p >= x:
                break
            if inS(x - p):
                dec = True
                break
        if not dec:
            prims.append(x)
    prims.sort()
    got_gens = sorted(x for x in prims if x < c and x != m)
    if got_gens != gens:
        if verbose:
            print('WARN gens mismatch', got_gens, gens)
        return None
    Pbelow = [x for x in prims if x < c]
    n = len(Pbelow)
    p_q = sum(1 for x in prims if c <= x < c + m)
    L = 0
    for r in range(m):
        lev = (w[r] + rho) // m
        if lev < q:
            L += q - lev
    d_q = m - p_q
    W0 = n * L - q * d_q + rho
    prof = [0] * (q + 1)
    for x in Pbelow:
        lev = (x + rho) // m
        if x == m:
            if lev != 1:
                return None
            prof[1] += 1
        elif 1 <= lev <= q - 1:
            prof[lev] += 1
        else:
            return None
    mu = None
    return dict(m=m, q=q, rho=rho, gens=gens, n=n, L=L, d_q=d_q, p_q=p_q,
                W0=W0, prof=prof, w=w, prims=prims, c=c)

def eta_from(r):
    m = r['m']; q = r['q']; c = r['c']; rho = r['rho']; w = r['w']
    # need minimal B-multiset size per residue: recompute using gens only
    # For verification of expansion identity we compute via Dijkstra over gens
    # tracking size; here we instead generate eta from Apéry levels and
    # primitivity: a residue class in Ap(S,m) \ P has minimal multiset size >=2.
    # Careful: eta counts residue classes whose minimal-level multiset has
    # size >=2 and level j.  The minimal-level multiset level is the Apéry
    # level; if the Apéry element is primitive, size 1; else size >=2.
    primset = set(r['prims'])
    eta = [0] * (q + 1)
    for rr in range(1, m):
        x = w[rr]
        if x < c and x not in primset:
            lev = (x + rho) // m
            if 2 <= lev <= q:
                eta[lev] += 1
    # level q contribution: decomposable residues with Ap element >= c
    for rr in range(1, m):
        x = w[rr]
        if x >= c and x not in primset:
            eta[q] += 1
    return eta

if __name__ == '__main__':
    # sanity checks against m2's q=7 witnesses
    checks = [
        (32, 7, 0, [50, 51], 3, [3,0,0,0,0,0], -3),
        (20, 7, 3, [26, 51], 3, [2,1,0,0,0,0], 5),
        (14, 7, 0, [36, 37], 3, [1,2,0,0,0,0], -1),
        (34, 8, 0, [60, 61], 3, [3,0,0,0,0,0,0], -6),
        (39, 8, 10, [66, 68], 3, [2,1,0,0,0,0,0], 1),
        (30, 8, 9, [51, 52], 3, [1,2,0,0,0,0,0], -3),
    ]
    for m, q, rho, gens, en, eprof, eW0 in checks:
        r = eval_semigroup_gens(m, q, rho, gens, verbose=True)
        assert r is not None, (m, q, rho, gens)
        assert r['n'] == en and r['prof'][1:q] == eprof and r['W0'] == eW0, r
        eta = eta_from(r)
        Lp = sum((j - 1) * eprof[j - 1] for j in range(1, q))
        chk = rho + en * (en - 1) * (q - 1) - en * Lp + sum((en * (q - j) - q) * eta[j] for j in range(2, q + 1))
        assert chk == r['W0'], (m, q, chk, r['W0'], eta)
        print(f'PASS m={m} q={q} rho={rho} gens={gens} n={r["n"]} prof={r["prof"][1:q]} W0={r["W0"]} eta={eta[2:]}')
