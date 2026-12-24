#!/usr/bin/env python3
"""Exact numerical-semigroup core used by verify_d1.py.

A semigroup S != N is represented by its gap set G as a frozenset of
positive integers (F = max(G)); N has G = frozenset().  All arithmetic is
exact Python integer arithmetic; no floating point occurs anywhere.
"""
from collections import deque

N_GAPS = frozenset()


def F_of(gaps):
    return max(gaps) if gaps else -1


def inS(gaps, x):
    if x < 0:
        return False
    if x == 0:
        return True
    F = F_of(gaps)
    if F < 0:
        return True
    return x > F or x not in gaps


def multiplicity(gaps):
    F = F_of(gaps)
    if F < 0:
        return 1
    x = 1
    while x in gaps:
        x += 1
    return x


def primitives(gaps):
    F = F_of(gaps)
    if F < 0:
        return [1]
    m = multiplicity(gaps)
    P = []
    for x in range(m, F + m + 1):
        if not inS(gaps, x):
            continue
        decomp = False
        for a in range(1, x // 2 + 1):
            if inS(gaps, a) and inS(gaps, x - a):
                decomp = True
                break
        if not decomp:
            P.append(x)
    return P


def minimal_system_via_msg_check(gaps):
    """Alternative computation of msg(S): x in S, x>0, not in (S\\{0})+(S\\{0}).
    Searches to F+m as proved in verify_d1.py (any x>F+m splits x=(x-m)+m)."""
    F = F_of(gaps)
    if F < 0:
        return [1]
    m = multiplicity(gaps)
    P = []
    for x in range(m, F + m + 1):
        if not inS(gaps, x):
            continue
        if not any(inS(gaps, a) and inS(gaps, x - a) for a in range(1, x)):
            P.append(x)
    return P


def apery_dijkstra(gaps, n):
    """Ap(S,n) as least elements of each residue class mod n (n in S\\{0})."""
    assert n > 0 and inS(gaps, n), (gaps, n)
    P = primitives(gaps)
    # Dijkstra over residues mod n
    INF = None
    dist = [INF] * n
    dist[0] = 0
    # n small; Bellman-Ford style relaxations bounded by n * max primitive
    changed = True
    while changed:
        changed = False
        for r in range(n):
            if dist[r] is None:
                continue
            dr = dist[r]
            for p in P:
                nr = (r + p) % n
                nd = dr + p
                if dist[nr] is None or nd < dist[nr]:
                    dist[nr] = nd
                    changed = True
    assert all(x is not None for x in dist)
    return sorted(dist)


def apery_direct(gaps, n):
    """Ap(S,n) = {s in S : s-n not in S}, computed directly."""
    assert n > 0 and inS(gaps, n)
    F = F_of(gaps)
    # every s in Ap(S,n) satisfies s <= F + n (since s-n > F => s-n in S)
    return sorted(s for s in range(0, F + n + 1) if inS(gaps, s) and not inS(gaps, s - n))


def gaps_from_generators(gens):
    """Exact semigroup from generators via residue Dijkstra; return gap frozenset."""
    gens = sorted(set(gens))
    m = gens[0]
    INF = None
    dist = [INF] * m
    dist[0] = 0
    changed = True
    while changed:
        changed = False
        for r in range(m):
            if dist[r] is None:
                continue
            for g in gens:
                nr = (r + g) % m
                nd = dist[r] + g
                if dist[nr] is None or nd < dist[nr]:
                    dist[nr] = nd
                    changed = True
    assert all(x is not None for x in dist), "gcd != 1"
    F = max(dist) - m
    return frozenset(x for x in range(1, F + 1) if x < min(dist[x % m]))


def enumerate_tree(max_genus):
    """All numerical semigroups of genus <= max_genus by the Frobenius tree.

    Children of S are S \\ {x} = gaps(S) U {x} for x in msg(S) with x > F(S).
    Returns list levels[g] of frozenset gaps."""
    levels = [[frozenset()]]
    seen = {frozenset()}
    for g in range(max_genus):
        nxt = []
        for gaps in levels[-1]:
            F = F_of(gaps)
            for x in primitives(gaps):
                if x > F:
                    ng = frozenset(set(gaps) | {x})
                    assert ng not in seen, ("duplicate child", ng)
                    seen.add(ng)
                    nxt.append(ng)
        levels.append(nxt)
    return levels


def enumerate_mask_genus_le_8(max_genus=8, B=15):
    """Independent mask scan over membership bits 1..B (classic atlas-4 method)."""
    out = []
    for mask in range(1 << B):
        def mem(x):
            if x == 0:
                return True
            if x < 0:
                return False
            if x <= B:
                return bool((mask >> (x - 1)) & 1)
            return True
        elems = [0] + [i for i in range(1, B + 1) if mem(i)]
        ok = True
        for a in elems:
            for b in elems:
                if a + b <= B and not mem(a + b):
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        F = max([i for i in range(0, B + 1) if not mem(i)] or [-1])
        gg = sum(1 for i in range(1, F + 1) if not mem(i))
        if gg <= max_genus:
            out.append(frozenset(i for i in range(1, F + 1) if not mem(i)))
    return out
