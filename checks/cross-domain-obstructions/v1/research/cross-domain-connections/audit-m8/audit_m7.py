#!/usr/bin/env python3
"""Independent audit of m7's tree-transform claims (Cisto A/B transforms, witnesses,
infinite family, restricted census). Exact integers."""
from math import ceil
from genus_tree import enumerate_by_genus
from ns_ref import ns_from_gens_and_conductor, NS

def gaps_of(S):
    return [x for x in range(1, S.c) if not S.contains(x)]

def special_gaps(S):
    gaps = set(gaps_of(S))
    res = []
    vals = [s for s in range(1, S.c) if S.contains(s)]
    for h in gaps:
        if not S.contains(2*h):
            continue
        if all(S.contains(h + s) for s in vals):
            res.append(h)
    return sorted(res)

def apery_from_membership(m, inS, F):
    A = []
    for r in range(m):
        s = r
        while not inS(s):
            s += m
        assert s <= F + 2*m + 2
        A.append(s)
    return tuple(A)

def A_transform(S):
    F = S.c - 1
    sg = [h for h in special_gaps(S) if h != F]
    if not sg:
        return None
    h = max(sg)
    if not (h > S.m):
        return None
    m_old = S.m
    def inT(s):
        return s == h or (s != m_old and S.contains(s))
    mT = next(s for s in range(1, F + m_old + 2) if inT(s))
    A = apery_from_membership(mT, inT, F)
    return NS(A), h

def B_transform(S):
    gaps = gaps_of(S)
    F = S.c - 1
    rest = [g for g in gaps if g != F]
    if not rest:
        return None
    u = max(rest)
    m_old = S.m
    def inT(s):
        return s == u or (s != m_old and S.contains(s))
    mT = next(s for s in range(1, F + m_old + 2) if inT(s))
    A = apery_from_membership(mT, inT, F)
    return NS(A), u

def check_witnesses():
    print("== witness invariants ==")
    T = ns_from_gens_and_conductor([12,14,16,19,20,22,29], 38)
    print("T: m,c,q,rho,g,|L|,e,P,W,W0 =", T.m,T.c,T.q,T.rho,T.c-T.L_size,T.L_size,T.e,T.P,T.W,T.W0)
    print("T small elements =", [x for x in range(T.c) if T.contains(x)])
    print("T special gaps =", special_gaps(T))
    S = ns_from_gens_and_conductor([10,12,14,16,29,31,33,35], 38)
    Ares = A_transform(S)
    assert Ares is not None
    AS, h = Ares
    print("A(S) h =", h, "; A(S) Apery == T.A?", AS.A == T.A, "e(S),e(T) =", S.e, T.e, "W(S),W(T)=", S.W, T.W)
    assert AS.A == T.A
    # check e(S)>e(T) etc.
    S_B = ns_from_gens_and_conductor([6,7,9,10], 12)
    print("S_B: m,c,g,|L|,e,P,W=", S_B.m, S_B.c, S_B.c-S_B.L_size, S_B.L_size, S_B.e, S_B.P, S_B.W,
          "L=", [x for x in range(S_B.c) if S_B.contains(x)])
    childA = ns_from_gens_and_conductor([3,10,14], 12)
    r = A_transform(childA)
    assert r is not None and r[0].A == S_B.A
    print("A(<3,10,14>_12)=S_B verified; special gaps S_B =", special_gaps(S_B))
    S_A = ns_from_gens_and_conductor([6,9,11,13,16], 15)
    print("S_A: m,c,g,|L|,e,P,W=", S_A.m, S_A.c, S_A.c-S_A.L_size, S_A.L_size, S_A.e, S_A.P, S_A.W,
          "L=", [x for x in range(S_A.c) if S_A.contains(x)])
    childB = ns_from_gens_and_conductor([3,13,17], 15)
    r2 = B_transform(childB)
    assert r2 is not None and r2[0].A == S_A.A
    print("B(<3,13,17>_15)=S_A verified; special gaps S_A =", special_gaps(S_A))

def check_family():
    print("== family S_{m,k} ==")
    cnt = 0
    for k in range(3, 8):
        d = k - 1
        for m in range(2*k - 1, 40):
            q = ceil((m - 1) / d)
            S = ns_from_gens_and_conductor(list(range(m, m + k)), q * m)
            assert S.m == m and S.c == q*m and S.rho == 0 and S.q == q
            assert S.e == k and S.n == k and S.p_q == 0
            ell = q + d*q*(q-1)//2
            assert S.L_size == ell
            assert S.W == q*(k + k*d*(q-1)//2 - m) and S.W == S.W0 and S.W > 0
            assert list(S.P) == list(range(m, m + k))
            # leaf criteria checked by m7: SG(S) cap [1,m-1] empty
            assert all(h >= m for h in special_gaps(S))
            cnt += 1
    print(f"family formulas verified on {cnt} pairs (k=3..7, 2k-1<=m<=39)")

def check_restricted_census(G=18):
    print("== restricted totals (2<=|L|<=g-2) ==")
    by, total = enumerate_by_genus(G, verbose=False)
    out = []
    for g in range(4, G+1):
        cnt = sum(1 for S in by[g] if 2 <= S.L_size <= g-2)
        out.append((g, cnt))
    print(out)

if __name__ == "__main__":
    check_witnesses()
    check_family()
    check_restricted_census(18)
