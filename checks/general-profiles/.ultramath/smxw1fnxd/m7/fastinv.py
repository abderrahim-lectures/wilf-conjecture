#!/usr/bin/env python3
"""Fast exact invariants of S = <{m} U B> U [c,inf), c = q*m - rho.
Works for large m: Apéry set represented by combos (O(q^ngens)) plus tails."""
from math import comb


def fast_inv(m, rho, q, B):
    """B: tuple of generators other than m (assumed distinct, >m, <c).
    Returns dict or None if not valid with conductor c and P cap L = {m} U B."""
    c = q * m - rho
    if not (0 <= rho < m) or c <= 0:
        return None
    B = sorted(set(B))
    for b in B:
        if b <= m or b >= c:
            return None
    lim = c + m
    nb = len(B)
    # enumerate combos
    combo = {}
    # recursive enumeration of multiplicities e_i with sum e_i <= q+1
    def rec(i, val, cnt):
        if i == nb:
            res = val % m
            cur = combo.get(res)
            if cur is None or val < cur:
                combo[res] = val
            return
        b = B[i]
        v = val
        e = 0
        while cnt + e <= q + 1 and v < lim:
            rec(i + 1, v, cnt + e)
            e += 1
            v += b
    rec(0, 0, 0)
    # Apéry: w(r) = min(combo[r], c + ((r - c) % m))
    cmod = c % m
    def tail(r):
        return c + ((r - cmod) % m)
    # residue with tail = c+m-1 is r* = (c-1) % m
    rstar = (c - 1) % m
    if rstar in combo and combo[rstar] < c + m - 1:
        return None  # conductor smaller than c
    # build ap dict for residues where combo < tail (replaced) ; all others are tails
    ap = {}
    for r, v in combo.items():
        if v < tail(r):
            ap[r] = v
    # check all B are Apéry (in ap or equal tail) and primitive; no other primitive below c
    apvals = {}
    # multiplicities by level
    alpha = [0] * (q + 1)
    # start: all tails level q
    alpha[q] = m
    for r, v in ap.items():
        j = (v + rho) // m
        if j <= q:
            alpha[j] += 1
            alpha[q] -= 1
        else:
            return None
    # primitives below c: Apéry elements y < c that are primitive
    # collect Apéry elements below c: ap values < c
    # (tails are >= c)
    prim_below = []
    for r, v in ap.items():
        if v >= c or v == 0:
            continue
        # y = v: decomposable iff exists b in B, b < v, v - b in S
        dec = False
        for b in B:
            if b < v:
                rem = v - b
                rr = rem % m
                wv = ap.get(rr)
                if wv is None:
                    wv = tail(rr)
                if rem >= wv:
                    dec = True
                    break
        if not dec:
            prim_below.append(v)
    Pset = set(B)
    if sorted(prim_below) != sorted(B):
        return None
    # also need B themselves to be Apéry? If b in B is primitive it is in Ap (b - m not in S since b - m < b, if b - m in S then b = m + (b-m) decomposable) -> automatic
    # p_q: primitives in [c, c+m) = Apéry elements >= c that are not decomposable
    pq = 0
    for r in range(m) if m <= 4000 else []:
        pass
    # compute pq by iterating over Apéry elements >= c: these are tails for residues not in ap, plus ap values >= c.
    # Instead of O(m), note primitive y >= c: y decomposable iff exists b in B with b < y and y - b in S.
    # For y = tail(r) = c + j: y - b in S iff y - b >= w((y-b) mod m).
    # We'll just iterate over all m residues when m is small enough; else use combos...
    # For efficiency, iterate over all residues (m can be up to ~10^4; acceptable for sampling).
    for r in range(m):
        v = ap.get(r)
        if v is None:
            v = tail(r)
        if v < c:
            continue
        dec = False
        for b in B:
            if b < v:
                rem = v - b
                rr = rem % m
                wv = ap.get(rr)
                if wv is None:
                    wv = tail(rr)
                if rem >= wv:
                    dec = True
                    break
        if not dec:
            pq += 1
    dq = m - pq
    n = len(B) + 1
    # alpha[q] should be |X_q| - pq? alpha[q] currently counts ALL Apéry elements at level q (incl primitives)
    # fix: alpha_q = |X_q \ P|
    alpha_q = alpha[q] - pq
    L = sum((q - i) * alpha[i] for i in range(q))
    W0 = n * L - q * dq + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    return dict(m=m, rho=rho, q=q, c=c, n=n, B=tuple(B), alpha=alpha[:q] + [alpha_q],
                L=L, d_q=dq, W0=W0, Phi=Phi, slack=W0 - Phi)


if __name__ == '__main__':
    # sanity checks against known examples
    # <5,7> U [24,inf): m=5, q=5, rho=1, B=(7,)
    print(fast_inv(5, 1, 5, (7,)))
    # <14,22,23> U [56,inf): m=14, q=4, rho=0, B=(22,23)
    print(fast_inv(14, 0, 4, (22, 23)))
    # <19,26,27> U [90,inf): m=19, q=5, rho=5, B=(26,27)
    print(fast_inv(19, 5, 5, (26, 27)))
    # q=12 example: m=4677, c=52794, q=12, rho=3330, B=(5681,5682,5737,5747)
    r = fast_inv(4677, 3330, 12, (5681, 5682, 5737, 5747))
    print(r)
