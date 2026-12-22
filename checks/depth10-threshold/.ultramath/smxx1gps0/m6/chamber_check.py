#!/usr/bin/env python3
"""Exact checker for single-level level-2 profile p*=(1,n-1,0^{q-3}) witnesses."""
from collections import Counter
from math import comb


def check_pstar(q, n, m, eps, deltas, full_direct=False):
    """Verify S=<m, m+eps+d_i> U [c,inf), c=(q-1)m+eps, has profile p* and
    return exact W0-rho.  Returns (value, bj) or raises AssertionError."""
    assert len(deltas) == n - 1 and len(set(deltas)) == n - 1
    assert all(0 <= d < m for d in deltas)
    rho = m - eps
    assert 1 <= eps < m
    c = q * m - rho
    assert c == (q - 1) * m + eps
    B = [m + eps + d for d in deltas]
    assert all(b < 2 * m for b in B), 'not primitive level-2 size'
    # enumerate multiset sums of B of sizes 1..q-1 with level <= q
    bysum = {}
    s = len(B)

    def rec(idx, left, sumd, r0):
        if idx == s - 1:
            k = left
            r = r0 + k
            if 1 <= r <= q - 1:
                Delta = sumd + k * deltas[idx]
                x = r * (m + eps) + Delta
                j = (x + rho) // m
                if 1 <= j <= q:
                    assert x not in bysum, ('duplicate sum', x)
                    bysum[x] = (r, j)
            return
        for k in range(left + 1):
            rec(idx + 1, left - k, sumd + k * deltas[idx], r0 + k)

    for r in range(1, q):
        rec(0, r, 0, 0)
    byres = {0: [0]}
    for x in bysum:
        byres.setdefault(x % m, []).append(x)
    for r in byres:
        byres[r].sort()
    # distinct residues mod m (0 excluded)
    for r, lst in byres.items():
        if r == 0:
            assert lst == [0], ('residue 0 collision', lst)
        else:
            assert len(lst) == 1, ('residue collision', r, lst)
    # conductor c-1 not in S
    rc = (c - 1) % m
    if rc == 0:
        raise AssertionError('c-1 multiple of m')
    assert not any(y <= c - 1 for y in byres.get(rc, [])), 'c-1 in S'
    # Apéry: x-m not in S for all listed x (no smaller same-residue sum)
    for x in bysum:
        r = x % m
        assert r != 0
        if x - m >= 0:
            # only element in byres[r] is x itself; 0 only for r=0
            assert all(y > x - m for y in byres[r] if y != x), ('not Apery', x)
    bj = Counter(); bp = Counter(); bpq = 0
    for x, (r, j) in bysum.items():
        if r == 1:
            bp[j] += 1
        else:
            bj[j] += 1
    assert bp == {2: n - 1}, ('profile', bp)
    # all size-1 elements must be exactly B (already) and no top primitive issue:
    # p_q = m - (n + sum b_j)
    D = sum(bj.values())
    pq = m - n - D
    assert pq >= 0
    K = n * (n - 1) * (q - 1) - n * (n - 1)
    val = K + sum((n * (q - j) - q) * cnt for j, cnt in bj.items())
    # direct W0 check from the level counts derived above
    alpha = {0: 1, 1: 0}
    for j in range(2, q):
        alpha[j] = (n - 1 if j == 2 else 0) + bj.get(j, 0)
    alpha[q] = bj.get(q, 0)
    assert sum(alpha.values()) == m - pq
    L = sum((q - i) * alpha[i] for i in range(0, q))
    W0 = n * L - q * (m - pq) + rho
    assert W0 - rho == val, (W0 - rho, val)
    return val, dict(sorted(bj.items()))


if __name__ == '__main__':
    import family_check as fc
    from math import comb as _comb
    cases = []
    # saturation witnesses for q=10,11,12, n=2..6
    for q in (10, 11, 12):
        for n in range(2, 7):
            eps, deltas, m = fc.choose_params(q, n)
            target = n * n - _comb(n + q - 2, q - 1) - n * (n - 1)
            cases.append((q, n, m, eps, deltas, target))
    # improved single-shift chamber witnesses
    improved = [
        (10, 2, 17, 2, [0], -8),
        (10, 3, 88, 3, [0, 7], -52),
        (11, 2, 19, 2, [0], -9),
        (11, 3, 106, 5, [1, 6], -63),
        (12, 2, 21, 2, [0], -10),
        (12, 3, 126, 7, [0, 5], -75),
        (11, 4, 4060, 3, [819, 834, 873], -296),
        (11, 5, 6915, 5, [1403, 1428, 1473, 1480], -1075),
        (11, 6, 298850, 7,
         [60673, 61202, 62050, 62143, 62766], -3242),
        (12, 5, 8808, 2, [1486, 1521, 1566, 1572], -1367),
        (12, 6, 263892, 8,
         [44786, 45066, 45193, 45860, 45948], -4488),
        (13, 3, 4680, 3, [819, 820], -90),
        (13, 4, 4614, 5, [770, 799, 809], -500),
    ]
    cases += improved
    for q, n, m, eps, ds, target in cases:
        v, bj = check_pstar(q, n, m, eps, ds)
        assert v == target, (q, n, v, target)
        print(f"q={q} n={n} m={m} eps={eps} deltas={ds} -> W0-rho={v} bj={bj}")
    print("ALL CHAMBER WITNESS CHECKS PASSED")
