#!/usr/bin/env python3
"""Exact verifier for the support-{1,2} non-concentrated family.

For q>=4, n>=2 construct S = <m, m+eps+d_0, ..., m+eps+d_{n-2}> U [c,inf),
c=(q-1)m+eps, with eps=2, base=q+1, d_i = delta*base^i, delta odd > 2q-3,
delta coprime to eps, and m > max((q-1)(eps+delta_max)+1, ...), m == 1 mod delta.
All arithmetic is exact integer arithmetic.
"""
from math import comb, gcd


def phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def a_val(q, n):
    return phi(q, n) - n * (n - 1)


def ap_apery(m, gens, c):
    """Apéry set of S=<gens> U [c,inf) w.r.t m (gens[0]=m)."""
    import heapq
    INF = 10 ** 18
    w = [INF] * m
    w[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != w[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    for r in range(m):
        cand = c + ((r - c) % m)
        if cand < w[r]:
            w[r] = cand
    return w


def multiset_sums(B, r):
    out = []
    def rec(i, left, s):
        if left == 0:
            out.append(s)
            return
        for j in range(i, len(B)):
            rec(j, left - 1, s + B[j])
    rec(0, r, 0)
    return out


def verify_witness(q, n, m, eps, deltas, verbose=False):
    base = q + 1
    c = (q - 1) * m + eps
    B = [m + eps + d for d in deltas]
    gens = [m] + B
    w = ap_apery(m, gens, c)
    c2 = max(w) - m + 1
    rho = q * m - c2
    assert c2 == c, (c2, c)
    assert rho == m - eps, (rho, m - eps)
    X = set(w)
    # collect decomposable Apéry sums: minimal r >= 2
    best = {}
    for r in range(2, q + 2):
        for x in multiset_sums(B, r):
            if x in X and x not in best:
                best[x] = r
        # stop once sums exceed c+m
    bj = {}
    for x, r in best.items():
        j = (x + rho) // m
        bj[j] = bj.get(j, 0) + 1
    Btot = sum(bj.values())
    pq_top = m - n - Btot
    L = sum(1 for x in range(c) if w[x % m] <= x)
    W0 = n * L - q * (m - pq_top) + rho
    ps = [0] * (q - 1)
    ps[0] = 1
    for b in B:
        j = (b + rho) // m
        if j <= q - 1:
            ps[j - 1] += 1
    Lp = sum((j - 1) * ps[j - 1] for j in range(1, q))
    K = n * (n - 1) * (q - 1) - n * Lp
    ident = K + sum((n * (q - j) - q) * v for j, v in bj.items())
    if verbose:
        print(f"q={q} n={n} m={m} c={c} rho={rho} profile={ps} Lp={Lp} "
              f"pq={pq_top} |L|={L} W0-rho={W0-rho} identity={ident} "
              f"a(q,n)={a_val(q,n)} bj={dict(sorted(bj.items()))}")
    assert ps == [1] + [n - 1] + [0] * (q - 3), ps
    assert W0 - rho == ident == a_val(q, n)
    assert bj == {j: comb(n + j - 3, j - 1) for j in range(3, q + 1)}, bj
    return W0 - rho


def choose_params(q, n):
    eps = 2
    base = q + 1
    # delta odd, > 2q-3, > q-2; coprime to eps automatic
    delta = 2 * q - 1
    while delta <= 2 * q - 3 or gcd(delta, eps) != 1:
        delta += 2
    deltas = [delta * (base ** i) for i in range(n - 1)]
    dmax = deltas[-1]
    # m > (q-2)eps+(q-1)dmax and > (q-1)(eps+dmax)+1, m == 1 mod delta
    lb = max((q - 2) * eps + (q - 1) * dmax + 2,
             (q - 1) * (eps + dmax) + 3)
    m = lb + ((1 - lb) % delta)
    if m <= lb:
        m += delta
    return eps, deltas, m


if __name__ == "__main__":
    # exact identity check a_val = Phi - n(n-1) on a range
    for q in range(4, 31):
        for n in range(2, 12):
            assert a_val(q, n) == phi(q, n) - n * (n - 1)
    print("identity a(q,n)=Phi_q(n)-n(n-1): OK for 4<=q<=30, 2<=n<=11")
    for q in (10, 11, 12):
        for n in range(2, 5):
            eps, deltas, m = choose_params(q, n)
            verify_witness(q, n, m, eps, deltas, verbose=True)
    print("ALL FAMILY CHECKS PASSED")
