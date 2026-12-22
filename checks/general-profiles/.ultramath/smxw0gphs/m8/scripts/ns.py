"""Exact numerical-semigroup invariants (integers only).

Kunz enumeration, profile, alpha_j, |L|, d_q, W0, Phi_q, slack.
"""
from math import comb
from itertools import product

def phi_q(q, n):
    # Phi_q(n) = -C(n,3) - sum_{r=4}^{q-1} C(n+r-2, r)
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))

def semigroup_from_kunz(m, x):
    """x = (x_1,...,x_{m-1}) Kunz vector.  Returns (S_set_up_to, c, Ap)."""
    Ap = [0] + [m * x[i - 1] + i for i in range(1, m)]
    c = max(Ap) - m + 1
    return Ap, c

def invariants_from_apery(m, Ap):
    """Ap: list of m Apéry elements w_0=0<... one per residue. Returns dict."""
    Ap = sorted(Ap)
    assert Ap[0] == 0 and len(set(a % m for a in Ap)) == m and len(Ap) == m
    c = Ap[-1] - m + 1
    q = -(-c // m)          # ceil(c/m)
    rho = q * m - c
    bound = c + m + 2
    inS = [False] * (bound + 1)
    # S = Ap + m*N  (up to bound)
    for a in Ap:
        t = a
        while t <= bound:
            inS[t] = True
            t += m
    S = [t for t in range(bound + 1) if inS[t]]
    # minimal generators: s in S, s>0, not a sum of two positive elements of S
    P = []
    Sset = set(S)
    for s in S:
        if s == 0:
            continue
        red = False
        for a in S:
            if a == 0 or a >= s:
                continue
            if (s - a) in Sset and (s - a) > 0:
                red = True
                break
        if not red:
            P.append(s)
    L = [s for s in S if s < c]
    n = sum(1 for p in P if p < c)
    D = set()
    Sp = [s for s in S if s > 0]
    for i, a in enumerate(Sp):
        for b in Sp[i:]:
            D.add(a + b)
    I = lambda j: (j * m - rho, (j + 1) * m - rho)
    alpha = []
    X = Ap
    for j in range(q):
        lo, hi = I(j)
        alpha.append(sum(1 for a in X if lo <= a < hi))
    lo, hi = I(q)
    Xq = [a for a in X if lo <= a < hi]
    Pq = [p for p in P if lo <= p < hi]
    alpha.append(len([a for a in Xq if a not in P]))
    p = [0] * (q + 1)
    for j in range(q + 1):
        lo, hi = I(j)
        p[j] = sum(1 for a in P if lo <= a < hi)
    d_q = sum(1 for a in D if lo <= a < hi)
    W0 = n * len(L) - q * d_q + rho
    W = len(P) * len(L) - c
    return dict(m=m, c=c, q=q, rho=rho, P=P, e=len(P), n=n, Lsize=len(L),
                alpha=alpha, p=p, d_q=d_q, W0=W0, W=W,
                phi=phi_q(q, n), slack=W0 - phi_q(q, n),
                Pq=len(Pq), Xq=len(Xq))

def kunz_valid(m, x):
    """x indexed 0..m-2 for residues 1..m-1."""
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                if x[i-1] + x[j-1] < x[s-1]:
                    return False
            elif s > m:
                if x[i-1] + x[j-1] + 1 < x[s-m-1]:
                    return False
            else:
                pass  # s == m: automatic
    return True

def gen_kunz(m, Q, depth=None):
    """All valid Kunz vectors with 1 <= x_i <= Q (so depth <= Q+1ish); if depth given, filter q==depth."""
    x = [0] * (m - 1)
    out = []
    def rec(i):
        if i == m - 1:
            Ap = [0] + [m * x[k-1] + k for k in range(1, m)]
            c = max(Ap) - m + 1
            q = -(-c // m)
            if depth is None or q == depth:
                out.append(tuple(x))
            return
        res = i + 1
        for v in range(1, Q + 1):
            ok = True
            for j in range(1, res):
                s = j + res
                if s < m:
                    if x[j-1] + v < x[s-1]:
                        ok = False; break
                elif s > m:
                    if x[j-1] + v + 1 < x[s-m-1]:
                        ok = False; break
            if ok:
                x[i] = v
                rec(i + 1)
        x[i] = 0
    rec(0)
    return out
