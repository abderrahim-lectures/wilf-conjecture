"""Exact verification of the reformulation identities on many semigroups."""
import random
from math import comb, gcd
from fast import invariants


def ident_checks(gens, c):
    d = invariants(gens, c)
    m, q, rho, n = d["m"], d["q"], d["rho"], d["n"]
    X = d["X"]
    P = set(d["P"])
    lev = lambda x: (x + rho) // m
    assert all(0 <= lev(x) <= q for x in X)
    A = sum(q - lev(x) for x in X if x != 0)
    D = sum(1 for x in X if x != 0 and x not in P)
    C = comb(n + q - 2, q - 1)
    # (1) |L| = q + A
    assert d["L"] == q + A, (d["L"], q + A)
    # (2) W_0 = n|L| + rho - q(D+n)
    assert d["W0"] == n * d["L"] + rho - q * (D + n)
    # (3) W_0 = n|L| - c + q p_q
    assert d["W0"] == n * d["L"] - c + q * d["p_q"]
    # (4) G = nA - qD + C - n^2 + rho
    assert d["G"] == n * A - q * D + C - n * n + rho
    # (5) Kunz form: E = sum_a (q - x_a);  G = nE - qD + C - n^2 - (n-1)rho
    xs = [(x - (x % m)) // m for x in X if x != 0]
    E = sum(q - v for v in xs)
    assert d["G"] == n * E - q * D + C - n * n - (n - 1) * rho
    # (6) m = D + n + p_q
    assert m == D + n + d["p_q"]
    # (7) A = sum_{i<=q-1}(q-i) alpha_i ; G = nA - qD + C - n^2 + rho
    return True


def boundary_identity(qmax=25, nmax=25):
    for q in range(4, qmax + 1):
        for n in range(1, nmax + 1):
            B = lambda r: comb(n + r - 2, r)
            A = (q - 1) * (n - 1) + sum((q - 1 - r) * B(r) for r in range(2, q))
            D = sum(B(r) for r in range(2, q))
            G = n * A - q * D + comb(n + q - 2, q - 1) - n * n
            assert G == 0, (q, n, G)
    return True


if __name__ == "__main__":
    rng = random.Random(2024)
    cnt = 0
    # exhaustive small generators with small conductor
    for m in range(3, 13):
        for _ in range(400):
            q = rng.randint(3, 10)
            rho = rng.randint(0, m - 1)
            c = q * m - rho
            k = rng.randint(0, 4)
            if c - 1 <= m + 1:
                continue
            rest = sorted(rng.sample(range(m + 1, c), min(k, c - m - 2)))
            gens = [m] + rest
            g0 = 0
            for g in gens:
                g0 = gcd(g0, g)
            if g0 != 1:
                continue
            try:
                d = invariants(gens, c)
            except Exception:
                continue
            if d["n"] != len(gens):
                continue
            ident_checks(gens, c)
            cnt += 1
    print("identity checks passed on", cnt, "semigroups")
    assert boundary_identity()
    print("boundary identity G=0 verified for 4<=q<=25, 1<=n<=25")
    # the (12,5) example
    d = invariants([4677, 5681, 5682, 5737, 5747], 52794)
    ident_checks([4677, 5681, 5682, 5737, 5747], 52794)
    print("(12,5) example: G =", d["G"], " W0 =", d["W0"], " rho =", d["rho"],
          " Phi =", d["Phi"], " W0-rho-Phi =", d["W0"] - d["rho"] - d["Phi"])
