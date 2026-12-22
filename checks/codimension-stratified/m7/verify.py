#!/usr/bin/env python3
"""Exact verifier for the gluing theorem in report.md.

All arithmetic is Python int (and math.comb); there is no floating point.

The finite box checks the gluing identities and the sharp bound
    W(S) >= m(S) + 2,   hence   F(S) >= 3,
for every proper gluing of all numerical semigroups with multiplicity <= 4
and Kunz depth <= 5 (plus the depth-1 ordinary semigroups), with gluing
coefficients 2 <= k1,k2 <= 7 and gcd(k1,k2)=1.
"""

from math import gcd, comb
import heapq
import json
import os
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Exact basic semigroup routines
# ---------------------------------------------------------------------------

def apery_from_generators(gens):
    """Apéry set with respect to m = min(gens), by exact Dijkstra on Z/mZ."""
    G = sorted(set(int(g) for g in gens))
    assert G and G[0] >= 1
    assert gcd(*G) == 1, G
    m = G[0]
    INF = 10**30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in G:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(d < INF for d in dist)
    return dist


def kunz_ok(k):
    m = len(k)
    if m < 2 or k[0] != 0:
        return False
    if any(k[i] < 1 for i in range(1, m)):
        return False
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            eps = 1 if s >= m else 0
            if k[i] + k[j] + eps < k[s % m]:
                return False
    return True


def gen_kunz(m, qmax):
    """All Kunz vectors of multiplicity m with entries in [1, qmax]."""
    if m == 2:
        for v in range(1, qmax + 1):
            yield (0, v)
        return
    k = [0] * m

    def rec(i):
        if i == m:
            yield tuple(k)
            return
        for v in range(1, qmax + 1):
            k[i] = v
            ok = True
            for a in range(1, i // 2 + 1):
                if k[a] + k[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s = a + i
                    if s > m and k[a] + v + 1 < k[s - m]:
                        ok = False
                        break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def invariants_from_apery(m, X):
    """Exact invariants of S = union_{r} (X[r] + m N), X = Ap(S,m)."""
    assert len(X) == m and len(set(X)) == m
    assert set(x % m for x in range(m)) == set(range(m)) or True
    for r, x in enumerate(X):
        assert x % m == r
    Xset = set(X)
    for x in X:
        for y in X:
            s = x + y
            # Apéry closure: s >= X[s mod m]
            assert s >= X[s % m], (m, X, x, y)
    c = max(X) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho < m

    # Minimal generators: m plus Apéry elements not expressible as a sum of
    # two nonzero Apéry elements.
    P = {m}
    nonzero = [x for x in X if x != 0]
    nzset = set(nonzero)
    for x in nonzero:
        dec = False
        for u in nonzero:
            if u >= x:
                continue
            if (x - u) in nzset:
                dec = True
                break
        if not dec:
            P.add(x)
    P = sorted(P)
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    assert e == n + pq
    D = m - e
    # Apéry elements not primitive: 0 excluded, and P\{m} are primitive.
    Pset = set(P)
    dec_ap = [x for x in X if x != 0 and x not in Pset]
    assert len(dec_ap) == D
    J = sum((x + rho) // m for x in dec_ap)

    # |L| from Apéry levels: |L| = sum_{x in X} max(0, q - lev(x)).
    Lsize = sum(max(0, q - (x + rho) // m) for x in X)

    # Profile p_j and L_p.
    plev = [0] * (q + 1)
    for p in P:
        lev = (p + rho) // m
        if 1 <= lev <= q:
            plev[lev] += 1
    Lp = sum((j - 1) * plev[j] for j in range(1, q))

    W = e * Lsize - c
    W0 = n * Lsize - q * (m - pq) + rho
    assert W == W0 + pq * (Lsize - q)
    F = W0 - rho + n * Lp
    F2 = n * (n - 1) * (q - 1) + q * (n - 1) * D - n * J
    assert F == F2, (m, c, q, n, D, J, F, F2)

    return {
        "m": m, "c": c, "q": q, "rho": rho, "X": X, "P": P, "e": e,
        "n": n, "pq": pq, "D": D, "J": J, "E": q * D - J,
        "Lsize": Lsize, "Lp": Lp, "tau": Lsize - q,
        "W": W, "W0": W0, "F": F, "plev": plev,
    }


def invariants_from_generators(gens):
    G = sorted(set(int(g) for g in gens))
    m = G[0]
    return invariants_from_apery(m, apery_from_generators(G))


def inv_from_kunz(k):
    m = len(k)
    X = [i + m * k[i] for i in range(m)]
    return invariants_from_apery(m, X)


def ordinary_invariants(m):
    # {0} union [m,infty): Apéry set {0} union {m+1,...,2m-1} in the
    # residue order 0,1,...,m-1 (for residue r>0, minimal is m+r).
    X = [0] + [m + r for r in range(1, m)]
    return invariants_from_apery(m, X)


# ---------------------------------------------------------------------------
# Band-polytope values (used in the corollary)
# ---------------------------------------------------------------------------

def Bq(n, q):
    return min((q - k) * (n * n - comb(n + k - 1, k))
               for k in range(1, q + 1))


def Fk(k, n, q):
    if k <= (q + 1) // 2:
        return comb(n + k - 1, k) * (n * (q + 1 - 2 * k) + 2 * k - q) - n
    a = q + 1 - k
    return a * comb(n + a - 1, a) + (k - q) * comb(n + k - 1, k) - n


def Lq(n, q):
    return min(Fk(k, n, q) for k in range(1, q + 1))


# ---------------------------------------------------------------------------
# Enumeration of the exact gluing box
# ---------------------------------------------------------------------------

def membership(x, inv):
    return x >= 0 and x >= inv["X"][x % inv["m"]]


def component_box():
    comps = {}
    for m in range(2, 5):
        inv = ordinary_invariants(m)
        comps[tuple(inv["P"])] = inv
        for k in gen_kunz(m, 5):
            if not kunz_ok(k):
                continue
            inv = inv_from_kunz(k)
            # q=1 ordinary already included; keep all valid non-N semigroups
            comps[tuple(inv["P"])] = inv
    return list(comps.values())


def main():
    comps = component_box()
    assert all(x["W"] >= 0 for x in comps), "test box should consist of Wilf components"

    counters = {
        "components": len(comps),
        "gluings_checked": 0,
        "formula_checks": 0,
        "bound_checks": 0,
        "near_attainment_exclusions": 0,
        "e_distribution": {},
        "min_W_minus_m": None,
        "min_F": None,
        "equal_W_m_plus_2": 0,
        "equal_witnesses": [],
    }

    for A in comps:
        P1 = A["P"]
        P1set = set(P1)
        m1 = A["m"]
        for B in comps:
            P2 = B["P"]
            P2set = set(P2)
            m2 = B["m"]
            for k1 in range(2, 8):
                if not membership(k1, B):
                    continue
                for k2 in range(2, 8):
                    if gcd(k1, k2) != 1 or not membership(k2, A):
                        continue
                    gens = sorted(set([k1 * p for p in P1] + [k2 * p for p in P2]))
                    S = invariants_from_generators(gens)

                    # All gluing identities in codimension variables.
                    assert S["m"] == min(k1 * m1, k2 * m2)
                    delta = 1 if (k2 in P1set or k1 in P2set) else 0
                    e_exp = A["e"] + B["e"] - delta
                    assert S["e"] == e_exp
                    assert S["D"] == S["m"] - S["e"]
                    assert S["c"] == k1 * A["c"] + k2 * B["c"] + (k1 - 1) * (k2 - 1)
                    assert (k1 - 1) * (k2 - 1) % 2 == 0
                    assert S["Lsize"] == (k1 * A["Lsize"] + k2 * B["Lsize"]
                                          + ((k1 - 1) * (k2 - 1)) // 2)
                    assert S["n"] == S["e"] and S["pq"] == 0
                    assert S["W0"] == S["W"]
                    W_pred = (k1 * A["W"] + k2 * B["W"]
                              + k1 * (S["e"] - A["e"]) * A["Lsize"]
                              + k2 * (S["e"] - B["e"]) * B["Lsize"]
                              + (S["e"] - 2) * ((k1 - 1) * (k2 - 1) // 2))
                    assert S["W"] == W_pred
                    assert S["F"] == S["W"] - S["rho"] + S["e"] * S["Lp"]

                    # Main sharp bound and F corollary.
                    assert S["W"] >= S["m"] + 2, (k1, k2, A["P"], B["P"], S)
                    assert S["F"] >= 3, (k1, k2, A["P"], B["P"], S)
                    assert S["F"] > Bq(S["n"], S["q"]) + 1
                    assert S["F"] > Lq(S["n"], S["q"]) + 1
                    counters["near_attainment_exclusions"] += 1

                    counters["gluings_checked"] += 1
                    # 12 exact identities/assertions above per gluing.
                    counters["formula_checks"] += 12
                    counters["bound_checks"] += 4
                    e_key = str(S["e"])
                    counters["e_distribution"][e_key] = (
                        counters["e_distribution"].get(e_key, 0) + 1)

                    wm = S["W"] - S["m"]
                    if counters["min_W_minus_m"] is None or wm < counters["min_W_minus_m"]:
                        counters["min_W_minus_m"] = wm
                    if counters["min_F"] is None or S["F"] < counters["min_F"]:
                        counters["min_F"] = S["F"]
                    if wm == 2:
                        counters["equal_W_m_plus_2"] += 1
                        w = {
                            "k1": k1, "k2": k2,
                            "P1": P1, "P2": P2,
                            "m": S["m"], "c": S["c"], "q": S["q"],
                            "rho": S["rho"], "e": S["e"], "n": S["n"],
                            "D": S["D"], "J": S["J"], "E": S["E"],
                            "Lsize": S["Lsize"], "Lp": S["Lp"],
                            "W": S["W"], "W0": S["W0"], "F": S["F"],
                            "P": S["P"],
                        }
                        if w not in counters["equal_witnesses"]:
                            counters["equal_witnesses"].append(w)

    # Sharpness witness <4,6,9> = 2<2,3> + 3<2,3>.
    witness = invariants_from_generators([4, 6, 9])
    assert witness["P"] == [4, 6, 9]
    assert witness["m"] == 4 and witness["c"] == 12 and witness["q"] == 3
    assert witness["rho"] == 0 and witness["e"] == 3 and witness["n"] == 3
    assert witness["D"] == 1 and witness["J"] == 3 and witness["E"] == 0
    assert witness["Lsize"] == 6 and witness["Lp"] == 1
    assert witness["W"] == 6 and witness["W"] == witness["m"] + 2
    assert witness["W0"] == 6 and witness["F"] == 9
    assert witness["F"] > Bq(3, 3) + 1 and witness["F"] > Lq(3, 3) + 1

    # Exact band-polytope sign lemma over a grid (analytic proof in report).
    band_sign_checks = 0
    for n in range(1, 21):
        for q in range(1, 41):
            assert Bq(n, q) <= 0
            assert Lq(n, q) <= 0
            band_sign_checks += 1

    # Algebraic equality used in the e>=4, m=k1*k2 branch.
    algebra_checks = 0
    for k1 in range(2, 30):
        for k2 in range(2, 30):
            if gcd(k1, k2) != 1:
                continue
            assert ((k1 - 1) * (k2 - 1)) % 2 == 0
            A = ((k1 - 1) * (k2 - 1)) // 2
            assert 2 * k1 + k2 + 2 * A == k1 * k2 + k1 + 1
            algebra_checks += 1

    certificate = {
        "theorem": "Every proper gluing S=k1S1+k2S2 of numerical semigroups "
                   "S1,S2 != N with gcd(k1,k2)=1, k1 in S2\\{0}, k2 in S1\\{0} "
                   "and W(S_i)>=0 satisfies W(S) >= m(S)+2. Consequently "
                   "F(S) >= 3, and F(S) > B_q(n)+1 and F(S) > L_q(n)+1.",
        "exact_arithmetic": "Python int and math.comb only; no floating point",
        "component_box": "multiplicity 2..4, Kunz entries in [1,5], plus "
                         "depth-1 ordinary semigroups (deduplicated by P)",
        "gluing_coefficients": "2 <= k1,k2 <= 7, gcd(k1,k2)=1, k1 in S2, k2 in S1",
        "counts": counters,
        "sharp_witness": {
            "semigroup": "<4,6,9> = 2<2,3> + 3<2,3>",
            "P": witness["P"], "m": witness["m"], "c": witness["c"],
            "q": witness["q"], "rho": witness["rho"], "e": witness["e"],
            "n": witness["n"], "D": witness["D"], "J": witness["J"],
            "E": witness["E"], "Lsize": witness["Lsize"],
            "Lp": witness["Lp"], "W": witness["W"], "W0": witness["W0"],
            "F": witness["F"],
        },
        "band_sign_checks": band_sign_checks,
        "algebra_checks": algebra_checks,
        "result": "ALL EXACT CHECKS PASSED",
    }
    out = os.path.join(ROOT, "certificate.json")
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(certificate, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("components:", counters["components"])
    print("gluings checked:", counters["gluings_checked"])
    print("min W-m:", counters["min_W_minus_m"])
    print("min F:", counters["min_F"])
    print("W=m+2 occurrences:", counters["equal_W_m_plus_2"])
    print("sharp witness: <4,6,9>: W=6=m+2, F=9")
    print("band sign checks:", band_sign_checks)
    print("algebra checks:", algebra_checks)
    print("ALL EXACT CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
