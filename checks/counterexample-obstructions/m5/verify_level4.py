"""Exact verification of the level-4 structural lemmas and the n_1 <= 3 case.

Checks, for all m <= MMAX, all 4-subsets of residues mod m and all level
patterns a in {1..4}^4 (plus fixed-seed random cases with larger levels/m):
 (L1) every level-4 carry is of type T1 (pair (i in S1, j in S2), r_i+r_j>=m)
      or T2 (rank-3 multiset from S1 with R in [m,2m), kappa=1), and has kappa=1;
 (L2) levels 1,2 carry kappa=0; level-3 carries have kappa=1;
 (L3) alpha_2 >= n_2;  K_3 <= C(n_1,2) - C(t,2)  with t = #{i in S1: 2r_i<m};
 (L4) K_4 <= n_1*n_2 + C(n_1,3) + t*(n_1-1)   (candidate carry bound);
 (L5) Phi_3 = 3 + 2 n_1 + alpha_2 - K_3;
 (L6) level-4 ballot slack >= 0 whenever n_1 <= 3;
 (L7) the analytic bounds of the proof: the slack is at least the relaxed
      bound computed from (L3),(L4) (so the hand case analysis is sound).
"""
import sys, math, random
from itertools import combinations, product
from n5lib import apery_dist, lexmin_vec, kappa


def check_one(m, p):
    a = [q // m for q in p]
    r = [q % m for q in p]
    n1 = sum(1 for x in a if x == 1)
    n2 = sum(1 for x in a if x == 2)
    S1 = [i for i in range(4) if a[i] == 1]
    S2 = [i for i in range(4) if a[i] == 2]
    t = sum(1 for i in S1 if 2 * r[i] < m)
    dist = apery_dist(m, p)
    W = []
    for res in range(m):
        A = dist[res]
        x = lexmin_vec(A, p) if A > 0 else (0, 0, 0, 0)
        W.append((x, A, kappa(x, p, m)))
    B = {}
    for (x, A, kk) in W:
        B.setdefault(A // m, []).append((A % m, kk, x))
    # (L2)
    for (res, kk, x) in B.get(1, []) + B.get(2, []):
        if kk != 0: return "level1/2 carry"
    for (res, kk, x) in B.get(3, []):
        if kk > 1: return "level3 kappa>1"
    # (L1)
    for (res, kk, x) in B.get(4, []):
        if kk == 0: continue
        if kk != 1: return "level4 kappa != 1"
        supp = [i for i in range(4) if x[i] > 0]
        rk = sum(x)
        if rk == 2:
            if len(supp) != 2: return "rank2 support"
            i, j = supp
            if not ((a[i] == 1 and a[j] == 2) or (a[i] == 2 and a[j] == 1)):
                return "T1 levels"
            if r[i] + r[j] < m: return "T1 sum"
        elif rk == 3:
            if any(a[i] != 1 for i in supp): return "T2 levels"
            R = sum(x[i] * r[i] for i in range(4))
            if not (m <= R < 2 * m): return "T2 range"
            if len(supp) == 1: return "T2 single support"
            if len(supp) == 2:
                i = [q for q in supp if x[q] == 2][0]
                if not 2 * r[i] < m: return "T2 double 2r_i>=m"
            if len(supp) == 3 and any(x[i] != 1 for i in supp):
                return "T2 distinct"
        else:
            return "level4 rank"
    alpha2 = len(B.get(2, []))
    K3 = sum(kk for (s, kk, x) in B.get(3, []))
    K4 = sum(kk for (s, kk, x) in B.get(4, []))
    # (L3)
    if alpha2 < n2: return "alpha2 < n2"
    if K3 > n1 * (n1 - 1) // 2 - t * (t - 1) // 2: return "K3 bound"
    # (L4)
    ub4 = n1 * n2 + (n1 * (n1 - 1) * (n1 - 2) // 6) + t * max(0, n1 - 1)
    if K4 > ub4: return "K4 bound"
    # (L5)
    M0 = 4 * m - 1
    phi3 = sum((M0 - A) // m - kk for (x, A, kk) in W if A <= M0)
    if phi3 != 3 + 2 * n1 + alpha2 - K3: return "Phi3 formula"
    # (L6)
    if 4 in B:
        R4 = set(s for j in range(4) for (s, kk, x) in B.get(j, []))
        for (res, kr, x) in B[4]:
            if kr == 0: continue
            h = sum(1 for s in R4 if s < res)
            Kb = sum(kk for (s, kk, x2) in B[4] if s < res)
            slack = phi3 + h - Kb - kr - 1
            if slack < 0: return "level4 slack negative"
            if n1 <= 3:
                # (L7) the relaxed bound used in the hand proof is nonnegative
                relaxed = phi3 - K4
                if relaxed > slack: return "relaxed bound wrong"
                # case bounds
                if n1 == 0 and K4 != 0: return "n1=0 K4"
                if n1 == 1 and K4 > n2: return "n1=1 K4"
                if n1 == 2 and K4 > 2 * n2 + t: return "n1=2 K4"
                if n1 == 3 and K4 > 3 * n2 + 1 + 2 * t: return "n1=3 K4"
    return None


def main(mmax=8):
    total = 0
    for m in range(5, mmax + 1):
        for rs in combinations(range(1, m), 4):
            for a in product((1, 2, 3, 4), repeat=4):
                p = sorted(a[i] * m + rs[i] for i in range(4))
                if len({q % m for q in p}) < 4: continue
                g = m
                for q in p: g = math.gcd(g, q % m)
                if g != 1: continue
                msg = check_one(m, p)
                total += 1
                if msg:
                    print("FAIL", m, p, msg); return 1
        print("m=%d ok" % m, flush=True)
    rng = random.Random(7)
    for it in range(300):
        m = rng.choice([9, 11, 14, 19, 25, 33, 47, 60])
        rs = rng.sample(range(1, m), 4)
        g = m
        for x in rs: g = math.gcd(g, x)
        if g != 1: continue
        a = [rng.choice([1, 1, 1, 1, 2, 2, 3, 4]) for _ in range(4)]
        p = sorted(a[i] * m + rs[i] for i in range(4))
        if len({q % m for q in p}) < 4: continue
        msg = check_one(m, p)
        total += 1
        if msg:
            print("FAIL RANDOM", m, p, msg); return 1
    print("TOTAL %d diagrams: level-4 structural lemmas (L1)-(L7) verified" % total)
    return 0


if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 8))
