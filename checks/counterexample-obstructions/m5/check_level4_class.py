"""Exact verification of the level-4 carry classification and the level-4 ballot bound.
Exhaustive over m <= MMAX, all 4-subsets of residues, all level patterns a in {1..4}^4
plus random tests with larger levels."""
import sys, math, random
from itertools import combinations, product
from n5lib import apery_dist, lexmin_vec, kappa

def classify_check(m, p):
    """Return (ok, slack_min) for the classification of level-4 carries."""
    a = [q // m for q in p]
    r = [q % m for q in p]
    S1 = [i for i in range(4) if a[i] == 1]
    S2 = [i for i in range(4) if a[i] == 2]
    dist = apery_dist(m, p)
    W = []
    for res in range(m):
        A = dist[res]
        x = lexmin_vec(A, p) if A > 0 else (0, 0, 0, 0)
        W.append((x, A, kappa(x, p, m)))
    B = {}
    for (x, A, kk) in W:
        B.setdefault(A // m, []).append((A % m, kk, x))
    # (a) classification of level-4 carries
    for (res, kk, x) in B.get(4, []):
        if kk == 0:
            continue
        if not kk == 1:
            return False, "kappa != 1"
        if sum(x) == 2:
            supp = [i for i in range(4) if x[i] > 0]
            if len(supp) != 2: return False, "rank2 supp"
            i, j = supp
            if not ((a[i] == 1 and a[j] == 2) or (a[i] == 2 and a[j] == 1)):
                return False, "rank2 levels"
            if r[i] + r[j] < m: return False, "rank2 sum"
        elif sum(x) == 3:
            supp = [i for i in range(4) if x[i] > 0]
            if any(a[i] != 1 for i in supp): return False, "rank3 levels"
            R = sum(x[i] * r[i] for i in range(4))
            if not (m <= R < 2 * m): return False, "rank3 R range"
            if len(supp) == 2:  # a double 2e_i+e_j
                i = [t for t in supp if x[t] == 2][0]
                if not 2 * r[i] < m: return False, "double 2r_i>=m"
            elif len(supp) == 1:
                return False, "rank3 single support"
        else:
            return False, "rank not 2/3"
    # (b) level-2 and level-3 carry structure
    for (res, kk, x) in B.get(2, []):
        if kk != 0: return False, "level2 carry"
    for (res, kk, x) in B.get(3, []):
        if kk > 1: return False, "level3 kappa>1"
    # (c) level-4 ballot bound: slack = Phi_3 + h_4(r) - K^{<r} - kappa_r - 1 >= 0
    if 4 in B:
        M0 = 4 * m - 1
        phi3 = sum((M0 - A) // m - kk for (x, A, kk) in W if A <= M0)
        R4 = set(s for j in range(4) for (s, kk, x) in B.get(j, []))
        for (res, kr, x) in B[4]:
            if kr == 0: continue
            h = sum(1 for s in R4 if s < res)
            Kb = sum(kk for (s, kk, x2) in B[4] if s < res)
            if phi3 + h - Kb - kr - 1 < 0:
                return False, "level4 ballot fails"
    return True, None

def main(mmax, amax):
    total = 0
    for m in range(5, mmax + 1):
        cnt = 0
        for rs in combinations(range(1, m), 4):
            for a in product(range(1, amax + 1), repeat=4):
                p = sorted(a[i] * m + rs[i] for i in range(4))
                if len({q % m for q in p}) < 4: continue
                g = m
                for q in p: g = math.gcd(g, q % m)
                if g != 1: continue
                ok, msg = classify_check(m, p)
                cnt += 1
                if not ok:
                    print("FAIL", m, p, msg); return 1
        total += cnt
        print("m=%d configs=%d ok" % (m, cnt), flush=True)
    # random tests with larger levels and m
    rng = random.Random(4242)
    for it in range(400):
        m = rng.choice([9, 11, 13, 17, 21, 28, 35, 50, 70])
        rs = rng.sample(range(1, m), 4)
        g = m
        for x in rs: g = math.gcd(g, x)
        if g != 1: continue
        a = [rng.choice([1, 1, 1, 2, 2, 3, 4, 5]) for _ in range(4)]
        p = sorted(a[i] * m + rs[i] for i in range(4))
        if len({q % m for q in p}) < 4: continue
        ok, msg = classify_check(m, p)
        total += 1
        if not ok:
            print("FAIL RANDOM", m, p, msg); return 1
    print("TOTAL %d diagrams: level-4 classification + ballot bound verified" % total)
    return 0

if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 9,
                  int(sys.argv[2]) if len(sys.argv) > 2 else 4))
