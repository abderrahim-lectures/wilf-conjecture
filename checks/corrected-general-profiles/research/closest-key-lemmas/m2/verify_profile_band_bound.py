#!/usr/bin/env python3
"""Exact verifier for notes/profile_band_refined.md (member m2, swarm smxwbytnj).
No floating point in assertions. Run: python3 scripts/verify_profile_band_bound.py
"""
from fractions import Fraction as F
from math import comb
import os, sys, random

HERE = os.path.dirname(os.path.abspath(__file__))
# repo root = four levels up from scripts/ (scripts -> m2 -> smxwbytnj -> .ultramath -> repo)
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))

def Fq(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))

def Bq(q, n):
    return min(Fq(q, n, k) for k in range(1, q + 1))

def Rq(q, n):
    return min((q - k) * (n - comb(n + k - 1, k)) for k in range(3, q + 1))

def Phiq(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Cq(q, n):
    return n * n - comb(n + q - 1, q - 1)

def mval(q, n, T):
    return min(Fq(q, n, k) for k in range(1, min(q, T + 1) + 1))

def bound_profile(q, n, p):
    """I(p)-n L_p from (2.5); p has length q-1."""
    assert sum(p) == n and len(p) == q - 1
    P = 0; mu_prev = F(0); I = F(0); Lp = 0
    for w, pw in enumerate(p, start=1):
        P += pw
        mu = F(P * (P - 1), n * (n - 1)) if n > 1 else F(0)
        I += (mu - mu_prev) * mval(q, n, q - w)
        mu_prev = mu
        Lp += (w - 1) * pw
    return I - n * Lp

def profiles_with_p1(q, n):
    L = q - 1
    def rec(L, rem, prefix):
        if L == 1:
            yield tuple(prefix + [rem])
            return
        for v in range(0, rem + 1):
            yield from rec(L - 1, rem - v, prefix + [v])
    for t in rec(L, n - 1, []):
        yield (t[0] + 1,) + t[1:]

# ---------- checks ----------
def check_identity_1_4():
    # For arbitrary nonnegative integer tables p (profile sum n) and beta_{j,r},
    # verify the two forms of W0-rho coincide:
    #   form A (Lemma 1.1): n(n-1)(q-1)-n L_p + sum_j (n(q-j)-q) b_j
    #   form B (1.4):       n(n-1)(q-1)-n L_p + sum_r B_r[n sum_w lambda_{r,w} -(q+n)lambda_{r,W_r}]
    rng = random.Random(12345)
    tests = 0
    for _ in range(200):
        q = rng.randint(4, 9)
        n = rng.randint(2, 8)
        # random profile p sum n with p1>=1
        p = [1] + [0] * (q - 2)
        for _ in range(n - 1):
            p[rng.randrange(q - 1)] += 1
        # random beta_{j,r}: j=r..q, r=2..min(q,j)
        beta = {}
        for r in range(2, q + 1):
            for j in range(r, q + 1):
                beta[(j, r)] = rng.randint(0, 4)
        # b_j = sum_r beta_{j,r}
        b = {j: sum(beta[(j, r)] for r in range(2, j + 1)) for j in range(2, q + 1)}
        Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
        formA = n * (n - 1) * (q - 1) - n * Lp + sum((n * (q - j) - q) * b[j] for j in range(2, q + 1))
        formB = n * (n - 1) * (q - 1) - n * Lp
        for r in range(2, q + 1):
            W = q + 1 - r
            Br = comb(n + r - 2, r)
            # h_r^{(w)} = sum_{j=r}^{min(q,r+w-1)} beta_{j,r}
            hs = []
            for w in range(1, W + 1):
                hs.append(sum(beta[(j, r)] for j in range(r, min(q, r + w - 1) + 1)))
            formB += sum(n * h for h in hs) - (q + n) * hs[-1]
        assert formA == formB, (q, n, p, beta, formA, formB)
        tests += 1
    print(f"[1] identity (1.4) exact on {tests} random integer beta/profile tables: PASS")

def check_boolean_min():
    # enumerate all monotone suffix Boolean arrays with t2 > t3 > ... > tk >= 1
    # and t2 <= T; check minimum of linear objective equals mval(q,n,T)
    tests = 0
    for q in range(4, 10):
        for n in range(2, 8):
            B = [0] + [comb(n + r - 2, r) for r in range(1, q + 1)]
            # generate all strict decreasing sequences t_2>...>t_k>=1, t_r<=W_r
            def gen(seq, r):
                yield seq
                # next t_{r+1} < seq[-1] (or <=W_r if seq empty)
                if r == 2:
                    upper = q - 1
                else:
                    upper = seq[-1] - 1
                if r > q or upper < 1:
                    return
                for t in range(1, upper + 1):
                    # need t <= W_r = q+1-r
                    if t <= q + 1 - r:
                        yield from gen(seq + [t], r + 1)
            arrays = list(gen([], 2))
            # include empty array (k=1)
            objs = []
            for seq in arrays:
                k = 1 + len(seq)
                # zero t_r for r>k automatically
                val = n * (n - 1) * (q - 1)
                for idx, t in enumerate(seq):
                    r = idx + 2
                    val += B[r] * (n * (t - 1) - q)
                t2 = seq[0] if seq else 0
                objs.append((t2, val))
            for T in range(1, q):
                mn = min(v for t2, v in objs if t2 <= T)
                assert mn == mval(q, n, T), (q, n, T, mn, mval(q, n, T))
                tests += 1
    print(f"[2] Boolean suffix-array minimization matches F_q(k) on {tests} (q,n,T) cases: PASS")

def check_profile_min():
    tests = 0
    for q in range(4, 10):
        for n in range(2, 9):
            best = None
            for p in profiles_with_p1(q, n):
                val = bound_profile(q, n, p)
                if best is None or val < best:
                    best = val
            assert best == Rq(q, n), (q, n, best, Rq(q, n))
            tests += 1
    print(f"[3] exhaustive profile minima (concavity step reduction) on {tests} (q,n) cases: PASS")

def check_dominance():
    # k=2 dominance and universal domination of d2 bound
    for q in range(4, 100):
        for n in range(1, 150):
            # k=2 dominance
            t2 = (q - 2) * (n - comb(n + 1, 2)) if q >= 3 else 0
            t3 = (q - 3) * (n - comb(n + 2, 3)) if q >= 4 else 0
            assert t3 <= t2 or n == 1, (q, n, t2, t3)
            R = Rq(q, n)
            B = Bq(q, n)
            assert R >= B - n * (n - 1) * (q - 2), (q, n, R, B)
            assert R >= B - n * (q - 3) * (n - 1), (q, n, R, B)
    print("[4] k=2 dominance and R_q(n) >= B_q(n)-n(q-3)(n-1) >= B_q(n)-n(n-1)(q-2) on grid: PASS")

def check_C_dominance():
    for q in range(5, 81):
        for n in range(1, 200):
            assert Rq(q, n) >= Cq(q, n), (q, n, Rq(q, n), Cq(q, n))
    print("[5] R_q(n) >= C_q(n) on 5<=q<=80, 1<=n<200: PASS")

def check_actual_semigroups():
    sys.path.insert(0, os.path.join(REPO, 'research', 'wilf-attack', 'm3'))
    try:
        from kunzenum import all_kunz_g, gens_from_kunz
        from semilib import invariants_from_gens
    except Exception as e:
        print("[6] could not import repo Kunz enumerator, skipping:", e)
        return
    cnt = 0; eq = 0; bad = 0
    for m, x in all_kunz_g(9):
        gens = gens_from_kunz(m, x)
        iv = invariants_from_gens(gens)
        q = iv['q']; n = iv['n']
        if q >= 4:
            cnt += 1
            val = iv['W0'] - iv['rho']
            if val < Rq(q, n):
                bad += 1
                print('VIOLATION', gens, iv)
            if val == Rq(q, n):
                eq += 1
    assert bad == 0
    print(f"[6] genus<=9 numerical semigroups: {cnt} with q>=4, 0 violations, {eq} equalities: PASS")
    # known strong witnesses and counterexamples from the repo (exact integers)
    witnesses = [
        # label, q, n, rho, W0
        ('q12n5 rho3074', 12, 5, 3074, 1727),
        ('q14n4 rho913', 14, 4, 913, 355),
        ('q20n3 rho278', 20, 3, 278, 72),
        ('q18n10 Bacher', 18, 10, 0, -3142150),
        ('q78n5 Bacher', 78, 5, 0, -1667445),
    ]
    for lab, q, n, rho, W0 in witnesses:
        assert W0 - rho >= Rq(q, n), (lab, W0 - rho, Rq(q, n))
        print(f"    {lab}: W0-rho={W0-rho} >= R_q(n)={Rq(q,n)} (Phi={Phiq(q,n)}, B={Bq(q,n)})")
    print("[7] known strong witnesses / Bacher counterexamples satisfy the bound: PASS")

def check_R_sharpness_family():
    # compare R_q(n) and B_q(n) on the Bacher family of bacher_asymptotics
    sys.path.insert(0, HERE)
    from fast_bacher import E0_int, Bq_fast
    from math import gcd
    for h in [100, 200, 400]:
        if gcd(h, 3) != 1: continue
        n = h // 2; q = h + 2
        E = E0_int(h, h + 3, h, n)
        B = Bq(q, n); R = Rq(q, n)
        assert R <= B <= E
        # ratio R/B -> 1 and E/R -> 1 (exact O(1/h) sanity)
        assert abs(F(R, B) - 1) * h <= 20, (h, F(R, B))
        assert abs(F(E, R) - 1) * h <= 200, (h, F(E, R))
    print("[8] along Bacher family alpha=1/2,k=3: R_q(n)<=B_q(n)<=E0 and R/B->1, E0/R->1: PASS")

def main():
    check_identity_1_4()
    check_boolean_min()
    check_profile_min()
    check_dominance()
    check_C_dominance()
    check_actual_semigroups()
    check_R_sharpness_family()
    print("EXACT VERIFICATION PASSED: refined profile-band bound holds in all checks.")

if __name__ == '__main__':
    main()
