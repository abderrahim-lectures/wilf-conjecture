#!/usr/bin/env python3
"""Exact verifier for notes/bacher_asymptotics.md (member m2, swarm smxwbytnj).
No floating point in any assertion: integer / fractions.Fraction only.
Run: python3 scripts/verify_bacher_asymptotics.py
"""
from fractions import Fraction as F
from math import comb, gcd, floor, ceil
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__)))

from fast_bacher import E0_int, Bq_fast
from semigroup_analyze import analyze_bacher

# ---------- reference implementations ----------
def E0_frac(h, a, b, n):
    """Bacher Theorem 12 formula (11), direct exact Fraction version."""
    def phi(i):
        return F((-i * a) % b, b)
    def moc(k, i):
        if i == 0: return 1
        return comb(k + i - 1, i)
    sh = moc(n - 1, h)
    s = moc(n, h)
    val = F(-(h - 1) * sh, 1)
    val += n * sum(phi(h - i) * moc(n - 1, i) for i in range(h))
    val -= phi(h) * s
    assert val.denominator == 1
    return int(val)

def E0_saw(h, k, n):
    """Formula (1.2): -(h-1)s_h + (n/h) sum (ik mod h) s_i, exact integer."""
    sh = comb(n + h - 2, h)
    total = 0
    m = 1
    for i in range(0, h):
        total += ((i * k) % h) * m
        m = m * (n + i - 1) // (i + 1)
    num = -h * (h - 1) * sh + n * total  # divide by h
    assert num % h == 0
    return num // h

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bq(q, n):
    return Bq_fast(q, n)

def pred(h, a, b):
    for bp in range(1, h + 1):
        if (a * bp - 1) % b == 0:
            ap = (a * bp - 1) // b
            if gcd(ap, bp) == 1 and bp + b > h:
                return ap, bp
    return None

def bacher_params_b_eq_h(h, k, n):
    """m,c,q,rho for Bacher S(h, (h+k)/h, Delta) with Delta base(h+1) powers size n-1."""
    a = h + k; b = h
    ap, bp = pred(h, a, b)
    if n >= 2:
        Delta = [0] + [(h + 1) ** i for i in range(0, n - 2)]
    else:
        Delta = []
    d = max(Delta) if Delta else 0
    m = (b + bp) * (h * d + 1) - b * bp * d
    maxGamma = (a + ap) * (h * d + 1) - a * bp * d + d
    c = h * maxGamma + 1 - m
    q = (c + m - 1) // m
    rho = q * m - c
    return m, c, q, rho, ap, bp

def L_alpha_k(alpha, k):
    """Exact L(alpha,k) from Theorem 2.1, alpha Fraction>0."""
    assert alpha > 0
    beta = 1 / alpha
    sstar = floor(beta) + 1
    r = 1 + alpha
    expo = sstar - k + 1
    if expo >= 0:
        return F(k - 1, sstar) * (r ** expo), sstar
    else:
        return F(k - 1, sstar) / (r ** (-expo)), sstar

# ---------- checks ----------
def check_formulas():
    cnt = 0
    for h in range(2, 25):
        for k in range(1, h + 1):
            if gcd(h, k) != 1:
                continue
            for n in range(2, 12):
                e1 = E0_frac(h, h + k, h, n)
                e2 = E0_saw(h, k, n)
                e3 = E0_int(h, h + k, h, n)
                assert e1 == e2 == e3, (h, k, n, e1, e2, e3)
                cnt += 1
    print(f"[1] formula (1.2) == Bacher (1.1) on {cnt} exact (h,k,n) triples: PASS")

def check_q4_equality():
    cnt = 0
    for n in range(3, 60):
        e = E0_frac(3, 5, 3, n)
        assert e == -comb(n, 3) == Bq(4, n) == Phi(4, n), n
        cnt += 1
    print(f"[2] q=4 exact attainment E0(3,5/3,n)=-C(n,3)=B_4(n) for n=3..59 ({cnt} checks): PASS")

def check_examples():
    # accepted counterexamples
    cases = [(16, 3, 10, -3142150, 18), (73, 6, 5, -1667445, 78)]
    for h, k, n, Eexp, qexp in cases:
        e = E0_frac(h, h + k, h, n)
        assert e == Eexp, (h, k, n, e, Eexp)
        m, c, q, rho, ap, bp = bacher_params_b_eq_h(h, k, n)
        assert q == qexp and rho == 0, (h, k, n, q, rho)
        assert e < Phi(q, n) and e >= Bq(q, n), (e, Phi(q, n), Bq(q, n))
        print(f"    (h,k,n)=({h},{k},{n}): E0={e}, q={q}, rho={rho}, Phi={Phi(q,n)}, B_q={Bq(q,n)}")
    print("[3] accepted Bacher counterexamples reproduce exactly and satisfy E0>=B_q: PASS")

def check_symbolic_algebra():
    try:
        import sympy as sp
    except Exception as ex:
        print("[4] sympy unavailable, skipping symbolic algebra checks:", ex)
        return
    alpha, x = sp.symbols('alpha x', positive=True)
    r = 1 + alpha
    S0 = x / (1 - x)
    S1 = x / (1 - x) ** 2
    S2 = x ** 2 / (1 - x) ** 3
    subs = {x: 1 / r}
    assert sp.simplify(S0.subs(subs) - 1 / alpha) == 0
    assert sp.simplify(S1.subs(subs) - r / alpha ** 2) == 0
    assert sp.simplify(S2.subs(subs) - r / alpha ** 3) == 0
    k = sp.symbols('k', positive=True)
    bracket = 2 * x * S1 - (1 - x) * S2 - k * S1
    assert sp.simplify(bracket.subs(subs) - (1 - k * r) / alpha ** 2) == 0
    # E0/s_h limit
    E0lim = sp.simplify(1 + (1 - k * r) / alpha)
    assert sp.simplify(E0lim + (k - 1) * r / alpha) == 0
    # ratio formula algebra
    # E0/Phi limit = (k-1) r^{2-k} = E0lim / (-r^{k-1}/alpha)
    ratio_phi = sp.simplify((- (k - 1) * r / alpha) / (- r ** (k - 1) / alpha))
    assert sp.simplify(ratio_phi - (k - 1) * r ** (2 - k)) == 0
    print("[4] symbolic geometric-sum and limit identities (sympy exact): PASS")

def check_grid_limits_and_bound():
    alphas = [F(1,4),F(1,3),F(2,5),F(1,2),F(3,5),F(2,3),F(3,4),F(4,5),F(1),F(5,4),F(4,3),F(3,2),F(2)]
    bad = 0; tests = 0; maxerr = F(0); maxrec = None
    for alpha in alphas:
        for k in range(1, 9):
            # check L<=1 and equality at optimal k
            L, sstar = L_alpha_k(alpha, k)
            assert L <= 1, ('L>1', alpha, k, L)
            kopt = ceil(1 / alpha) + 1
            Lopt, _ = L_alpha_k(alpha, kopt)
            assert Lopt == 1, ('opt!=1', alpha, kopt, Lopt)
            # finite exact ratios on multiples of alpha denominator
            for h in [100, 200, 400]:
                if h % alpha.denominator != 0 or gcd(h, k) != 1:
                    continue
                n = int(alpha * h)
                q = h + k - 1
                E = E0_frac(h, h + k, h, n)
                B = Bq(q, n)
                assert E >= B, ('E<Bq', h, k, alpha, n, E, B)
                ratio = F(E, B)
                err = abs(ratio - L)
                # O(1/h) empirical check with generous exact constant 50
                assert err * h <= 50, ('slow convergence?', h, k, alpha, float(err * h))
                tests += 1
                if err > maxerr:
                    maxerr = err; maxrec = (h, k, alpha, n, ratio, L, err * h)
                if E < B: bad += 1
    print(f"[5] grid exact checks: {tests} cases, E0>=B_q always (bad={bad}), L<=1 always, L(alpha,k_opt)=1; max |ratio-L|={maxerr} at {maxrec[:6]}: PASS")

def check_semigroup_reconstruction():
    tests = 0
    for h in range(3, 7):
        for k in range(1, h + 1):
            if gcd(h, k) != 1:
                continue
            for n in range(3, 6):
                # skip large m
                m0, c0, q0, rho0, ap, bp = bacher_params_b_eq_h(h, k, n)
                if m0 > 12000:
                    continue
                r, meta = analyze_bacher(h, h + k, h, n)
                E = E0_frac(h, h + k, h, n)
                assert r['rho'] == 0 and r['q'] == h + k - 1, (h, k, n, r['q'], r['rho'])
                assert r['W0'] == E, (h, k, n, r['W0'], E)
                # concentrated: p_1 = n and all other p_j = 0
                assert r['n'] == n and r['p'][0] == n and all(x == 0 for x in r['p'][1:]), (h, k, n, r['p'])
                assert r['W'] > 0
                tests += 1
    print(f"[6] direct semigroup reconstruction for {tests} small Bacher concentrated semigroups (profile, q, rho=0, W0=E0, W>0): PASS")

def check_explicit_family():
    # alpha=1/2, k=3: E0/B_q -> 1 and E0/Phi_q -> 4/3
    for h in [40, 100, 200, 400]:
        if gcd(h, 3) != 1: continue
        n = h // 2; q = h + 2
        E = E0_frac(h, h + 3, h, n)
        B = Bq(q, n); P = Phi(q, n)
        assert E >= B and E < P, (h, E, B, P)
        # exact O(1/h) checks (constant 20)
        assert abs(F(E, B) - 1) * h <= 20
        assert abs(F(E, P) - F(4, 3)) * h <= 20
    print("[7] explicit family alpha=1/2,k=3: E0/B_q->1, E0/Phi_q->4/3, E0<Phi_q on h=40..400: PASS")

def main():
    check_formulas()
    check_q4_equality()
    check_examples()
    check_symbolic_algebra()
    check_grid_limits_and_bound()
    check_semigroup_reconstruction()
    check_explicit_family()
    print("EXACT VERIFICATION PASSED: all Bacher-asymptotics assertions hold.")

if __name__ == '__main__':
    main()
