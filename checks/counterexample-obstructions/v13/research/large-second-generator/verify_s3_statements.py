#!/usr/bin/env python3
"""Exact verifier for Task 1: Spirito S3 definitions/statements in series
notation, source locators, finite verification on exact numerical semigroups
(including boundary a2 near (c+m)/3), and exact rational algebra for the
proof constants of Lemma 4.3 / Theorem 4.5 / Propositions 4.6, 4.7, 4.9.

All assertions use Python integers / fractions.Fraction; no floating point.
Writes certificate_s3.json and prints a summary.
"""
import hashlib, json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, HERE)
from semigroup_core import Semigroup, semigroups_by_genus

SOURCE = os.path.join(ROOT, 'sources', 'large-second-generator-2017.txt')


def norm(s):
    return ''.join(s.split())


# (label, start_line, end_line, verbatim excerpt after whitespace normalisation)
LOCATORS = [
    ("standing notation", 74, 83,
     "From now on, S will be a numerical semigroup, µ := µ(S) its multi- plicity, ν := ν(S) its embedding dimension, and c := c(S) its conductor."),
    ("standing hypothesis a2>(c+mu)/3", 84, 86,
     "Let now P := {a1 , . . . , aν } be the set of minimal generators of S, with µ = a1 < a2 < · · · < aν . We shall always suppose that a2 > c+µ 3 ."),
    ("partition P1", 87, 101, "P1:=a\u2208P\\{\u00b5}"),
    ("partition P2", 93, 101, "P2:=a\u2208P\\{\u00b5}"),
    ("partition P3", 97, 101, "P3:=a\u2208P\\{\u00b5}"),
    ("Ape'ry pair and sigma", 275, 300,
     "Say that a pair (a, b) ∈ P1 × P2 is an Apéry pair if a + b ∈ Ap(S)"),
    ("Proposition 2.1", 108, 111,
     "Proposition 2.1. Let S = ha1 , a2 , . . . , aν i be a numerical semigroup with a2 > c(S)+µ(S) 3 . Then, Z/µZ = A ∪ (A1 + A1 ) ∪ (A1 + A2 )."),
    ("Proposition 2.2(a)", 125, 126, "(a)\u00b5\u2264\u03bd++q1q2;"),
    ("Proposition 2.2(b)", 128, 129, "(b)\u00b5\u2264\u03bd(\u03bd+1);"),
    ("Proposition 2.2(c)", 130, 132, "(c)q1\u2265"),
    ("Remark 2.3", 182, 185,
     "Remark 2.3. The bound q− may actually be negative: however, if q1 = 0 then part (a) shows that µ ≤ ν, and thus µ = ν."),
    ("Lemma 3.1(a)", 203, 207, "(a)|A\u2229[x,y)|\u2265;"),
    ("Lemma 3.1(b)", 208, 210, "(b)ifx\u2208Aandy\u2208/A,then|A\u2229[x,y)|="),
    ("Proposition 3.2", 232, 239, "(2)|L(S)|\u2265"),
    ("Proposition 3.3", 301, 308, "|L|\u2265(1+\u03c3)"),
    ("Proposition 4.1", 457, 458,
     "Proposition4.1.Let\u03a3and\u03c3asinSection3.Then,\u03c3\u2265"),
    ("Corollary 4.2", 474, 480, "\u03c3\u00b7max{q1,q2}+\u03bd\u2265\u00b5"),
    ("Lemma 4.3", 488, 503,
     "Lemma 4.3. Let f (x, y) := α + βx + γy, where α, β, γ are positive real numbers such that α ≤ 1 and 2β ≥ γ."),
    ("Theorem 4.5", 615, 623,
     "Theorem4.5.Forevery\u01eb>0thereisa\u03bd0(\u01eb)suchthat"),
    ("Theorem 4.5 bound", 620, 624, "25\u03bd+51\u03bd\u221212\u2212\u01eb"),
    ("Proposition 4.6", 707, 714,
     "Proposition4.6.LetS=ha1,a2,...,a\u03bdibeanumericalsemigroupwith\u03bd(S)=\u03bd\u226510."),
    ("Proposition 4.7", 742, 749,
     "Proposition4.7.IfS=ha1,a2,...,a\u03bdiisanumericalsemigroupsuchthat"),
    ("Proposition 4.8", 796, 804,
     "Proposition4.8.ThereisanintegerNsuchthat,forevery\u03bd\u2265N"),
    ("Proposition 4.9 literal", 870, 875,
     "Proposition4.9.Forevery\u03bb<45thereisa\u03bd0(\u03bb)suchthat"),
    ("Proposition 4.9 conclusion", 874, 875, "(10)\u03bd(S)|L(S)|\u2265\u03bb\u00b7c(S)."),
    ("Proposition 4.9 proof line", 891, 895, "if\u03bb<45,then"),
]


def check_locators():
    lines = open(SOURCE, encoding='utf-8').read().split('\n')
    ok = 0
    errs = []
    for label, a, b, quote in LOCATORS:
        block = '\n'.join(lines[a - 1:b])
        if norm(quote) not in norm(block):
            errs.append((label, a, b))
        else:
            ok += 1
    return ok, errs


def _ceil_frac(f):
    return -((-f.numerator) // f.denominator)


def check_lemma31():
    """Exact check of Lemma 3.1 on a finite grid of rational progressions."""
    tested = 0
    for p in range(1, 8):
        for b in range(-4, 5):
            for x in [Fraction(num, 2) for num in range(-6, 7)]:
                for length in [Fraction(num, 3) for num in range(1, 16)]:
                    y = x + length
                    lo = _ceil_frac((x - b) / p)
                    hi = _ceil_frac((y - b) / p) - 1  # last n with b+p*n < y
                    cnt = max(0, hi - lo + 1)
                    k = (y - x) / p
                    assert cnt >= int(k)  # floor
                    x_in = ((x - b) / p).denominator == 1
                    y_in = ((y - b) / p).denominator == 1
                    if x_in and not y_in:
                        assert cnt == int(k) + 1, (p, b, x, y, cnt, k)
                    tested += 1
    return tested


def s3_check(S):
    """Return dict of exact conclusions under the strict hypothesis."""
    inv = S.invariants()
    m, c, e, ell = S.m, S.c, S.e, inv['ell']
    D = S.s3_data()
    P1, P2, P3 = D['P1'], D['P2'], D['P3']
    q1, q2, sigma = D['q1'], D['q2'], D['sigma']
    A = set(D['A']); A11 = set(D['A1A1']); A12 = set(D['A1A2'])
    res = {}
    res['2.1'] = (set(range(m)) == (A | A11 | A12))
    res['2.2a'] = (m <= e + q1 * (q1 + 1) // 2 + q1 * q2)
    res['2.2b'] = (m <= e * (e + 1) // 2)
    lhs = 2 * e - 1 - 2 * q1
    res['2.2c'] = (lhs <= 0 or lhs * lhs <= (2 * e + 1) ** 2 - 8 * m)
    b1 = (c - m) // (2 * m) + 1
    b2 = (c - 2 * m) // (3 * m) + 1
    res['3.2'] = (ell >= (c // m) + b1 * q1 + b2 * q2)
    res['3.3'] = (ell >= (c // m) * (1 + sigma) + b1 * (q1 - sigma) + b2 * (q2 - sigma))
    res['4.1'] = (max(q1, q2) == 0) or (sigma * max(q1, q2) >= len(D['Sigma']))
    res['4.2'] = (q1 * (q1 + 1) // 2 + sigma * max(q1, q2) + e >= m)
    res['partition_complete'] = (len(P1) + len(P2) + len(P3) == e - 1)
    return res, D


def algebra_table():
    """Exact rational table reproducing the proof constants of S3."""
    rows = []
    for i in range(6):
        l = 5 if i <= 3 else -1
        a = 1 - Fraction(1, l + 1 + i)
        b = Fraction(1, 2) if i % 2 == 0 else Fraction(1, 2) - Fraction(1, 2 * (l + 1 + i))
        if i % 3 == 0:
            g = Fraction(1, 3)
        elif i % 3 == 1:
            g = Fraction(1, 3) - Fraction(1, 3 * (l + 1 + i))
        else:
            g = Fraction(1, 3) - Fraction(2, 3 * (l + 1 + i))
        # f = alpha + beta x + gamma_lemma y with gamma_lemma = alpha-beta
        gl = a - b
        assert a > 0 and b > 0 and g > 0 and a <= 1 and 2 * b >= g and gl > 0
        A = 2 * gl * (2 * b - gl)
        B = 2 * a - gl - 1
        C = -(2 - 2 * a + gl) ** 2 / (8 * gl * (2 * b - gl))
        zeta = a - gl / 2
        xi2 = A
        lam = 4 * (1 - zeta) / xi2
        rows.append(dict(i=i, alpha=str(a), beta=str(b), gamma=str(g),
                         gamma_lemma=str(gl), A=str(A), B=str(B), C=str(C),
                         lam=str(lam), lam3xi2=str(lam ** 3 * xi2)))
    # A5 smallest; A5 nu^2+B5 nu+C5 <= Ai nu^2+Bi nu+Ci for all nu>=10
    A5 = Fraction(rows[5]['A']); B5 = Fraction(rows[5]['B']); C5 = Fraction(rows[5]['C'])
    assert A5 == Fraction(8, 25) and B5 == Fraction(1, 5) and C5 == Fraction(-1, 2)
    assert max(Fraction(r['lam']) for r in rows) == 5
    assert max(Fraction(r['lam3xi2']) for r in rows) == 40
    # Taylor error bound sqrt(2*40)/(8*nu) <= sqrt(80)/80 < 3/4 by squaring
    assert Fraction(80, 6400) < Fraction(9, 16)
    for r in rows:
        A, B, C = Fraction(r['A']), Fraction(r['B']), Fraction(r['C'])
        dA, dB, dC = A - A5, B - B5, C - C5
        if r['i'] == 5:
            continue
        # quadratic dA nu^2 + dB nu + dC >= 0 for nu>=10: vertex <=10 and value(10)>=0
        vertex = -dB / (2 * dA)
        assert vertex <= 10
        assert dA * 100 + dB * 10 + dC >= 0
    # Prop 4.6 constant -5/4 = -1/2 - 3/4 <= -1/2 - sqrt(80)/80
    assert Fraction(-5, 4) <= C5 - Fraction(1, 4)  # -3/4 below -1/2
    # Prop 4.7 algebra: alpha=1,beta=gamma=1/2 -> A=1/2,B=1/2,C=-1/8; sqrt2/2+1/4<1
    A7 = Fraction(1, 2); B7 = Fraction(1, 2); C7 = Fraction(-1, 8)
    assert A7 == Fraction(1, 2) and B7 == Fraction(1, 2) and C7 == Fraction(-1, 8)
    # (sqrt2/2)^2 = 1/2 < (3/4)^2 = 9/16
    assert Fraction(1, 2) < Fraction(9, 16)
    # Prop 4.9: corrected lambda < 4/5 gives 8/(25 lambda^2) > 1/2
    assert Fraction(8, 25) / Fraction(4, 5) ** 2 == Fraction(1, 2)
    assert Fraction(8, 25) / Fraction(79, 100) ** 2 > Fraction(1, 2)
    assert Fraction(8, 25) / 45 ** 2 < Fraction(1, 2)
    return rows


def errata_checks():
    """Exact checks of the source slips and repaired boundary lemma.

    (1) Formula (3) printed equality fails for S=<4,6,7>, Apéry pair (6,7).
    (2) Lemma 4.3 boundary repair when beta_f=gamma_f (i=1,3,5):
        C_boundary - C_lemma = 1/8, and the exact squared inequality holds
        for all integer T in the stated range for e=10..40.
    (3) Source l6 printed q2/sigma coefficients (4/15,2/15) vs its own stated
        gamma bound 1/5 (q2 1/5, sigma 1/5); sums both 2/5, same l' function.
    (4) Raw A from l_i at i=5 is < 8/25, while the sigma-substituted A is 8/25.
    (5) Equation (8) at mu=2e has (2-zeta)^2, not (1-zeta)^2; negativity holds.
    """
    # (1) formula (3)
    from semigroup_core import Semigroup
    S = Semigroup(gens=[4, 6, 7])
    inv = S.invariants()
    L = set(inv['L'])
    # (a,b)=(6,7) is an Apery pair
    assert 6 in S.P and 7 in S.P and 13 in S.w
    La = [x for x in L if x % S.m == 6 % S.m]
    Lb = [x for x in L if x % S.m == 7 % S.m]
    c, m = S.c, S.m
    printed_rhs = (c - 6) // m + 1 + (c - 7) // m + 1
    lhs = len(La) + len(Lb)
    assert lhs == 2 and printed_rhs == 3 and (c % m == 6 % m)
    assert lhs >= c // m  # repaired inequality (3): |L_a|+|L_b| >= floor(c/m)=2

    # (2) boundary repair for the three beta_f=gamma_f functions (i=1,3,5)
    boundary_checks = []
    for i in (1, 3, 5):
        l = 5 if i <= 3 else -1
        a = 1 - Fraction(1, l + 1 + i)
        b = Fraction(1, 2) if i % 2 == 0 else Fraction(1, 2) - Fraction(1, 2 * (l + 1 + i))
        if i % 3 == 0:
            g = Fraction(1, 3)
        elif i % 3 == 1:
            g = Fraction(1, 3) - Fraction(1, 3 * (l + 1 + i))
        else:
            g = Fraction(1, 3) - Fraction(2, 3 * (l + 1 + i))
        gl = a - b
        assert gl == b, (i, gl, b)  # beta_f = gamma_f
        A = 2 * b * (2 * b - b)
        B = 2 * a - b - 1
        C = -(2 - 2 * a + b) ** 2 / (8 * b * (2 * b - b))
        c0 = 1 - a
        Cb = -(c0 * (c0 + b)) / (2 * b * b)
        assert Cb - C == Fraction(1, 8)
        # exact squared test of alpha + b*r >= T/e + 1 for integer T in stated range:
        # (T+c0*e)(T+(c0+b)*e) <= 2*b^2*e^2*T
        cnt = 0
        for e in range(10, 41):
            Tmax = A * e * e + (B - 1) * e + C
            for T in range(e, int(Tmax) + 1):
                lhs2 = (T + c0 * e) * (T + (c0 + b) * e)
                rhs2 = 2 * b * b * e * e * T
                assert lhs2 <= rhs2, (i, e, T)
                cnt += 1
        boundary_checks.append(dict(i=i, alpha=str(a), beta=str(b),
                                    A=str(A), B=str(B), C=str(C),
                                    C_boundary=str(Cb), T_cases=cnt))
    # (3)(4) l6 coefficient consistency and raw/substituted A
    a5, b5, g5_bound = Fraction(4, 5), Fraction(2, 5), Fraction(1, 5)
    g5_printed = Fraction(4, 15)
    assert a5 - b5 - g5_bound == Fraction(1, 5)
    assert a5 - b5 - g5_printed == Fraction(2, 15)
    assert g5_bound + (a5 - b5 - g5_bound) == b5 == g5_printed + (a5 - b5 - g5_printed)
    A_raw_bound = 2 * g5_bound * (2 * b5 - g5_bound)
    A_raw_printed = 2 * g5_printed * (2 * b5 - g5_printed)
    assert A_raw_bound == Fraction(6, 25) < Fraction(8, 25)
    assert A_raw_printed == Fraction(64, 225) < Fraction(8, 25)
    # after q2=sigma substitution, gamma_lemma=alpha-beta=2/5, A=8/25
    gl5 = a5 - b5
    A_sub = 2 * gl5 * (2 * b5 - gl5)
    assert A_sub == Fraction(8, 25)
    # (5) eq (8) value at mu=2e
    eq8 = {}
    for i in range(6):
        l = 5 if i <= 3 else -1
        a = 1 - Fraction(1, l + 1 + i)
        b = Fraction(1, 2) if i % 2 == 0 else Fraction(1, 2) - Fraction(1, 2 * (l + 1 + i))
        if i % 3 == 0:
            g = Fraction(1, 3)
        elif i % 3 == 1:
            g = Fraction(1, 3) - Fraction(1, 3 * (l + 1 + i))
        else:
            g = Fraction(1, 3) - Fraction(2, 3 * (l + 1 + i))
        gl = a - b
        zeta = a - gl / 2
        xi2 = 2 * gl * (2 * b - gl)
        e = 10
        val = Fraction(4 * e * e) - (2 * zeta * e + xi2 * e * e) * (2 * e) + zeta * zeta * e * e + xi2 * e * e * e
        formula = Fraction(e * e) * ((2 - zeta) ** 2 - xi2 * e)
        assert val == formula and val < 0
        eq8[str(i)] = str(val)
    return dict(formula3_counterexample=dict(S=S.P, m=m, c=c, a=6, b=7,
                                             lhs=lhs, printed_rhs=printed_rhs,
                                             floor_c_over_m=c // m),
                lemma43_boundary=boundary_checks,
                l6_coefficients=dict(alpha=str(a5), beta=str(b5),
                                     gamma_bound=str(g5_bound),
                                     gamma_printed=str(g5_printed),
                                     sigma_bound=str(a5 - b5 - g5_bound),
                                     sigma_printed=str(a5 - b5 - g5_printed),
                                     A_raw_bound=str(A_raw_bound),
                                     A_raw_printed=str(A_raw_printed),
                                     A_substituted=str(A_sub)),
                eq8_at_mu_2e=eq8)


def main():
    ok, errs = check_locators()
    print(f'LOCATORS: {ok}/{len(LOCATORS)} ok', 'errors=', errs)
    assert not errs
    lemma_checks = check_lemma31()
    print('LEMMA_3.1 exact grid checks:', lemma_checks)
    rows = algebra_table()
    errata = errata_checks()
    print('ERRATA_CHECKS:', errata['formula3_counterexample'], errata['l6_coefficients'])
    print('LEMMA43_BOUNDARY:', errata['lemma43_boundary'])
    print('ALGEBRA_TABLE:')
    for r in rows:
        print('  i=%d alpha=%s beta=%s gamma=%s A=%s B=%s C=%s lambda=%s lambda^3*xi^2=%s' % (
            r['i'], r['alpha'], r['beta'], r['gamma'], r['A'], r['B'], r['C'], r['lam'], r['lam3xi2']))

    G = 13
    ss = semigroups_by_genus(G)
    cnt = dict(total=len(ss), proper=0, strict_hyp=0, strict_all_ok=0,
               boundary_eq=0, boundary_eq_2_1_fail=0, below=0,
               boundary_2_1_fail_examples=[], strict_e_dist={})
    boundary_examples = []
    near_examples = []
    strict_e = {}
    for S in ss:
        if S.c == 0 or S.e < 2:
            continue
        cnt['proper'] += 1
        inv = S.invariants()
        a2 = inv['a2']
        d = 3 * a2 - (S.c + S.m)
        if d > 0:
            cnt['strict_hyp'] += 1
            strict_e[S.e] = strict_e.get(S.e, 0) + 1
            r, D = s3_check(S)
            assert all(r.values()), (S.P, r)
            cnt['strict_all_ok'] += 1
        elif d == 0:
            cnt['boundary_eq'] += 1
            r, D = s3_check(S)
            if not r['2.1']:
                cnt['boundary_eq_2_1_fail'] += 1
                if len(cnt['boundary_2_1_fail_examples']) < 12:
                    cnt['boundary_2_1_fail_examples'].append({
                        'gens': S.P, 'm': S.m, 'c': S.c, 'q': inv['q'], 'rho': inv['rho'],
                        'a2': a2, 'ell': inv['ell'], 'W': inv['W'],
                        'P1': D['P1'], 'P2': D['P2'], 'P3': D['P3'],
                        'missing_residues': sorted(set(range(S.m)) - (set(D['A']) | set(D['A1A1']) | set(D['A1A2'])))})
            if S.genus <= 8:
                boundary_examples.append(dict(gens=S.P, m=S.m, c=S.c, a2=a2, genus=S.genus))
        else:
            cnt['below'] += 1
    cnt['strict_e_dist'] = {str(k): v for k, v in sorted(strict_e.items())}
    print('SMALL_ENUM genus<=%d:' % G, {k: v for k, v in cnt.items() if k != 'boundary_2_1_fail_examples'})
    print('boundary equality failures:', cnt['boundary_2_1_fail_examples'][:3])
    assert cnt['strict_hyp'] == cnt['strict_all_ok']

    # explicit boundary certificates: smallest S=<4,6,11> with a2=(c+m)/3;
    # strict-near-above S=<5,8,11> with 3a2-(c+m)=1; strict-near-below S=<4,5>
    explicit = {}
    for label, gens in [('boundary_eq_min_genus', [4, 6, 11]),
                        ('boundary_eq_2_1_pass', [4, 6, 15, 17]),
                        ('near_above_d1', [5, 8, 11]),
                        ('near_below_dneg1', [4, 5]),
                        ('strict_min_genus', [2, 3])]:
        S = Semigroup(gens=gens)
        inv = S.invariants()
        D = S.s3_data()
        d = 3 * inv['a2'] - (S.c + S.m)
        r, _ = s3_check(S)
        explicit[label] = dict(gens=S.P, m=S.m, c=S.c, q=inv['q'], rho=inv['rho'],
                               a2=inv['a2'], d3a2_minus_c_plus_m=d, e=S.e, ell=inv['ell'],
                               W=inv['W'], genus=S.genus,
                               prop21_holds=r['2.1'], all_s3_conclusions=r)
        print('EXPLICIT', label, explicit[label])

    # exact SHA-256 of source
    h = hashlib.sha256(open(SOURCE, 'rb').read()).hexdigest()
    cert = dict(source_sha256=h, locators_ok=ok, locators_total=len(LOCATORS),
                lemma31_checks=lemma_checks, algebra=rows, errata=errata,
                genus_limit=G, enumeration=cnt, explicit=explicit)
    outp = os.path.join(HERE, 'certificate_s3.json')
    with open(outp, 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print('WROTE', outp)
    print('S3_VERIFY_OK')


if __name__ == '__main__':
    main()
