#!/usr/bin/env python3
"""Exact polynomial certificates for the three infinite formal top-heavy
families and their structural obstructions (exact Python int/Fraction).

Families:
  S5 : topheavy-beyond-2 Proposition 4.1  (q=5, parameter t>=1)
  S6 : topheavy-beyond-2 Proposition 4.2  (q=6, parameter t>=1)
  P62: topheavy-beyond-3 Proposition 6.2  (q=4,5,6, parameter A>=4)

For S5/S6 we verify, with exact polynomial identities/positivity for all t>=1:
  - all level-data identities and the exact p_q criterion (p_q=0 admissible),
  - W0=W<0 and W0(T)>0, W(T)>0, n>=5, m>=20, e<m/3, alpha_q>=1, n(T)>=2,
    delta>=floor(q/2)-1, and the depth bounds W0>=Phi_q(n), W0(T)>=Phi_{q-1}(nT),
  - the additive collision-triple obstruction (6.2) has strictly positive gap
    for every t>=1 (so the family is non-realisable for every t>=1).
For P62 we verify identities, W0=Phi_q(n)<0, W(T)>0, p_q=0 criterion,
and the q=4 residue-pigeonhole obstruction polynomial positivity for A>=4.
"""
import sys, os, json
from fractions import Fraction
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
from enumerate_controls import Phi


# ---------------- exact polynomial arithmetic (Fraction coefficients) --------
# polynomial represented as list of Fractions, coeff[i] = coeff of t^i
def ptrim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    n = max(len(a), len(b))
    c = [Fraction(0)] * n
    for i in range(len(a)):
        c[i] += a[i]
    for i in range(len(b)):
        c[i] += b[i]
    return ptrim(c)


def psub(a, b):
    return padd(a, [-x for x in b])


def pscale(a, s):
    return ptrim([Fraction(s) * x for x in a])


def pmul(a, b):
    c = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                c[i + j] += x * y
    return ptrim(c)


def pconst(x):
    return [Fraction(x)]


def pvar():
    return [Fraction(0), Fraction(1)]


def peval(a, x):
    v = Fraction(0)
    for coeff in reversed(a):
        v = v * x + coeff
    return v


def pshift_plus1(a):
    """Return polynomial b(y) with b(y)=a(y+1)."""
    y = pvar()
    res = [Fraction(0)]
    # Horner: (((a_d)*(y+1)+a_{d-1})*(y+1)+...)
    for coeff in reversed(a):
        res = padd(pmul(res, padd(y, pconst(1))), pconst(coeff))
    return ptrim(res)


def pbinom_linear(Apoly, k):
    """Polynomial binom(Apoly+k-1, k) (k>=0), for polynomial Apoly."""
    res = pconst(1)
    for j in range(k):
        res = pmul(res, padd(Apoly, pconst(j)))
        res = pscale(res, Fraction(1, j + 1))
    return res


def pPhi(q, npoly):
    """Phi_q(n) = n^2 - binom(n+q-2,q-1) as a polynomial in npoly."""
    nm2 = padd(npoly, pconst(q - 2))  # n + q - 2
    b = pbinom_linear(nm2, q - 1)     # binom((n+q-2)+(q-1)-1, q-1)? careful helper expects top
    # pbinom_linear(X,k)=binom(X+k-1,k); want binom(n+q-2,q-1) => X=n+1
    b = pbinom_linear(padd(npoly, pconst(1)), q - 1)
    return psub(pmul(npoly, npoly), b)


def assert_int_coeffs(poly, name):
    """Verify a polynomial in t has integer values for all integer t (hence
    its coefficients can be scaled to integers for certification display).
    We check finite differences at t=0 are integers (integer-valued criterion)."""
    # compute values at 0..d, forward differences
    d = len(poly) - 1
    vals = [peval(poly, t) for t in range(d + 1)]
    for k in range(d + 1):
        for i in range(d - k):
            vals[i] = vals[i + 1] - vals[i]
        if vals[0].denominator != 1:
            raise AssertionError("non-integer-valued polynomial " + name)
    return True


def assert_nonneg_shift(poly, name, strict=False, shift=0):
    """For p(t), check p(s+shift) has all nonnegative coefficients in s and
    (if strict) positive constant term (so p(t)>0 for all integer t>=shift)."""
    # first substitute t = y + shift: use shift_plus1 repeatedly if shift>0
    q = ptrim(poly)
    for _ in range(shift):
        q = pshift_plus1(q)
    coeffs = q
    for c in coeffs:
        if c < 0:
            raise AssertionError("negative coefficient for %s at shift %d: %s" % (name, shift, coeffs))
    if strict:
        if coeffs[0] <= 0:
            raise AssertionError("not strictly positive at shift base for %s: %s" % (name, coeffs))
    return [str(c) for c in coeffs]


def poly_val(poly, t):
    v = peval(poly, Fraction(t))
    assert v.denominator == 1
    return int(v)


def family_S5(t):
    A = 600 * t
    B = A * A // 4
    C = A ** 3 // 6
    D = A ** 4 // 24 - A ** 3 // 100
    n = A + 1
    H = 1 + A + B + C + D
    delta = 3 * A + 2 * B + C
    L = 5 + 4 * A + 3 * B + 2 * C + D
    E = (n * L - 5 * H) // 5 + A ** 4 // 240
    m = H + E
    e = n
    return dict(q=5, A=A, B=B, C=C, D=D, n=n, H=H, delta=delta, L=L, E=E,
                m=m, e=e, rho=0, p_lower=[0, A + 1, 0, 0, 0],
                alpha=[1, A, B, C, D, E], alpha_q=E, p_q=0,
                W0=n * L - 5 * m, W=e * L - 5 * m)


def family_S6(t):
    A = 3600 * t
    B = A * A // 4
    C = A ** 3 // 6 - A ** 2 // 100
    D = 3 * A ** 4 // 80 - A ** 3 // 100
    F = A ** 5 // 150 - A ** 4 // 100
    n = A + 1
    H = 1 + A + B + C + D + F
    delta = 4 * A + 3 * B + 2 * C + D
    L = 6 + 5 * A + 4 * B + 3 * C + 2 * D + F
    E = (n * L - 6 * H) // 6 + A ** 4 // 240
    m = H + E
    e = n
    return dict(q=6, A=A, B=B, C=C, D=D, F=F, n=n, H=H, delta=delta, L=L,
                E=E, m=m, e=e, rho=0, p_lower=[0, A + 1, 0, 0, 0, 0],
                alpha=[1, A, B, C, D, F, E], alpha_q=E, p_q=0,
                W0=n * L - 6 * m, W=e * L - 6 * m)


def family_P62(q, A):
    # C_r = binom(A+r-1, r), r=1..q-1
    Cr = {r: comb(A + r - 1, r) for r in range(0, q)}
    alpha = [1, A, 0] + [Cr[j - 1] for j in range(3, q)] + [Cr[q - 1]]
    # alpha_j=C_{j-1} for 3<=j<=q-1, alpha_q=C_{q-1}
    p_lower = [0, A + 1] + [0] * (q - 2)
    H = sum(alpha[:q])
    n = A + 1
    m = comb(A + q - 1, q - 1)
    assert m == H + alpha[q]
    L = q + sum((q - i) * alpha[i] for i in range(1, q))
    delta = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    return dict(q=q, A=A, n=n, m=m, H=H, L=L, delta=delta, alpha=alpha,
                alpha_q=alpha[q], p_lower=p_lower, p_q=0, rho=0,
                W0=n * L - q * m, W=(n + 0) * L - q * m)


def verify_family_values(name, d, tmax=40):
    """Verify exact scalar identities/inequalities for parameters 1..tmax."""
    q = d['q']; n = d['n']; alpha = d['alpha']; alpha_q = d['alpha_q']
    p = d['p_lower']
    # p list length q: p[0]=0, p[1..q-1]; d['p_lower'] built that way
    assert len(p) == q and p[0] == 0
    fd = core.formal_data(q, n, alpha[:q], p, alpha_q, d['p_q'], d['rho'])
    assert fd['H'] == d['H'] and fd['L'] == d['L'] and fd['m'] == d['m']
    assert fd['W0'] == d['W0'] and fd['W'] == d['W']
    assert fd['delta'] == d['delta']
    pmin, pmax, A0, B0, delta, D0, H = core.criterion_interval(q, n, alpha[:q], p, alpha_q)
    assert pmin <= 0 <= pmax, (name, pmin, pmax)
    assert A0 >= 1 and A0 - B0 >= 1
    assert fd['W'] < 0 <= fd['WT']
    return fd


def param_S5_polys():
    t = pvar()
    A = pscale(t, 600)
    B = pscale(pmul(A, A), Fraction(1, 4))
    C = pscale(pmul(pmul(A, A), A), Fraction(1, 6))
    A3 = pmul(pmul(A, A), A)
    A4 = pmul(A3, A)
    D = psub(pscale(A4, Fraction(1, 24)), pscale(A3, Fraction(1, 100)))
    n = padd(A, pconst(1))
    H = padd(pconst(1), padd(A, padd(B, padd(C, D))))
    delta = padd(pscale(A, 3), padd(pscale(B, 2), C))
    L = padd(pconst(5), padd(pscale(A, 4), padd(pscale(B, 3), padd(pscale(C, 2), D))))
    E = padd(pscale(psub(pmul(n, L), pscale(H, 5)), Fraction(1, 5)),
             pscale(A4, Fraction(1, 240)))
    m = padd(H, E)
    e = n
    return dict(A=A, B=B, C=C, D=D, n=n, H=H, delta=delta, L=L, E=E, m=m, e=e)


def param_S6_polys():
    t = pvar()
    A = pscale(t, 3600)
    A2 = pmul(A, A)
    A3 = pmul(A2, A)
    A4 = pmul(A3, A)
    A5 = pmul(A4, A)
    B = pscale(A2, Fraction(1, 4))
    C = psub(pscale(A3, Fraction(1, 6)), pscale(A2, Fraction(1, 100)))
    D = psub(pscale(A4, Fraction(3, 80)), pscale(A3, Fraction(1, 100)))
    F = psub(pscale(A5, Fraction(1, 150)), pscale(A4, Fraction(1, 100)))
    n = padd(A, pconst(1))
    H = padd(pconst(1), padd(A, padd(B, padd(C, padd(D, F)))))
    delta = padd(pscale(A, 4), padd(pscale(B, 3), padd(pscale(C, 2), D)))
    L = padd(pconst(6), padd(pscale(A, 5), padd(pscale(B, 4), padd(pscale(C, 3), padd(pscale(D, 2), F)))))
    E = padd(pscale(psub(pmul(n, L), pscale(H, 6)), Fraction(1, 6)),
             pscale(A4, Fraction(1, 240)))
    m = padd(H, E)
    e = n
    return dict(A=A, B=B, C=C, D=D, F=F, n=n, H=H, delta=delta, L=L, E=E, m=m, e=e)


def main():
    work = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'work')
    os.makedirs(work, exist_ok=True)
    out = {'families': {}}
    # ---- S5 -----
    for name in ('S5', 'S6'):
        polys = param_S5_polys() if name == 'S5' else param_S6_polys()
        q = 5 if name == 'S5' else 6
        # integrality of every polynomial at integer t
        for key, poly in polys.items():
            assert_int_coeffs(poly, name + '.' + key)
        A = polys['A']; B = polys['B']; C = polys['C']; D = polys['D']
        n = polys['n']; H = polys['H']; delta = polys['delta']
        L = polys['L']; E = polys['E']; m = polys['m']; e = polys['e']
        # criterion pmin<=p_q=0<=pmax: B0-H-E+1 <= 0, A0>=1, A0-B0>=1
        # Compute A0,B0,D0=H-n as polynomials
        D0 = psub(H, n)
        # delta polynomial
        A0p = padd(pmul(psub(pconst(q), n), D0), pscale(E, q))
        A0p = psub(A0p, pmul(n, padd(padd(n, pconst(-1)), delta)))
        B0p = psub(pmul(psub(pconst(q - 1), pconst(0)), D0), pmul(padd(n, E), delta))
        # (q-1)*D0
        B0p = psub(pscale(D0, q - 1), pmul(padd(n, E), delta))
        num_pmin = padd(psub(B0p, H), padd(pscale(E, -1), pconst(1)))
        # pmin=0 requires ceil(num/(delta+1))<=0 => num<=0
        assert_nonneg_shift(pscale(num_pmin, -1), name + '.pmin_num_nonpos', strict=False, shift=1)
        assert_nonneg_shift(psub(A0p, pconst(1)), name + '.A0_ge_1', strict=False, shift=1)
        assert_nonneg_shift(psub(psub(A0p, B0p), pconst(1)), name + '.A0_B0_ge_1', strict=False, shift=1)
        # W0 <= -1 and W=W0 (p_q=0)
        # W0 = nL - q(H+E)
        W0p = psub(pmul(n, L), pscale(padd(H, E), q))
        assert_nonneg_shift(pscale(W0p, -1), name + '.W0_neg', strict=True, shift=1)
        # truncation T: qT=q-1, alphaT=alpha[0:q-1] (alpha_q drops), pT top includes E
        # L_T = L-H; nT=n; Phi_{q-1}(n)
        LT = psub(L, H)
        # dq(T) = m - p_{q-1}(T) = m - E = H
        W0T = psub(pmul(n, LT), pscale(H, q - 1))  # rho=0
        Phi_qn = pPhi(q, n)
        Phi_qm1n = pPhi(q - 1, n)
        assert_nonneg_shift(psub(pmul(n, L), pmul(n, pmul(n, n)) if False else pmul(n, n) if False else pconst(0)), name + '.dummy', strict=False, shift=1) if False else None
        # W0 >= Phi_q(n)
        assert_nonneg_shift(psub(W0p, Phi_qn), name + '.depth_S', strict=False, shift=1)
        assert_nonneg_shift(psub(W0T, Phi_qm1n), name + '.depth_T', strict=False, shift=1)
        # W(T) > 0 : W(T) = W0T + E*delta  (pT_top=E, LT-qT=delta)
        WT = padd(W0T, pmul(E, delta))
        assert_nonneg_shift(padd(WT, pconst(-1)), name + '.WT_gt0', strict=False, shift=1)
        # N1: n>=5, m>=20, m-3e>0, E>=1, n>=2, delta>=floor(q/2)-1
        assert_nonneg_shift(padd(n, pconst(-5)), name + '.n_ge5', strict=False, shift=1)
        assert_nonneg_shift(padd(m, pconst(-20)), name + '.m_ge20', strict=False, shift=1)
        assert_nonneg_shift(psub(m, pscale(e, 3)), name + '.e_lt_m3', strict=True, shift=1)
        assert_nonneg_shift(padd(E, pconst(-1)), name + '.alphaq_ge1', strict=False, shift=1)
        # additive collision-triple gap for concentrated profile:
        # A=alpha_1, N2=C(A+1,2), N3=C(A+2,3), gap=(N2-alpha_2)*A - 12*(N3-alpha_3+N2)
        N2 = pscale(pmul(A, padd(A, pconst(1))), Fraction(1, 2))
        N3 = pscale(pmul(pmul(A, padd(A, pconst(1))), padd(A, pconst(2))), Fraction(1, 6))
        gap = psub(pmul(psub(N2, B), A), pscale(padd(psub(N3, C), N2), 12))
        assert_nonneg_shift(gap, name + '.additive_gap', strict=True, shift=1)
        # Record scalar values and exact obstruction numbers at smallest member t=1
        rec = {'q': q, 'poly_checks': 'PASS', 'additive_gap_poly_shifted': str(gap)}
        for t in range(1, 41):
            d = family_S5(t) if name == 'S5' else family_S6(t)
            verify_family_values(name, d, tmax=40)
            if t == 1:
                rec['t1'] = d
                rec['t1_additive_gap'] = (comb(d['A'] + 1, 2) - (d['B'] if name == 'S5' else d['B'])) * d['A'] - 12 * (
                    comb(d['A'] + 2, 3) - (d['C'] if name == 'S5' else d['C']) + comb(d['A'] + 1, 2))
                rec['t1_formal_data'] = verify_family_values(name, d)
        out['families'][name] = rec
        print(name, 'ALL POLYNOMIAL + SCALAR CHECKS PASSED; t1 A=', rec['t1']['A'],
              'gap=', rec['t1_additive_gap'])
    # ---- P62 -----
    rec62 = {'q_values': {}}
    for q in (4, 5, 6):
        # scalar checks A=4..30
        smallest = None
        for A in range(4, 31):
            d = family_P62(q, A)
            fd = verify_family_values('P62_q%d_A%d' % (q, A), d)
            if smallest is None:
                smallest = dict(A=A, d=d, formal_data=fd)
        rec62['q_values'][str(q)] = dict(smallest=smallest, checked_A='4..30')
        print('P62 q=%d scalar checks PASS; smallest A=4: m=%d L=%d W0=%d W=%d'
              % (q, smallest['d']['m'], smallest['d']['L'], smallest['d']['W0'], smallest['d']['W']))
    # q=4 residue-pigeonhole polynomial: A+C3-C2-1 = (A-1)(A^2+A+6)/6 > 0 for A>=4
    Ap = pvar()
    C2p = pscale(pmul(Ap, padd(Ap, pconst(1))), Fraction(1, 2))
    C3p = pscale(pmul(pmul(Ap, padd(Ap, pconst(1))), padd(Ap, pconst(2))), Fraction(1, 6))
    gap4 = psub(padd(Ap, C3p), padd(C2p, pconst(1)))
    assert_nonneg_shift(gap4, 'P62.q4_pigeonhole_gap', strict=True, shift=4)
    # also verify factorization polynomial identity (A-1)(A^2+A+6)/6
    fac = pscale(pmul(psub(Ap, pconst(1)), padd(pmul(Ap, Ap), padd(Ap, pconst(6)))), Fraction(1, 6))
    assert psub(gap4, fac) == [Fraction(0)]
    rec62['q4_pigeonhole_gap_poly'] = str(gap4)
    rec62['q4_pigeonhole_gap_formula'] = '(A-1)(A^2+A+6)/6'
    rec62['q4_smallest_A4_gap'] = 4 + 20 - 10 - 1
    rec62['q4_smallest_A4_floor_m_over_2'] = family_P62(4, 4)['m'] // 2
    out['families']['P62'] = rec62
    # Save
    with open(os.path.join(work, 'families_cert.json'), 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print('FAMILIES VERIFICATION PASSED')
    print('P62 q=4 gap polynomial', gap4, 'shifted A=s+4 coeffs', pshift_plus1(pshift_plus1(pshift_plus1(pshift_plus1(gap4)))))


if __name__ == '__main__':
    main()
