#!/usr/bin/env python3
"""Exact integer verifier for member m1 (swarm smxy9deys, direction d2):
the numerical-duplication downset inequality (conjecture conj_m6_downset_inequality).

All arithmetic is exact Python integer arithmetic; no floating point occurs.

Checks performed:
  A. exact identities / structural lemmas on every tested pair (S,E):
       s := delta - (e-r+1) >= 0,
       slack := 2r*l + 2(e+r-1)*alpha + 2W - (e+r)*delta,
       F(e,r) := e^2 - e - r^2 + 3r = 2 + (e+r-2)(e-r+1),
       slack - F = 2[(e+r-1)*eta - g - 1] + (e+r-2)*s,
       slack = 2W + 2r*eta + 2(e-1)*alpha - (e-r)*delta,
       G-margin := (e+r)(l+eta) - 2c >= 0  (implies slack >= 0 since alpha >= 0),
       H-margin := (e+1)(l+eta) - 2c >= 0 when e < m and r < e.
  B. exhaustive Kunz boxes m<=6, k_i<=3 and exact lambda enumeration;
  C. deterministic random semigroups/ideals m<=30;
  D. principal-ideal exact formulas (r=1): delta=alpha=b, eta=l;
  E. counterexample to the m6 report's stated r=1 proof (delta<=g, alpha=g);
  F. counterexample to the task-brief's e(T)=e+r claim for T={0} u E;
  G. exact algebra of the node implications (completion identity, profile/deficit).
"""
import json, random
from itertools import product
from math import gcd

# ---------------- Apéry / Kunz utilities ----------------
def semigroup_stats(w):
    m = len(w)
    M = max(w)
    f = M - m
    c = f + 1
    ell = sum((M - w[i]) // m for i in range(m))
    e = 1
    for i in range(1, m):
        minimal = True
        for j in range(1, m):
            if i == j: continue
            d = w[i] - w[j]
            if d > 0 and d >= w[(i - j) % m]:
                minimal = False; break
        if minimal: e += 1
    W = e * ell - c
    return dict(m=m, e=e, ell=ell, M=M, f=f, c=c, W=W, g=c-ell)

def valid_kunz(m, w):
    for i in range(1, m):
        for j in range(1, m):
            if w[i] + w[j] < w[(i + j) % m]:
                return False
    return True

def ideal_stats_c(w, lam):
    """lam_i >=0 (lam_0>=1); E = union_i (w_i+lam_i*m + m N) is an S-ideal iff
    c_i + w_j >= c_{(i+j) mod m}.  Returns None if not an ideal."""
    m = len(w)
    if lam[0] < 1 or any(x < 0 for x in lam):
        return None
    cvec = [w[i] + lam[i] * m for i in range(m)]
    for i in range(m):
        for j in range(1, m):
            if cvec[i] + w[j] < cvec[(i + j) % m]:
                return None
    st = semigroup_stats(w)
    M = st['M']; e = st['e']; ell = st['ell']; W = st['W']
    delta = sum(lam)
    Cmax = max(cvec)
    alpha = max(0, Cmax - M)
    r = 0
    for i in range(m):
        minimal = True
        for j in range(m):
            if i == j: continue
            d = cvec[i] - cvec[j]
            if d > 0 and d >= w[(i - j) % m]:
                minimal = False; break
        if minimal: r += 1
    eta = ell + alpha - delta
    slack = 2*r*ell + 2*(e+r-1)*alpha + 2*W - (e+r)*delta
    return dict(r=r, delta=delta, alpha=alpha, eta=eta, slack=slack, Cmax=Cmax,
                cvec=cvec, e=e, ell=ell, W=W, M=M, c=st['c'], g=st['g'], m=m)

def F(e, r):
    return e*e - e - r*r + 3*r

def gens_from_w(w):
    m = len(w)
    P = [m]
    for i in range(1, m):
        minimal = True
        for j in range(1, m):
            if i == j: continue
            d = w[i] - w[j]
            if d > 0 and d >= w[(i - j) % m]:
                minimal = False; break
        if minimal: P.append(w[i])
    return sorted(P)

def ideal_from_gens_w(w, B):
    """E = B + S; returns lambda vector and boundary vector cvec."""
    m = len(w)
    cvec = [None] * m
    for b in B:
        rb = b % m
        for i in range(m):
            val = b + w[(i - rb) % m]
            if cvec[i] is None or val < cvec[i]:
                cvec[i] = val
    lam = [(cvec[i] - w[i]) // m for i in range(m)]
    return lam, cvec

def w_from_gens(gens, B_bound=None):
    gens = sorted(set(gens))
    m = gens[0]
    mx = max(gens)
    B = B_bound or ((m + 1) * (mx + 1) + 20 * m + 100)
    inS = [False] * (B + 1)
    inS[0] = True
    for x in range(1, B + 1):
        for g in gens:
            if x >= g and inS[x - g]:
                inS[x] = True; break
    w = []
    for r in range(m):
        x = r
        while x <= B and not inS[x]:
            x += m
        if x > B:
            return None, None
        w.append(x)
    return w, inS

def enum_w(m, Kmax):
    for ks in product(range(1, Kmax + 1), repeat=m - 1):
        w = [0] + [i + m * ks[i - 1] for i in range(1, m)]
        if valid_kunz(m, w):
            yield w

# ---------------- checks ----------------
def check_pair(st, rst, counters):
    e = st['e']; r = rst['r']; ell = st['ell']; c = st['c']; g = st['g']; W = st['W']
    delta = rst['delta']; alpha = rst['alpha']; eta = rst['eta']; slack = rst['slack']
    # structural s >= 0
    s = delta - (e - r + 1)
    assert s >= 0, ("s<0", st, rst, s)
    # exact identities (satisfied for every tested pair, r<e or not)
    lhs = slack - F(e, r)
    rhs = 2 * ((e + r - 1) * eta - g - 1) + (e + r - 2) * s
    assert lhs == rhs, ("identity", lhs, rhs)
    assert slack == 2*W + 2*r*eta + 2*(e-1)*alpha - (e-r)*delta
    # G and slack
    Gm = (e + r) * (ell + eta) - 2 * c
    assert Gm >= 0, ("Gfail", st, rst, Gm)
    assert slack >= 0, ("slackfail", st, rst)
    counters['pairs'] += 1
    if r < e:
        counters['r_lt_e'] += 1
        assert slack >= F(e, r), ("Ffail", st, rst)
        assert slack >= 4 * (e - 1), ("4(e-1) fail", st, rst)
        if e < st['m']:
            Hm = (e + 1) * (ell + eta) - 2 * c
            assert Hm >= 0, ("Hfail", st, rst, Hm)
            counters['H_checked'] += 1
        if slack == F(e, r):
            counters['F_equality'] += 1
        for key,val in (('min_slack_rlt', slack), ('min_slack_minus_F_rlt', slack-F(e,r)), ('min_G_rlt', Gm)):
            if counters.get(key) is None or val < counters[key]:
                counters[key] = val
    return Gm

def exhaustive_box(mmax=6, Kmax=3, gap=5):
    counters = dict(pairs=0, r_lt_e=0, H_checked=0, F_equality=0,
                    semigroups=0, ideals=0, min_slack=None, min_G=None,
                    min_slack_rlt=None, min_slack_minus_F_rlt=None, min_G_rlt=None)
    for m in range(2, mmax + 1):
        for w in enum_w(m, Kmax):
            counters['semigroups'] += 1
            st = semigroup_stats(w)
            assert st['W'] >= 0
            M = st['M']
            uppers = [(M + gap - w[i]) // m for i in range(m)]
            if uppers[0] < 1:
                uppers[0] = 1
            ranges = [range(1 if i == 0 else 0, uppers[i] + 1) for i in range(m)]
            for lam in product(*ranges):
                rst = ideal_stats_c(w, lam)
                if rst is None: continue
                counters['ideals'] += 1
                Gm = check_pair(st, rst, counters)
                if counters['min_slack'] is None or rst['slack'] < counters['min_slack']:
                    counters['min_slack'] = rst['slack']
                if counters['min_G'] is None or Gm < counters['min_G']:
                    counters['min_G'] = Gm
    return counters

def random_checks(seed=20261222, trials=400):
    rng = random.Random(seed)
    counters = dict(pairs=0, r_lt_e=0, H_checked=0, F_equality=0, trials=0)
    for _ in range(trials):
        m = rng.randint(3, 30)
        ng = rng.randint(1, min(4, m - 1))
        gens = {m}
        span = rng.choice([m, 2*m, 3*m, 5*m])
        for _ in range(ng):
            gens.add(rng.randint(m + 1, m + span))
        g = 0
        for x in gens: g = gcd(g, x)
        while g != 1:
            gens.add(rng.randint(m + 1, 5*m))
            g = 0
            for x in gens: g = gcd(g, x)
        w, inS = w_from_gens(gens)
        if w is None: continue
        st = semigroup_stats(w)
        P = gens_from_w(w)
        if len(P) != st['e']: continue
        counters['trials'] += 1
        tests = []
        if len(P) <= 8:
            for mask in range(1, 1 << len(P)):
                if mask == (1 << len(P)) - 1: continue
                tests.append([P[i] for i in range(len(P)) if (mask >> i) & 1])
        f = st['c'] - 1
        cand = [x for x in range(1, f + 12) if x % m == 0 or x >= w[x % m]]
        for _ in range(3):
            if cand:
                r = rng.randint(1, min(max(1, st['e'] - 1), len(cand), 4))
                tests.append(rng.sample(cand, r))
        for B in tests:
            lam, _ = ideal_from_gens_w(w, B)
            rst = ideal_stats_c(w, lam)
            if rst is None: continue
            check_pair(st, rst, counters)
    return counters

def principal_checks():
    """r=1 principal ideals E=b+S have delta=alpha=b, eta=ell; slack=2l+(e-1)b+2W."""
    cnt = 0
    for m in range(2, 7):
        for w in enum_w(m, 3):
            st = semigroup_stats(w); ell = st['ell']; e = st['e']; W = st['W']
            P = gens_from_w(w)
            # use every primitive generator <= 3*m and the multiplicity as b
            bs = sorted(set(P + [m] + [w[i] for i in range(1, m)]))
            for b in bs:
                lam, _ = ideal_from_gens_w(w, [b])
                rst = ideal_stats_c(w, lam)
                assert rst is not None
                assert rst['r'] == 1
                assert rst['delta'] == b and rst['alpha'] == b and rst['eta'] == ell
                assert rst['slack'] == 2*ell + (e - 1)*b + 2*W
                cnt += 1
    return cnt


def e_eq_m_formula_checks():
    """For e=m, verify W = m(ell-K)+(m-1-i*) >= 0 (Apéry formula)."""
    cnt = 0
    for m in range(2, 7):
        for w in enum_w(m, 4):
            st = semigroup_stats(w)
            if st['e'] != m:
                continue
            i = max(range(m), key=lambda j: w[j])
            K = (w[i] - i) // m
            assert st['M'] == w[i]
            assert st['ell'] == m * K - st['g'] - (m - 1 - i)
            Wcalc = m * (st['ell'] - K) + (m - 1 - i)
            assert st['W'] == Wcalc and Wcalc >= 0 and st['ell'] >= K
            cnt += 1
    return cnt

def special_counterexamples():
    out = {}
    # (1) m6 report r=1 proof claim delta<=g, alpha=g is false
    w = [0, 6, 7, 8, 14]  # S = <5,6,7,8>
    st = semigroup_stats(w)
    lam, _ = ideal_from_gens_w(w, [6])  # E = 6+S
    rst = ideal_stats_c(w, lam)
    assert st['g'] == 5 and rst['delta'] == 6 and rst['alpha'] == 6
    assert rst['slack'] == 48 and rst['eta'] == st['ell'] == 5
    out['m6_r1_claim_counterexample'] = dict(
        S=[5,6,7,8], b=6, g=st['g'], delta=rst['delta'], alpha=rst['alpha'],
        ell=st['ell'], eta=rst['eta'], slack=rst['slack'])
    # (2) e(T)=e+r is false for T={0} u E
    # S=<3,4>, E=4+S, r=1: m=3,w=[0,4,5]; lambda for b=4
    w = [0, 4, 8]  # S = <3,4>
    st = semigroup_stats(w)
    lam, _ = ideal_from_gens_w(w, [4])
    rst = ideal_stats_c(w, lam)
    assert st['e'] == 2 and rst['r'] == 1
    # T = {0} u E has Apéry w.r.t. m_T=4; compute e(T) by direct enumeration
    mT = 4
    # T membership: 0, or x in E iff x>=c_i in residue i mod 3 (and >=w_i)
    cvec = rst['cvec']
    def inT(x):
        if x == 0: return True
        if x % 3 < len(w) and x >= w[x % 3] and x >= cvec[x % 3]:
            return True
        return False
    # compute Apéry of T wrt mT=4 (T contains 4? E contains4 yes)
    B = 200
    inTset = [inT(x) for x in range(B+1)]
    wT = []
    for r in range(mT):
        x = r
        while x <= B and not inTset[x]: x += mT
        assert x <= B
        wT.append(x)
    # minimal generators of T
    PT = []
    for x in range(1, 60):
        if not inT(x): continue
        dec = False
        for p in PT:
            if x - p >= 0 and inT(x - p):
                dec = True; break
        if not dec: PT.append(x)
    eT = len(PT)
    assert eT == 4 and st['e'] + rst['r'] == 3
    out['eT_claim_counterexample'] = dict(S=[3,4], b=4, eT=eT, e_plus_r=st['e']+rst['r'],
                                          c=st['c'], alpha=rst['alpha'], cT=st['c']+rst['alpha'],
                                          ell=st['ell'], ell_E=st['ell']+rst['alpha']-rst['delta'])
    return out

def implication_algebra_checks():
    """Exact identities underlying the node implications (for random semigroups)."""
    rng = random.Random(777)
    cnt = 0
    for _ in range(300):
        m = rng.randint(2, 10)
        while True:
            ks = [rng.randint(1, 4) for _ in range(m - 1)]
            w = [0] + [i + m * ks[i - 1] for i in range(1, m)]
            if valid_kunz(m, w): break
        st = semigroup_stats(w)
        c, ell, W = st['c'], st['ell'], st['W']
        q = (c + m - 1) // m
        if q < 2:
            continue
        rho = q * m - c
        # Criterion (C) with D_prof = m-e check on identities is done elsewhere;
        # verify completion identity q*W = |L|*W0 - (|L|-q)*(n|L|-c) needs n,W0,pq
        # compute Apéry-based n (primitive below c), p_q, alpha_q from w
        P = gens_from_w(w)
        rho_q = rho
        X = w
        alpha = [0] * (q + 1)
        for i in range(m):
            j = (w[i] + rho) // m
            if j <= q - 1: alpha[j] += 1
            elif j == q:
                if w[i] not in set(P): alpha[q] += 1
        pq = sum(1 for p in P if c <= p < c + m)
        n = len(P) - pq
        dq = sum(alpha)
        W0 = n * ell - q * dq + rho
        # q W = |L| W0 - (|L|-q)(n|L|-c)
        lhs = q * W
        rhs = ell * W0 - (ell - q) * (n * ell - c)
        assert lhs == rhs, (lhs, rhs)
        # W = W0 + pq(ell-q)
        assert W == W0 + pq * (ell - q)
        # deficit identity via Kunz k_i=(w_i-i)/m, s=#decomposable nonzero Apery
        k = [0] + [(w[i] - i) // m for i in range(1, m)]
        Dq = sum(q - k[i] for i in range(1, m))
        assert Dq == ell - q + rho
        # count decomposable nonzero Apéry elements
        ws = set(w[1:])
        sdec = 0
        for i in range(1, m):
            if any((w[i] - w[j]) in ws for j in range(1, m) if j != i):
                # decomposable means w_i = w_a + w_b + tm? use criterion below instead
                pass
        # exact decomposition: w_i in (X\0)+(X\0)+mN iff exists a,b in 1..m-1
        # with w_i >= w_a+w_b and (w_i-w_a-w_b)%m==0 (always residues match)
        for i in range(1, m):
            dec = False
            for a in range(1, m):
                for b in range(1, m):
                    if w[a] + w[b] <= w[i] and (a + b - i) % m == 0:
                        # w_a+w_b ∈ S with residue i; <=w_i => equals w_i (since <w_i impossible)
                        if w[a] + w[b] == w[i]:
                            dec = True; break
                if dec: break
            if dec: sdec += 1
        e_aper = m - sdec
        assert e_aper == st['e']
        assert W == e_aper * Dq - sdec * q - (e_aper - 1) * rho
        cnt += 1
    return cnt

def main():
    print("m1 verify_m6.py -- exact integer checks for conj_m6_downset_inequality")
    ex = exhaustive_box(6, 3, 5)
    print("EXHAUSTIVE BOX m<=6, k_i<=3, lambda gap<=5:")
    print(json.dumps(ex, sort_keys=True))
    rd = random_checks()
    print("RANDOM m<=30:")
    print(json.dumps(rd, sort_keys=True))
    pc = principal_checks()
    print("PRINCIPAL FORMULA CHECKS:", pc)
    em = e_eq_m_formula_checks()
    print("e=m W-formula CHECKS:", em)
    sp = special_counterexamples()
    print("SPECIAL COUNTEREXAMPLES:", json.dumps(sp, sort_keys=True))
    ic = implication_algebra_checks()
    print("IMPLICATION / DEFICIT / COMPLETION IDENTITY CHECKS:", ic)
    assert ex['pairs'] > 10000 and rd['pairs'] > 1000
    print("ALL M1 VERIFY_M6 CHECKS PASSED")

if __name__ == '__main__':
    main()
