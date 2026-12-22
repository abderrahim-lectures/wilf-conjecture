#!/usr/bin/env python3
"""Exact verifier for member m1 (swarm smxyihfw5, direction d8).

Node 3 for almost symmetric numerical semigroups:
for every proper nonempty S-ideal E=B+S with r minimal generators,
D0=S\\E, delta=|D0|, alpha=max(0,max D0-F), eta=ell+alpha-delta,
slack = 2*r*ell + 2*(e+r-1)*alpha + 2*W(S) - (e+r)*delta
      = (e+r-4)*ell + (e+r-2)*alpha + (e+r)*eta - 2*(t-1)   (almost symmetric).

The script also checks the sharper G inequality
G_margin = (e+r)*(ell+eta) - 2*c = (e+r-4)*ell + (e+r)*eta - 2*(t-1) >= 0
and the exact equality classifications on the checked boxes, the type-W bound
W >= t-1 for almost symmetric q>=2,t>=3, and the equality families.

ALL arithmetic in assertions is exact Python integer arithmetic; no floats.
Run from this directory:
    python3 verify_as_node3.py
It writes certificate_as_node3.json and prints ALL AS NODE3 CHECKS PASSED.
"""
import json, os, time

HERE = os.path.dirname(os.path.abspath(__file__))

# ----------------------------------------------------------------------
# Kunz enumeration and exact invariants
# ----------------------------------------------------------------------
def gen_kunz(m, qmax):
    """Yield all valid Kunz vectors (k_1,...,k_{m-1}) with 1<=k_i<=qmax."""
    def dfs(k):
        L = len(k)
        if L == m - 1:
            yield tuple(k)
            return
        r = L + 1
        for v in range(1, qmax + 1):
            k.append(v)
            ok = True
            for i in range(1, r):
                j = r - i
                if 1 <= j <= r - 1 and k[i-1] + k[j-1] < k[r-1]:
                    ok = False
                    break
            if ok:
                for s2 in range(1, r + 1):
                    t = r + s2
                    if t >= m:
                        t -= m
                        if 1 <= t <= r and k[r-1] + k[s2-1] + 1 < k[t-1]:
                            ok = False
                            break
            if ok:
                yield from dfs(k)
            k.pop()
    yield from dfs([])

def analyze(k, m):
    """Exact invariants of the numerical semigroup with Kunz vector k, multiplicity m."""
    q = max(k)
    w = [0] + [r + m * k[r-1] for r in range(1, m)]
    maxw = max(w)
    rstar = maxw % m
    rho = (m - 1 - rstar) % m
    c = maxw - m + 1
    assert c == q * m - rho
    F = c - 1
    g = sum(k)
    ell = c - g
    # decomposition of nonzero Apery elements
    pairs_by_r = {r: [] for r in range(1, m)}
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            carry = (i + j) // m
            pairs_by_r[t].append((i, j, carry))
    dec = [False] * m
    for r in range(1, m):
        kr = k[r-1]
        dec[r] = any(k[i-1] + k[j-1] + carry == kr
                     for (i, j, carry) in pairs_by_r[r])
    prim = [r for r in range(1, m) if not dec[r]]
    e = 1 + len(prim)
    s = m - e
    assert s == sum(dec)
    lvl = [(w[r] + rho) // m for r in range(m)]
    assert lvl[0] == 0 and max(lvl) == q
    alpha = [0] * (q + 1)
    for j in range(q):
        alpha[j] = sum(1 for r in range(m) if lvl[r] == j)
    alpha[q] = sum(1 for r in range(1, m) if dec[r] and lvl[r] == q)
    assert alpha[0] == 1
    p = [0] * (q + 1)
    lvl_m = (m + rho) // m
    assert lvl_m == 1
    p[lvl_m] += 1
    for r in prim:
        p[lvl[r]] += 1
    p_q = p[q]
    n = sum(p[:q])
    assert e == n + p_q
    Sigma = sum(alpha[1:q])
    Dprof = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    assert ell == q + Sigma + Dprof
    Dq = sum(q - x for x in k)
    assert Dq == ell - q + rho
    W = e * ell - c
    assert W == e * Dq - s * q - (e - 1) * rho
    # pseudo-Frobenius numbers and type
    PF = []
    for r in range(1, m):
        kr = k[r-1]
        ok = True
        for j in range(1, m):
            t = (r + j) % m
            if t == 0:
                continue
            carry = (r + j) // m
            if kr + k[j-1] - 1 + carry < k[t-1]:
                ok = False
                break
        if ok:
            PF.append(w[r] - m)
    assert F in PF
    t = len(PF)
    assert t <= m - 1
    almost = (2 * g == F + t)
    if almost and q >= 2:
        assert c == 2 * ell + t - 1
        assert W == (e - 2) * ell - (t - 1)
    return dict(m=m, k=k, q=q, rho=rho, c=c, F=F, g=g, ell=ell, w=w,
                dec=dec, prim=prim, e=e, s=s, lvl=lvl, alpha=alpha,
                p=p, p_q=p_q, n=n, Sigma=Sigma, Dprof=Dprof, Dq=Dq,
                W=W, PF=PF, t=t, almost=almost)

# ----------------------------------------------------------------------
# Proper S-ideals via boundary vectors c_i = w_i + lambda_i*m
# ----------------------------------------------------------------------
def ideal_stats(an, lam):
    m = an['m']; w = an['w']; M = max(w); c = an['c']; F = an['F']
    e = an['e']; ell = an['ell']; W = an['W']; t = an['t']
    if lam[0] < 1 or any(x < 0 for x in lam):
        return None
    cvec = [w[i] + lam[i] * m for i in range(m)]
    for i in range(m):
        for j in range(1, m):
            if cvec[i] + w[j] < cvec[(i + j) % m]:
                return None
    delta = sum(lam)
    Cmax = max(cvec)
    alpha = max(0, Cmax - M)
    r = 0
    for i in range(m):
        minimal = True
        for j in range(m):
            if i == j:
                continue
            diff = cvec[i] - cvec[j]
            if diff > 0 and diff >= w[(i - j) % m]:
                minimal = False
                break
        if minimal:
            r += 1
    eta = ell + alpha - delta
    slack = 2 * r * ell + 2 * (e + r - 1) * alpha + 2 * W - (e + r) * delta
    G = (e + r) * (ell + eta) - 2 * c
    H = (e + 1) * (ell + eta) - 2 * c
    # exact almost-symmetric formula and identity slack = G + (e+r-2)*alpha
    if an['almost']:
        assert slack == (e + r - 4) * ell + (e + r - 2) * alpha + (e + r) * eta - 2 * (t - 1)
        assert G == (e + r - 4) * ell + (e + r) * eta - 2 * (t - 1)
        assert slack == G + (e + r - 2) * alpha
    return dict(r=r, delta=delta, alpha=alpha, eta=eta, slack=slack,
                G=G, H=H, cvec=cvec, lam=lam)

def gen_lambdas(an, gap):
    m = an['m']; w = an['w']; M = max(w)
    maxlam = [(M + gap - w[i]) // m for i in range(m)]
    if maxlam[0] < 1:
        return
    lam = [0] * m
    cvec = [0] * m
    def dfs(i):
        if i == m:
            yield tuple(lam)
            return
        lo = 1 if i == 0 else 0
        for v in range(lo, maxlam[i] + 1):
            lam[i] = v
            cvec[i] = w[i] + v * m
            ok = True
            # Check every S-ideal constraint c_a + w_b >= c_{(a+b) mod m}
            # whose source c_a and target c_t are both already assigned
            # (a <= i and t <= i).  Constraints with t > i are deferred
            # until t is assigned.  This is complete at i = m-1.
            for a in range(i + 1):
                for b in range(1, m):
                    t = (a + b) % m
                    if t <= i and cvec[a] + w[b] < cvec[t]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                yield from dfs(i + 1)
        lam[i] = 0
        cvec[i] = 0
    yield from dfs(0)

def is_tail_with_min(ist, c):
    """True iff the boundary vector is m consecutive integers starting at c (E=[c,infinity))."""
    cv = sorted(ist['cvec'])
    return cv[0] == c and all(cv[i+1] == cv[i] + 1 for i in range(len(cv)-1))

def is_any_tail(ist):
    cv = sorted(ist['cvec'])
    return all(cv[i+1] == cv[i] + 1 for i in range(len(cv)-1))


def generator_crosscheck():
    """Cross-check gen_lambdas against a brute-force full-closure enumeration."""
    from itertools import product
    def check(cond, msg):
        if not cond:
            raise AssertionError(msg)
    checked_semigroups = 0
    compared_lambdas = 0
    for m in range(2, 6):
        for k in gen_kunz(m, 4):
            an = analyze(k, m)
            w = an['w']; M = max(w); gap = 3
            maxlam = [(M + gap - w[i]) // m for i in range(m)]
            if maxlam[0] < 1:
                continue
            def closure(lam):
                if lam[0] < 1 or any(x < 0 for x in lam):
                    return False
                cv = [w[i] + lam[i] * m for i in range(m)]
                return all(cv[i] + w[j] >= cv[(i + j) % m]
                           for i in range(m) for j in range(1, m))
            brute = set()
            ranges = [range(0 if i > 0 else 1, maxlam[i] + 1) for i in range(m)]
            for lam in product(*ranges):
                if closure(lam):
                    brute.add(tuple(lam))
            gen = list(gen_lambdas(an, gap))
            check(all(closure(lam) for lam in gen), ('gen_lambdas invalid', m, k))
            check(set(gen) == brute, ('gen_lambdas mismatch', m, k, len(gen), len(brute)))
            checked_semigroups += 1
            compared_lambdas += len(brute)
    return dict(m_range=[2, 5], qmax=4, gap=3,
                semigroups_checked=checked_semigroups,
                valid_lambdas_compared=compared_lambdas, exact=True)

# ----------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------
def main():
    t0 = time.time()
    cert = {}
    def check(cond, msg):
        if not cond:
            raise AssertionError(msg)

    gx = generator_crosscheck()
    cert['gen_lambdas_crosscheck'] = gx
    print('gen_lambdas brute-force cross-check:', gx, flush=True)

    # -------- Box A: all semigroups m<=8, max(k)<=7 --------
    boxA = dict(m_range=[2, 8], qmax=7, rows=0, almost=0, almost_q_ge_2=0,
                almost_t1=0, almost_t2=0, almost_t_ge_3=0,
                node1_fail=0, type_bound_fail=0, W_bound_fail=0,
                min_type_margin=None, min_W_t_margin=None)
    for m in range(2, 9):
        for k in gen_kunz(m, 7):
            boxA['rows'] += 1
            an = analyze(k, m)
            if not an['almost']:
                continue
            boxA['almost'] += 1
            if an['q'] >= 2:
                boxA['almost_q_ge_2'] += 1
                if an['t'] == 1:
                    boxA['almost_t1'] += 1
                elif an['t'] == 2:
                    boxA['almost_t2'] += 1
                else:
                    boxA['almost_t_ge_3'] += 1
                # type bound t <= e-1+ell-q
                margin = (an['e'] - 1 + an['ell'] - an['q']) - an['t']
                if margin < 0:
                    boxA['type_bound_fail'] += 1
                if boxA['min_type_margin'] is None or margin < boxA['min_type_margin']:
                    boxA['min_type_margin'] = margin
                if an['t'] >= 3:
                    check(an['e'] >= 4, ('e>=4 for t>=3', m, k))
                    # W >= t-1 equivalently (e-2)ell >= 2(t-1)
                    wmargin = (an['e'] - 2) * an['ell'] - 2 * (an['t'] - 1)
                    pool = (an['e'] - 4) * (an['ell'] - an['q']) + (an['e'] - 2) * (an['q'] - 2)
                    check(wmargin == an['W'] - (an['t'] - 1), ('W-t+1 identity', m, k))
                    check(pool >= 0, ('pool', m, k, pool))
                    check(wmargin >= pool, ('W margin >= pool', m, k, wmargin, pool))
                    if wmargin < 0:
                        boxA['W_bound_fail'] += 1
                    if boxA['min_W_t_margin'] is None or wmargin < boxA['min_W_t_margin']:
                        boxA['min_W_t_margin'] = wmargin
            # all almost symmetric also satisfy node 1 (m4); just count failures
            if an['q'] >= 2 and an['e'] * an['Dq'] < an['s'] * an['q']:
                boxA['node1_fail'] += 1
    check(boxA['type_bound_fail'] == 0, ('type bound fail', boxA))
    check(boxA['W_bound_fail'] == 0, ('W bound fail', boxA))
    cert['box_A_semigroups'] = boxA
    print('Box A (all semigroups m<=8, q<=7):', boxA, flush=True)

    # -------- Box B: exhaustive proper S-ideals for almost symmetric S --------
    def run_ideal_box(mmax, qmax, gap):
        B = dict(m_range=[2, mmax], qmax=qmax, gap=gap,
                 semigroups_almost=0, ideals=0,
                 node3_fail=0, G_fail=0, min_slack=None, min_G=None,
                 slack_eq=0, G_eq=0, H_res_checked=0, min_H_res=None,
                 h_res_min_witness=None,
                 min_slack_t_ge_3_q_ge_2=None, min_G_t_ge_3_q_ge_2=None,
                 eq_slack_t_ge_3_q_ge_2=0, eq_G_t_ge_3_q_ge_2=0)
        for m in range(2, mmax + 1):
            for k in gen_kunz(m, qmax):
                an = analyze(k, m)
                if not an['almost']:
                    continue
                B['semigroups_almost'] += 1
                for lam in gen_lambdas(an, gap):
                    ist = ideal_stats(an, lam)
                    if ist is None:
                        continue
                    B['ideals'] += 1
                    sl = ist['slack']; G = ist['G']; r = ist['r']
                    if sl < 0:
                        B['node3_fail'] += 1
                    if G < 0:
                        B['G_fail'] += 1
                    if B['min_slack'] is None or sl < B['min_slack']:
                        B['min_slack'] = sl
                    if B['min_G'] is None or G < B['min_G']:
                        B['min_G'] = G
                    # equality classification for node 3
                    cond_sl_eq = is_tail_with_min(ist, an['c']) and (m == 2 or an['q'] == 1)
                    if sl == 0:
                        B['slack_eq'] += 1
                        check(cond_sl_eq, ('node3 equality condition', m, k, lam, ist, an['t'], an['q']))
                    if cond_sl_eq:
                        check(sl == 0, ('node3 equality converse', m, k, lam, ist))
                    # equality classification for G
                    cond_G_eq = is_any_tail(ist) and (m == 2 or an['q'] == 1)
                    if G == 0:
                        B['G_eq'] += 1
                        check(cond_G_eq, ('G equality condition', m, k, lam, ist, an['t'], an['q']))
                    if cond_G_eq:
                        check(G == 0, ('G equality converse', m, k, lam, ist))
                    if an['e'] < m and r < an['e']:
                        B['H_res_checked'] += 1
                        if B['min_H_res'] is None or ist['H'] < B['min_H_res']:
                            B['min_H_res'] = ist['H']
                            B['h_res_min_witness'] = dict(m=m, k=list(k), lam=list(lam),
                                                         t=an['t'], q=an['q'], e=an['e'],
                                                         ell=an['ell'], r=r, H=ist['H'])
                    if an['t'] >= 3 and an['q'] >= 2:
                        if B['min_slack_t_ge_3_q_ge_2'] is None or sl < B['min_slack_t_ge_3_q_ge_2']:
                            B['min_slack_t_ge_3_q_ge_2'] = sl
                        if B['min_G_t_ge_3_q_ge_2'] is None or G < B['min_G_t_ge_3_q_ge_2']:
                            B['min_G_t_ge_3_q_ge_2'] = G
                        if sl == 0:
                            B['eq_slack_t_ge_3_q_ge_2'] += 1
                        if G == 0:
                            B['eq_G_t_ge_3_q_ge_2'] += 1
        check(B['node3_fail'] == 0, ('node3 fail', B))
        check(B['G_fail'] == 0, ('G fail', B))
        check(B['eq_slack_t_ge_3_q_ge_2'] == 0, ('slack eq in t>=3 q>=2', B))
        check(B['eq_G_t_ge_3_q_ge_2'] == 0, ('G eq in t>=3 q>=2', B))
        return B

    B1 = run_ideal_box(8, 4, 4)
    cert['box_B1_ideals'] = B1
    print('Box B1 (almost symmetric ideals m<=8,q<=4,gap<=4):', B1, flush=True)

    B2 = run_ideal_box(7, 6, 5)
    cert['box_B2_ideals'] = B2
    print('Box B2 (almost symmetric ideals m<=7,q<=6,gap<=5):', B2, flush=True)

    # -------- Witness families / sharp equality --------
    # (i) q=1 family S={0} u [m,inf), E=[m,inf) = [c,inf): slack=0, G=0
    wits = []
    for m in range(3, 41):
        k = (1,) * (m - 1)
        an = analyze(k, m)
        check(an['almost'] and an['q'] == 1 and an['e'] == m and an['ell'] == 1
              and an['t'] == m - 1 and an['W'] == 0, ('q1 semigroup', m, k))
        lam = (1,) + (0,) * (m - 1)
        ist = ideal_stats(an, lam)
        check(ist is not None, ('q1 ideal', m))
        check(ist['r'] == m and ist['delta'] == 1 and ist['alpha'] == 0 and ist['eta'] == 0,
              ('q1 ideal invariants', m, ist))
        check(ist['slack'] == 0 and ist['G'] == 0, ('q1 equality', m, ist))
        # non-minimal tail E=[m+1,inf): G=0 but slack>0
        lam2 = (2,) + (0,) * (m - 1)  # boundary: cvec = [2m, m+1,...,2m-1] sorted [m+1,2m]
        ist2 = ideal_stats(an, lam2)
        if ist2 is not None:
            check(ist2['G'] == 0 and ist2['slack'] > 0, ('q1 nonmin tail', m, ist2))
        wits.append((m, an['t'], ist['r'], ist['slack'], ist['G']))
    cert['q1_family'] = dict(m_range=[3, 40], count=len(wits), all_slack_zero=True, sample=wits[:3])

    # (ii) m=2 family S=<2,b>, b odd, E=[c,inf): slack=0, G=0
    m2rows = []
    for b in range(3, 42, 2):
        m = 2
        k = ((b - 1) // 2,)  # w_1 = 1+2*k_1 = b
        an = analyze(k, m)
        check(an['almost'] and an['e'] == 2 and an['t'] == 1, ('m2 semigroup', b, an))
        c = an['c']
        check(c == b - 1, ('m2 conductor', b, c))
        lam = ((c - 0) // 2, (b - an['w'][1]) // 2)  # cvec = [c,b]
        ist = ideal_stats(an, lam)
        check(ist is not None, ('m2 ideal', b))
        check(ist['r'] == 2 and ist['alpha'] == 0 and ist['eta'] == 0, ('m2 invariants', b, ist))
        check(ist['slack'] == 0 and ist['G'] == 0, ('m2 equality', b, ist))
        # tail E=[b,inf) at b>=c may also have G=0 (for b'=b here c+1)
        lam2 = ((b - 1) // 2, 1)  # cvec = [b-1, b+2]? not tail; skip arbitrary tail
        m2rows.append((b, an['q'], c, ist['r'], ist['slack'], ist['G']))
    cert['m2_family'] = dict(b_range=[3, 41], count=len(m2rows), all_slack_zero=True, sample=m2rows[:3])

    # (iii) pseudo-symmetric witness <3,4,5>, k=(1,1), E=[3,inf)
    an345 = analyze((1, 1), 3)
    check(an345['almost'] and an345['t'] == 2 and an345['c'] == 3 and an345['ell'] == 1,
          ('345 invariants', an345))
    ist345 = ideal_stats(an345, (1, 0, 0))
    check(ist345 is not None and ist345['slack'] == 0 and ist345['G'] == 0,
          ('345 equality', ist345))
    cert['pseudo_witness_345'] = dict(m=3, k=[1, 1], t=2, c=3, ell=1,
                                      r=ist345['r'], slack=ist345['slack'], G=ist345['G'])

    # (iv) <4,5,6,7> S has m=4,k=(2,1,1)?  Actually k=(2,1,1) c=6; check W=t-1 equality and G>0
    an_eqW = analyze((2, 1, 1), 4)
    check(an_eqW['almost'] and an_eqW['t'] == 3 and an_eqW['W'] == an_eqW['t'] - 1,
          ('W=t-1 witness', an_eqW))
    cert['W_equals_t_minus_1_witness'] = dict(m=4, k=[2, 1, 1], t=an_eqW['t'],
                                              W=an_eqW['W'], e=an_eqW['e'], ell=an_eqW['ell'], q=an_eqW['q'])

    cert['elapsed_seconds_integer_note'] = 'timing omitted from certificate; run time printed only'
    cert_path = os.path.join(HERE, 'certificate_as_node3.json')
    with open(cert_path, 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print('certificate written:', cert_path)
    print('ALL AS NODE3 CHECKS PASSED')

if __name__ == '__main__':
    main()
