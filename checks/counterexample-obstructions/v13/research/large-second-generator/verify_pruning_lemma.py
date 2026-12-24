#!/usr/bin/env python3
"""Exact verifier for Task 3: the profile-forcing / pruning lemma.

Theorem (profile-forcing). Let S be a proper numerical semigroup of depth
q = ceil(c/m) >= 2 and profile p_j = |P cap I_j| (1<=j<=q-1), with
K = ceil(q/3) = floor((q+2)/3). If p_1 = 1 and p_j = 0 for 2 <= j <= K,
then a_2 > (c+m)/3.  For q=1 every proper semigroup has a_2 > (c+m)/3.

Consequently in the complementary branch a_2 <= (c+m)/3 one has
NOT(p_1=1 and p_2=...=p_K=0), and the level lambda of a_2 satisfies
1 <= lambda <= K.
"""
import json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from semigroup_core import Semigroup, semigroups_by_genus


def K_of(q):
    return (q + 2) // 3  # floor((q+2)/3) == ceil(q/3)


def main():
    # 1. Exact algebra for all q=2..400
    for q in range(2, 401):
        K = K_of(q)
        assert K == (q + 2) // 3 == (q + 3 - 1) // 3
        assert (K + 1) * 3 >= q + 3
        # (3(K+1)-(q+1)) >= 2
        assert 3 * (K + 1) - (q + 1) >= 2
    # 2. Enumerate genus <= 13; check profile forcing and branch relations.
    ss = semigroups_by_genus(13)
    forced = 0
    forced_viol = 0
    comp = 0
    comp_qviol = 0
    comp_levelviol = 0
    comp_badviol = 0
    level_possible = 0
    identity_checks = 0
    identity_bad = 0
    completion_checks = 0
    completion_bad = 0
    examples = []
    for S in ss:
        if S.c == 0 or S.e < 2:
            continue
        inv = S.invariants()
        q = inv['q']
        p = inv['p']
        a2 = inv['a2']
        m, c, rho = S.m, S.c, inv['rho']
        if q == 1:
            assert 3 * a2 > c + m
            continue
        K = K_of(q)
        cond = (p[1] == 1) and all(p[j] == 0 for j in range(2, min(K, q - 1) + 1))
        if cond:
            forced += 1
            if not (3 * a2 > c + m):
                forced_viol += 1
            if len(examples) < 10:
                examples.append(dict(gens=S.P, m=m, c=c, q=q, rho=rho,
                                     p=[p[j] for j in range(1, q)],
                                     K=K, a2=a2, forced=True))
        if 3 * a2 <= c + m:
            comp += 1
            if not cond:
                pass
            else:
                # cannot happen under the lemma
                comp_qviol += 1
            if q < 3:
                comp_qviol += 1
            # level of a2 must be <= K
            lam = (a2 + rho) // m
            if not (1 <= lam <= K):
                comp_levelviol += 1
            # explicit upper bound and c >= 2m+3
            if not (3 * a2 <= c + m and c >= 2 * m + 3):
                comp_badviol += 1
        else:
            lam = (a2 + rho) // m
            if 1 <= lam <= K:
                level_possible += 1
        # identities c = n*ell + q*p_q - W0; W = W0+p_q(ell-q)
        n, ell, dq, pq = inv['n'], inv['ell'], inv['d_q'], p[q] if q >= 1 else 0
        W0, W = inv['W0'], inv['W']
        identity_checks += 1
        if c != n * ell + q * pq - W0 or W != W0 + pq * (ell - q):
            identity_bad += 1
        completion_checks += 1
        if pq * (ell - q) < -W0:
            completion_bad += 1
    assert forced_viol == 0 and comp_qviol == 0 and comp_levelviol == 0 and comp_badviol == 0
    assert identity_bad == 0 and completion_bad == 0

    # 2b. m1's generalized first-level criterion (exact check on genus<=13),
    # and p1>=2, q>=5 forcing strict complementary inequality.
    gen_forced = 0
    gen_viol = 0
    comp_p1ge2 = 0
    comp_p1ge2_viol = 0
    for S in ss:
        if S.c == 0 or S.e < 2:
            continue
        inv = S.invariants()
        q = inv['q']; p = inv['p']; a2 = inv['a2']
        m, c, rho = S.m, S.c, inv['rho']
        if q < 2:
            continue
        # k = first level >=2 with a primitive (including p_q)
        k = None
        for j in range(2, q + 1):
            if p[j] >= 1:
                k = j; break
        if p[1] == 1 and k is not None:
            assert a2 >= k * m - rho, (S.P, q, k, rho, a2)
            if (3 * k - q - 1) * m > 2 * rho or ((3 * k - q - 1) * m == 2 * rho and rho == 0):
                gen_forced += 1
                if not (3 * a2 > c + m):
                    gen_viol += 1
        if p[1] >= 2 and q >= 5:
            comp_p1ge2 += 1
            if not (3 * a2 < c + m):
                comp_p1ge2_viol += 1
    assert gen_viol == 0 and comp_p1ge2_viol == 0

    # 2c. m5 extended Prop 2.2(b): if 3*a2 >= c+m then m <= e(e+1)/2.
    # Checked on all genus<=13 proper semigroups (equality included).
    ext22b_checks = 0
    ext22b_viol = 0
    for S in ss:
        if S.c == 0 or S.e < 2:
            continue
        inv = S.invariants()
        if 3 * inv['a2'] >= S.c + S.m:
            ext22b_checks += 1
            if S.m > S.e * (S.e + 1) // 2:
                ext22b_viol += 1
    assert ext22b_viol == 0

    # 3. Explicit check on the constructed large-e basis family (exact).
    constructed = []
    for m, R in [(32, [2, 3, 9, 15, 16, 19, 24, 26, 31]),
                 (33, [3, 5, 6, 11, 15, 16, 18, 22, 24]),
                 (40, [6, 7, 10, 15, 17, 22, 23, 25, 26, 33])]:
        gens = [m] + [2 * m + r for r in R]
        S = Semigroup(gens=sorted(gens))
        inv = S.invariants()
        a2 = inv['a2']
        q = inv['q']; K = K_of(q); p = inv['p']
        cond = (p[1] == 1) and all(p[j] == 0 for j in range(2, min(K, q - 1) + 1))
        constructed.append(dict(gens=S.P, m=m, e=S.e, c=S.c, q=q, rho=inv['rho'],
                                a2=a2, d=3 * a2 - (S.c + S.m),
                                p=[p[j] for j in range(1, q)],
                                profile_forcing=bool(cond), W=inv['W']))
        # these examples are large-branch (d>0); profile need not force it

    print('algebra q=2..400 OK')
    print('genus<=13: profile-forced count', forced, 'violations', forced_viol)
    print('complementary (a2<=(c+m)/3) count', comp,
          'q<3 violations', comp_qviol, 'level violations', comp_levelviol,
          'c>=2m+3 violations', comp_badviol)
    print('strict-branch with level(a2)<=K count', level_possible)
    print('identities checked', identity_checks, 'bad', identity_bad,
          '; completion failures', completion_bad)
    print('examples', examples[:3])
    print('constructed', constructed)
    cert = dict(algebra_q_range=[2, 400], genus_limit=13,
                profile_forced_count=forced, profile_forced_violations=forced_viol,
                generalized_m1_forced_count=gen_forced,
                generalized_m1_violations=gen_viol,
                p1ge2_qge5_count=comp_p1ge2,
                p1ge2_qge5_violations=comp_p1ge2_viol,
                extended_22b_equality_checks=ext22b_checks,
                extended_22b_violations=ext22b_viol,
                complementary_count=comp, complementary_q_lt_3=comp_qviol,
                complementary_level_violations=comp_levelviol,
                complementary_c_bound_violations=comp_badviol,
                identity_checks=identity_checks, identity_bad=identity_bad,
                completion_checks=completion_checks,
                completion_failures=completion_bad,
                forced_examples=examples, constructed=constructed)
    outp = os.path.join(HERE, 'certificate_pruning.json')
    with open(outp, 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print('WROTE', outp)
    print('PRUNING_VERIFY_OK')


if __name__ == '__main__':
    main()
