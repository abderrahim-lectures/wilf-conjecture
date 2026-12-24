#!/usr/bin/env python3
"""Exact certificates: additive-combinatorial saturation and refutations.

All arithmetic Python int / fractions.Fraction only (no float in assertions).
"""
import json, sys
from math import comb
from collections import Counter
from semigroup_exact import (Semigroup, semigroup_from_truncated_gens,
                             semigroup_from_gens, mu_extremal, sumset_size,
                             Bfun, Phifun)

def energy_mod(m, X):
    c = Counter((a + b) % m for a in X for b in X)
    return sum(v * v for v in c.values())

def is_ap_mod(m, X):
    X = sorted(X)
    a = len(X)
    if a <= 2:
        return True
    d = (X[1] - X[0]) % m
    for i in range(a):
        if (X[i] - X[0]) % m != (i * d) % m:
            return False
    return True

def pollard_rows(m, R, idxs):
    """For every unordered pair and t, compute Sigma min(r(x),t) and Pollard RHS."""
    import math
    from collections import Counter
    out = []
    all_ok = True; tight = 0; total = 0
    for ii, i in enumerate(idxs):
        for j in idxs[ii:]:
            A = list(R[i]); B = list(R[j])
            a, b = len(A), len(B)
            rc = Counter((x + y) % m for x in A for y in B)
            for t in range(1, min(a, b) + 1):
                lhs = sum(min(v, t) for v in rc.values())
                rhs = t * min(m, a + b - t)
                total += 1
                if lhs == rhs:
                    tight += 1
                if lhs < rhs:
                    all_ok = False
                out.append({'i': i, 'j': j, 't': t, 'lhs': lhs, 'rhs': rhs,
                            'tight': lhs == rhs})
    return out, all_ok, tight, total

def level_saturation(S):
    """For exact level residue sets A_i (i=1..q), compute sumset vs mu and AP."""
    m = S.m; q = S.q
    R = [set(S.level_res[j]) for j in range(q + 1)]
    nonempty_lower = [j for j in range(1, q) if R[j]]
    rows = []
    tight = 0; total = 0
    for i in nonempty_lower:
        for j in nonempty_lower:
            if j < i:
                continue
            a, b = len(R[i]), len(R[j])
            ss = sumset_size(m, R[i], R[j])
            mu = mu_extremal(m, a, b)
            total += 1
            if ss == mu:
                tight += 1
            rows.append({'i': i, 'j': j, 'a': a, 'b': b, 'sumset': ss,
                         'mu': mu, 'cd': min(m, a + b - 1), 'tight': ss == mu})
    ap = {}
    for j in nonempty_lower:
        X = sorted(R[j])
        ap[j] = {'size': len(X), 'is_AP': is_ap_mod(m, X), 'min': X[0], 'max': X[-1],
                 'energy': energy_mod(m, X)}
    # pair with top level (not part of the tight lower-level claim)
    top_pairs = []
    for i in nonempty_lower:
        a, b = len(R[i]), len(R[q])
        ss = sumset_size(m, R[i], R[q])
        top_pairs.append({'i': i, 'j': q, 'a': a, 'b': b, 'sumset': ss,
                          'mu': mu_extremal(m, a, b),
                          'cd': min(m, a + b - 1)})
    # cumulative Kneser slacks for L_a+L_b with a+b+1 <= q-1
    cum = []
    for a in range(1, q):
        for b in range(a, q):
            if a + b + 1 <= q - 1:
                A = set(S.Lcum[a]); B = set(S.Lcum[b])
                ss = sumset_size(m, A, B)
                mu = mu_extremal(m, len(A), len(B))
                cum.append({'a': a, 'b': b, 'size_sumset': ss, 'mu': mu,
                            'slack': ss - mu})
    # r-fold sumsets of the level-1 residue set
    L1 = set(R[1])
    rfold = []
    cur = {0}
    for r in range(1, 11):
        cur = {(x + y) % m for x in cur for y in L1}
        rfold.append({'r': r, 'size': len(cur),
                      'cd_bound': min(m, r * (len(L1) - 1) + 1)})
    return rows, tight, total, ap, top_pairs, cum, rfold

def main():
    out = {}
    # ---- 1. q=9, n=3 concentrated extremal witness --------------------
    S9 = semigroup_from_truncated_gens([61, 86, 87], 549)
    assert (S9.m, S9.c, S9.q, S9.rho, S9.n, S9.absL, S9.dq, S9.pq, S9.W0, S9.W) == \
           (61, 549, 9, 0, 3, 105, 36, 25, -9, 2391)
    assert list(S9.alpha) == [1, 2, 3, 0, 4, 5, 0, 6, 7, 8]
    rows9, tight9, total9, ap9, top9, cum9, rfold9 = level_saturation(S9)
    R9 = [set(S9.level_res[j]) for j in range(S9.q + 1)]
    poll9, poll_ok9, poll_tight9, poll_total9 = pollard_rows(61, R9, [j for j in range(1, 9) if R9[j]])
    assert poll_ok9
    assert tight9 == total9 == 21
    assert all(v['is_AP'] for v in ap9.values())
    assert all(x['size'] == min(61, x['r'] + 1) for x in rfold9)
    out['q9_n3_witness'] = {
        'gens': [61, 86, 87], 'c': 549, 'm': 61, 'q': 9, 'rho': 0,
        'n': 3, 'absL': 105, 'dq': 36, 'pq': 25, 'alpha': list(S9.alpha),
        'W0': -9, 'W': 2391, 'B_9_3': Bfun(9, 3),
        'margin_W0_minus_B': S9.W0 - Bfun(9, 3),
        'exact_level_pairs': rows9,
        'exact_level_pairs_tight': [tight9, total9],
        'exact_level_AP': {str(k): v for k, v in ap9.items()},
        'top_level_pairs': top9,
        'cumulative_kneser': cum9,
        'rfold_level1': rfold9,
        'pollard_two_summand': {'rows': poll9, 'tight': [poll_tight9, poll_total9]},
    }
    # ---- 2. q=4, n=4 concentrated witness (refutations) ----------------
    S4 = semigroup_from_truncated_gens([32, 49, 52, 53], 128)
    assert (S4.m, S4.c, S4.q, S4.rho, S4.n, S4.absL, S4.dq, S4.pq, S4.W0) == \
           (32, 128, 4, 0, 4, 19, 20, 12, -4)
    assert list(S4.alpha) == [1, 3, 0, 6, 10]
    rows4, tight4, total4, ap4, top4, cum4, rfold4 = level_saturation(S4)
    assert S4.dq > S4.absL  # refutes d_q <= |L| at q=4
    assert not all(v['is_AP'] for v in ap4.values())
    out['q4_n4_witness'] = {
        'gens': [32, 49, 52, 53], 'c': 128, 'm': 32, 'q': 4, 'rho': 0,
        'n': 4, 'absL': 19, 'dq': 20, 'pq': 12, 'alpha': list(S4.alpha),
        'W0': -4, 'W': S4.W, 'B_4_4': Bfun(4, 4),
        'margin_W0_minus_B': S4.W0 - Bfun(4, 4),
        'dq_minus_absL': S4.dq - S4.absL,
        'exact_level_pairs': rows4,
        'exact_level_pairs_tight': [tight4, total4],
        'exact_level_AP': {str(k): v for k, v in ap4.items()},
    }
    # ---- 3. shifted family q=5, n=5 (refutes d_q<=|L| at q=5) --------
    S5 = semigroup_from_truncated_gens([405, 481, 482, 486, 506], 1772)
    assert (S5.m, S5.c, S5.q, S5.rho, S5.n, S5.absL, S5.dq, S5.pq, S5.W0) == \
           (405, 1772, 5, 253, 5, 61, 70, 335, 208)
    assert list(S5.alpha) == [1, 4, 0, 10, 20, 35]
    assert S5.dq > S5.absL
    assert S5.W0 - S5.rho == Phifun(5, 5)
    out['shifted_q5_n5_witness'] = {
        'gens': [405, 481, 482, 486, 506], 'c': 1772, 'm': 405, 'q': 5,
        'rho': 253, 'n': 5, 'absL': 61, 'dq': 70, 'pq': 335,
        'alpha': list(S5.alpha), 'W0': 208, 'W': S5.W,
        'W0_minus_rho': S5.W0 - S5.rho, 'Phi_5_5': Phifun(5, 5),
        'dq_minus_absL': S5.dq - S5.absL,
    }
    # ---- 4. composite-m q=11, n=4 witness: exact-level C-D fails -------
    S11 = semigroup_from_gens([26, 34, 47, 72])
    assert (S11.m, S11.c, S11.q, S11.rho, S11.n) == (26, 268, 11, 18, 4)
    R2 = sorted(S11.level_res[2])
    assert len(R2) == 2
    ss22 = sumset_size(26, set(R2), set(R2))
    assert ss22 == 2 and min(26, 2 + 2 - 1) == 3
    out['m26_q11_n4_CD_refutation'] = {
        'gens': [26, 34, 47, 72], 'm': 26, 'c': 268, 'q': 11, 'rho': 18,
        'n': 4, 'absL': S11.absL, 'dq': S11.dq, 'pq': S11.pq,
        'alpha': list(S11.alpha), 'p': list(S11.p[1:]), 'W0': S11.W0, 'W': S11.W,
        'level2_residues': R2, 'level2_sumset': sorted({(a + b) % 26 for a in R2 for b in R2}),
        'level2_sumset_size': ss22, 'cd_upper_target': 3,
    }
    # ---- 5. q=10, n=3 witness (context) ------------------------------
    S10 = semigroup_from_truncated_gens([88, 91, 98], 795)
    out['q10_n3_witness'] = {
        'gens': [88, 91, 98], 'm': S10.m, 'c': S10.c, 'q': S10.q,
        'rho': S10.rho, 'n': S10.n, 'absL': S10.absL, 'dq': S10.dq,
        'pq': S10.pq, 'alpha': list(S10.alpha), 'W0': S10.W0, 'W': S10.W,
        'B_10_3': Bfun(10, 3), 'margin_W0_minus_B': S10.W0 - Bfun(10, 3),
    }
    with open('extremal_saturation_certificate.json', 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
        f.write('\n')
    print('q9 n3: exact pairs tight', tight9, '/', total9,
          '; all lower exact level sets AP:', all(v['is_AP'] for v in ap9.values()))
    print('q9 n3: Pollard two-summand rows tight', poll_tight9, '/', poll_total9)
    print('q9 n3: cumulative Kneser pairs', len(cum9),
          'with min slack', min([x['slack'] for x in cum9]) if cum9 else None,
          'tight count', sum(1 for x in cum9 if x['slack'] == 0))
    print('q4 n4: dq-|L| =', S4.dq - S4.absL,
          '; Kneser-tight pairs', tight4, '/', total4,
          '; AP all?', all(v['is_AP'] for v in ap4.values()))
    print('shifted q5 n5: dq-|L| =', S5.dq - S5.absL,
          '; W0-rho =', S5.W0 - S5.rho, '= Phi_5(5) =', Phifun(5, 5))
    print('m26 q11 n4: level2 residues', R2, 'sumset size', ss22,
          '< Cauchy-Davenport bound 3')
    print('EXTREMAL_SATURATION_ALL_PASS')

if __name__ == '__main__':
    main()
