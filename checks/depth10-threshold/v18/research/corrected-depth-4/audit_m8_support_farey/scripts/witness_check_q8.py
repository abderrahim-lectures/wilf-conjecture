#!/usr/bin/env python3
"""From-definitions verification of exact-minimum witnesses at q=4..8,n=3
(new q=8 rows) and Family B witnesses attaining H(7,3), H(8,3).
All arithmetic exact Python int."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from witness_eval import eval_semigroup_gens, eta_from
from h_farey import H_cell

CASES = [
    # name, m, q, rho, gens, expected n, expected profile (levels 1..q-1), expected W0
    ("q4_prof0_min", 14, 4, 0, [22, 23], 3, [3,0,0], -1),
    ("q4_prof1_min", 13, 4, 0, [21, 32], 3, [2,1,0], 2),
    ("q4_prof2_min", 7, 4, 0, [15, 17], 3, [1,2,0], 0),
    ("q5_prof0_min", 19, 5, 5, [26, 27], 3, [3,0,0,0], -1),
    ("q5_prof1_min", 13, 5, 2, [22, 25], 3, [2,1,0,0], 3),
    ("q5_prof2_min", 13, 5, 8, [22, 23], 3, [1,2,0,0], 0),
    ("q6_prof0_min", 23, 6, 0, [39, 40], 3, [3,0,0,0,0], -3),
    ("q6_prof1_min", 23, 6, 8, [36, 38], 3, [2,1,0,0,0], 2),
    ("q6_prof2_min", 19, 6, 8, [30, 31], 3, [1,2,0,0,0], -1),
    ("q7_prof0_min", 32, 7, 0, [50, 51], 3, [3,0,0,0,0,0], -3),
    ("q7_prof1_min", 20, 7, 3, [26, 51], 3, [2,1,0,0,0,0], 5),
    ("q7_prof2_min", 14, 7, 0, [36, 37], 3, [1,2,0,0,0,0], -1),
    ("q8_prof0_min", 34, 8, 0, [60, 61], 3, [3,0,0,0,0,0,0], -6),
    ("q8_prof1_min", 39, 8, 10, [66, 68], 3, [2,1,0,0,0,0,0], 1),
    ("q8_prof2_min", 30, 8, 9, [51, 52], 3, [1,2,0,0,0,0,0], -3),
]

def familyB(q, n, beta_num, beta_den, mult):
    """Theorem 9.6 construction with beta = beta_num/beta_den and m = beta_den*mult."""
    b = n - 1
    K = 2 * q + 1; Base = q + 1
    e = [K * Base ** (i - 1) for i in range(1, b + 1)]
    m = beta_den * mult
    rho = m - 2
    deltas = [(beta_num * m) // beta_den + ei for ei in e]
    a = [m + 2 + d for d in deltas]
    return m, q, rho, a

def main():
    for name, m, q, rho, gens, exp_n, exp_prof, exp_W0 in CASES:
        r = eval_semigroup_gens(m, q, rho, gens)
        assert r is not None, (name, 'not valid')
        assert r['n'] == exp_n, (name, 'n', r['n'])
        assert r['prof'][1:q] == exp_prof, (name, 'profile', r['prof'][1:q], exp_prof)
        assert r['W0'] == exp_W0, (name, 'W0', r['W0'], exp_W0)
        eta = eta_from(r)
        Lp = sum((j - 1) * exp_prof[j - 1] for j in range(1, q))
        chk = rho + exp_n * (exp_n - 1) * (q - 1) - exp_n * Lp + \
              sum((exp_n * (q - j) - q) * eta[j] for j in range(2, q + 1))
        assert chk == r['W0'], (name, 'expansion', chk, r['W0'])
        print(f'WITNESS PASS {name}: m={m} q={q} rho={rho} gens={gens} '
              f'n={r["n"]} prof={exp_prof} W0={r["W0"]} eta={eta[2:]}')
    # Family B witnesses attaining H(7,3) and H(8,3) (profile (1,2,0^{q-3}))
    fb = [("familyB_q7_n3", *familyB(7, 3, 1, 8, 855)),
          ("familyB_q8_n3", *familyB(8, 3, 1, 9, 1241))]
    for name, m, q, rho, gens in fb:
        H, _ = H_cell(q, 3)
        r = eval_semigroup_gens(m, q, rho, gens)
        assert r is not None, (name, 'not valid')
        assert r['n'] == 3 and r['prof'][1:q] == [1, 2] + [0] * (q - 3)
        assert r['W0'] - rho == H, (name, r['W0'] - rho, H)
        eta = eta_from(r)
        Lp = 2
        chk = 3 * 2 * (q - 1) - 3 * Lp + sum((3 * (q - j) - q) * eta[j] for j in range(2, q + 1))
        assert chk == r['W0'] - rho
        print(f'FAMILY B PASS {name}: m={m} q={q} rho={rho} gens={gens} '
              f'profile=(1,2,0^) W0-rho={r["W0"] - rho} = H({q},3)')
    # q=9 profile (2,1,0^7): witness attaining the full-alpha CAD minC = -39
    r = eval_semigroup_gens(76, 9, 71, [79, 86])
    assert r is not None and r['prof'][1:9] == [2, 1, 0, 0, 0, 0, 0, 0]
    assert r['W0'] - 71 == -39
    print('WITNESS PASS q9_prof1_Cmin: m=76 q=9 rho=71 gens=[79,86] '
          'profile=(2,1,0^6) W0-rho=-39 = full-CAD minC')
    print('ALL Q4..Q8 N3 WITNESSES AND FAMILY B EQUALITIES PASSED')

if __name__ == '__main__':
    main()
