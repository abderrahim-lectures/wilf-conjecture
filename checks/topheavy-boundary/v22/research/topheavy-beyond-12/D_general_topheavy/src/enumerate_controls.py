#!/usr/bin/env python3
"""Exact enumeration of small numerical semigroups (Kunz box) and structural
top-heavy condition tests.  Outputs work/controls_summary.json.

Exact integer arithmetic only.
"""
import sys, os, json, hashlib, random, time
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def multiset_bound(j, n):
    # max number of distinct multisets of size 1..j from n-1 symbols
    return comb(n - 1 + j, j) - 1


def check_candidate_conditions(inv, topheavy=None):
    """Return dict of candidate-condition outcomes (all exact bools)."""
    q = inv['q']; n = inv['n']; alpha = inv['alpha']; p = inv['p']; aq = alpha[q]
    H = inv['H']; delta = inv['delta']; D0 = inv['D0']
    out = {}
    # exact criterion interval consequences
    crit = inv['pmin'] <= inv['pmax']
    out['criterion'] = crit
    out['A0_ge_1'] = inv['A0'] >= 1
    out['A0_minus_B0_ge_1'] = (H == 1) or (inv['A0'] - inv['B0'] >= 1)
    # necessary inequalities (should hold whenever criterion is true)
    out['I1'] = (q - n) * D0 + q * aq >= n * (n - 1 + delta) + 1
    out['I2'] = aq * (q + delta) > (n - 1) * H
    out['delta_floor_bound'] = delta >= q // 2 - 1
    out['alpha1_le_m_minus_rho'] = alpha[1] <= inv['m'] - 1 - inv['rho']
    out['multiset_bounds'] = all(
        alpha[j] <= multiset_bound(j, n) for j in range(1, q)
    ) and aq <= multiset_bound(q, n) - (n - 1)
    out['decomposable_multiset_capacity'] = (D0 + aq) <= comb(n - 1 + q, q) - n
    out['D0_ge_1'] = D0 >= 1
    # additive collision-triple inequality for concentrated level-1 profiles
    conc = all(p[j] == 0 for j in range(2, q)) and p[1] == n
    out['concentrated'] = conc
    if conc and q >= 4:
        A = alpha[1]
        N2 = comb(A + 1, 2)
        N3 = comb(A + 2, 3)
        out['additive_collision'] = (N2 - alpha[2]) * A <= 12 * (N3 - alpha[3] + N2)
    return out


def canon_line(m, k):
    return str(m) + ' ' + ' '.join(map(str, k)) + '\n'


def main():
    work = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'work')
    os.makedirs(work, exist_ok=True)
    t0 = time.time()
    # Exhaustive boxes:
    #  A: all Kunz semigroups m=2..7 with max k_i <= 8 (depth <= 8)
    #  B: all Kunz semigroups m=8 with max k_i <= 6 (depth <= 6)
    boxes = [('A', range(2, 8), 8), ('B', [8], 6)]
    total_valid_kunz = 0
    invariants_count = 0
    qdist = {}
    topheavy_count = 0
    topheavy_qdist = {}
    crit_pos = 0
    crit_pos_top = 0
    N1_count = 0
    cond_totals = {}
    cond_viol = {}
    cond_first_viol = {}
    refuted_totals = {}
    refuted_viol = {}
    refuted_first = {}
    crit_pos_N1 = 0
    crit_pos_max_m = 0
    smallest_top = None
    smallest_crit_top = None
    smallest_D0zero = None
    min_delta = {}
    hashA = hashlib.sha256(); hashB = hashlib.sha256()
    # Correctness checks of identities are asserted inside invariants_from_apery.
    for label, ms, qmax in boxes:
        h = hashA if label == 'A' else hashB
        for m in ms:
            for k in core.gen_kunz(m, qmax):
                total_valid_kunz += 1
                h.update(canon_line(m, k).encode())
                try:
                    inv = core.invariants_from_kunz(m, k)
                except ValueError:
                    continue
                invariants_count += 1
                q = inv['q']
                qdist[q] = qdist.get(q, 0) + 1
                # global identity sanity
                assert inv['W'] == inv['W0'] + inv['p'][q] * (inv['ell'] - q)
                top = (q >= 4 and inv['alpha'][q] >= 1)
                if top:
                    topheavy_count += 1
                    topheavy_qdist[q] = topheavy_qdist.get(q, 0) + 1
                    rec = dict(m=m, k=list(k), c=inv['c'], q=q,
                               alpha=inv['alpha'], p=inv['p'],
                               n=inv['n'], e=inv['e'], rho=inv['rho'],
                               ell=inv['ell'], W=inv['W'], W0=inv['W0'],
                               H=inv['H'], dq=inv['dq'],
                               A0=inv['A0'], B0=inv['B0'],
                               delta=inv['delta'], D0=inv['D0'],
                               pmin=inv['pmin'], pmax=inv['pmax'])
                    if smallest_top is None or (inv['c'], m, tuple(k)) < (
                            smallest_top['c'], smallest_top['m'], tuple(smallest_top['k'])):
                        smallest_top = rec
                    if q not in min_delta or (inv['delta'], inv['c'], m, tuple(k)) < (
                            min_delta[q]['delta'], min_delta[q]['v']['c'], min_delta[q]['v']['m'],
                            tuple(min_delta[q]['v']['k'])):
                        min_delta[q] = dict(delta=inv['delta'], v=rec)
                    if inv['D0'] == 0:
                        if smallest_D0zero is None or (inv['c'], m, tuple(k)) < (
                                smallest_D0zero['c'], smallest_D0zero['m'], tuple(smallest_D0zero['k'])):
                            smallest_D0zero = rec
                    cc = check_candidate_conditions(inv)
                    always_names = ('alpha1_le_m_minus_rho', 'multiset_bounds',
                                    'decomposable_multiset_capacity', 'additive_collision',
                                    'delta_floor_bound', 'D0_ge_1')
                    crit_names = ('A0_ge_1', 'A0_minus_B0_ge_1', 'I1', 'I2')
                    for name in always_names:
                        if name not in cc:
                            continue
                        cond_totals[name] = cond_totals.get(name, 0) + 1
                        if not cc[name]:
                            cond_viol[name] = cond_viol.get(name, 0) + 1
                            key = (inv['c'], m, tuple(k))
                            if name not in cond_first_viol or key < cond_first_viol[name][0]:
                                cond_first_viol[name] = (key, rec)
                    # candidate strengthenings that are expected/refuted to be false:
                    ref_cands = {
                        'alphaq_le_alpha1': inv['alpha'][q] <= inv['alpha'][1],
                        'pq_ge1': inv['p'][q] >= 1,
                        'delta_ge_qminus3': inv['delta'] >= q - 3,
                        'criterion_implies_W0neg': (inv['pmin'] > inv['pmax']) or inv['W0'] < 0,
                    }
                    for name, ok in ref_cands.items():
                        refuted_totals[name] = refuted_totals.get(name, 0) + 1
                        if not ok:
                            refuted_viol[name] = refuted_viol.get(name, 0) + 1
                            key = (inv['c'], m, tuple(k))
                            if name not in refuted_first or key < refuted_first[name][0]:
                                refuted_first[name] = (key, rec)
                    if inv['pmin'] <= inv['pmax']:
                        crit_pos += 1
                        crit_pos_max_m = max(crit_pos_max_m, m)
                        if top:
                            crit_pos_top += 1
                            if inv['n'] >= 5 and inv['m'] >= 20 and 3 * inv['e'] < inv['m'] and inv['rho'] <= inv['m'] - 2:
                                crit_pos_N1 += 1
                            for name in crit_names:
                                cond_totals[name] = cond_totals.get(name, 0) + 1
                                if not cc[name]:
                                    cond_viol[name] = cond_viol.get(name, 0) + 1
                                    key = (inv['c'], m, tuple(k))
                                    if name not in cond_first_viol or key < cond_first_viol[name][0]:
                                        cond_first_viol[name] = (key, rec)
                            if smallest_crit_top is None or (inv['c'], m, tuple(k)) < (
                                    smallest_crit_top['c'], smallest_crit_top['m'], tuple(smallest_crit_top['k'])):
                                smallest_crit_top = rec
                    if top and inv['n'] >= 5 and inv['m'] >= 20 and 3 * inv['e'] < inv['m'] and inv['rho'] <= inv['m'] - 2:
                        N1_count += 1
    # Deterministic random large-m sample (positive controls for large m)
    rng = random.Random(20261224)
    sample = dict(tested=0, topheavy=0, N1=0, crit_pos=0,
                  crit_pos_N1=0, cond_viol={}, smallest_N1=None,
                  smallest_crit_pos=None)
    t1 = time.time()
    trials = 0
    while sample['tested'] < 1200 and trials < 8000:
        trials += 1
        m = rng.randint(20, 70)
        A = rng.randint(1, min(10, m - 1))
        dels = sorted(rng.sample(range(1, m), A))
        X = core.apery_from_gens(m, [m] + [m + d for d in dels])
        if X is None:
            continue
        c = max(X) - m + 1
        q = (c + m - 1) // m
        if q < 4:
            continue
        try:
            inv = core.invariants_from_apery(m, X)
        except ValueError:
            continue
        sample['tested'] += 1
        q = inv['q']
        if inv['alpha'][q] >= 1:
            sample['topheavy'] += 1
            cc = check_candidate_conditions(inv)
            always_names = ('alpha1_le_m_minus_rho', 'multiset_bounds',
                            'decomposable_multiset_capacity', 'additive_collision',
                            'delta_floor_bound', 'D0_ge_1')
            for name in always_names:
                if name in cc and not cc[name]:
                    sample['cond_viol'][name] = sample['cond_viol'].get(name, 0) + 1
            if inv['pmin'] <= inv['pmax']:
                sample['crit_pos'] += 1
                rec_c = dict(m=m, dels=dels, X=X, c=inv['c'], q=q,
                             alpha=inv['alpha'], p=inv['p'], n=inv['n'],
                             e=inv['e'], rho=inv['rho'], ell=inv['ell'],
                             W=inv['W'], W0=inv['W0'], delta=inv['delta'],
                             D0=inv['D0'], pmin=inv['pmin'], pmax=inv['pmax'])
                if sample['smallest_crit_pos'] is None or (inv['c'], m) < (
                        sample['smallest_crit_pos']['c'], sample['smallest_crit_pos']['m']):
                    sample['smallest_crit_pos'] = rec_c
            if inv['n'] >= 5 and inv['m'] >= 20 and 3 * inv['e'] < inv['m'] and inv['rho'] <= inv['m'] - 2:
                sample['N1'] += 1
                rec = dict(m=m, dels=dels, X=X, c=inv['c'], q=q,
                           alpha=inv['alpha'], p=inv['p'], n=inv['n'],
                           e=inv['e'], rho=inv['rho'], ell=inv['ell'],
                           W=inv['W'], W0=inv['W0'], delta=inv['delta'],
                           D0=inv['D0'])
                if inv['pmin'] <= inv['pmax']:
                    sample['crit_pos_N1'] += 1
                if sample['smallest_N1'] is None or (inv['c'], m) < (
                        sample['smallest_N1']['c'], sample['smallest_N1']['m']):
                    sample['smallest_N1'] = rec
    summary = dict(
        box_A=dict(m='2..7', qmax=8, sha256=hashA.hexdigest()),
        box_B=dict(m='8', qmax=6, sha256=hashB.hexdigest()),
        total_valid_kunz=total_valid_kunz,
        invariants_count=invariants_count,
        qdist={str(k): v for k, v in sorted(qdist.items())},
        topheavy_q4plus_count=topheavy_count,
        topheavy_qdist={str(k): v for k, v in sorted(topheavy_qdist.items())},
        criterion_positive_count_allq=crit_pos,
        criterion_positive_topheavy_q4plus=crit_pos_top,
        criterion_positive_N1_count=crit_pos_N1,
        criterion_positive_max_m=crit_pos_max_m,
        N1_box_count=N1_count,
        refuted_candidate_totals=refuted_totals,
        refuted_candidate_violations=refuted_viol,
        refuted_candidate_first={k: v[1] for k, v in refuted_first.items()},
        condition_totals=cond_totals,
        condition_violations=cond_viol,
        condition_first_violation={k: v[1] for k, v in cond_first_viol.items()},
        smallest_top_heavy=smallest_top,
        smallest_criterion_positive_topheavy=smallest_crit_top,
        smallest_D0_zero=smallest_D0zero,
        min_delta_by_q={str(q): min_delta[q] for q in sorted(min_delta)},
        random_sample=sample,
    )
    with open(os.path.join(work, 'controls_summary.json'), 'w') as f:
        json.dump(summary, f, indent=1, sort_keys=True)
    print('CONTROLS SUMMARY')
    print('  boxes: total valid Kunz vectors =', total_valid_kunz,
          'invariants(q>=2) =', invariants_count)
    print('  box A sha256 =', hashA.hexdigest())
    print('  box B sha256 =', hashB.hexdigest())
    print('  qdist =', summary['qdist'])
    print('  topheavy q>=4 =', topheavy_count, 'qdist =', summary['topheavy_qdist'])
    print('  criterion-positive (all q) =', crit_pos, 'top-heavy q>=4 =', crit_pos_top,
          'N1 count =', crit_pos_N1, 'max m =', crit_pos_max_m)
    print('  condition tests (totals/violations):')
    for name in sorted(cond_totals):
        print('   ', name, cond_totals[name], cond_viol.get(name, 0))
    print('  smallest top-heavy:', smallest_top)
    print('  smallest criterion-positive top-heavy:', smallest_crit_top)
    print('  smallest D0=0:', smallest_D0zero)
    for q in sorted(min_delta):
        print('  min delta q=%d:' % q, min_delta[q]['delta'], min_delta[q]['v']['m'], min_delta[q]['v']['k'])
    print('  random sample:', {k: v for k, v in sample.items() if k != 'smallest_N1'})
    print('  smallest N1 random witness:', sample['smallest_N1'])
    print('  elapsed', round(time.time() - t0, 2), 's')
    # deterministic hard check of saved hash convention
    assert invariants_count > 0 and topheavy_count > 0


if __name__ == '__main__':
    main()
