#!/usr/bin/env python3
"""Exact exhaustive and random positive controls for inequalities I3,I4,I5.

Outputs a deterministic JSON summary (all ints) and asserts the known box
counts 106985 / 106978 / 7 / 50578.  No floating point.
"""
import hashlib
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kunz
import inequalities as ineq
import lp_dual

OUT = os.path.join(os.path.dirname(HERE), 'out')


def box_counts_and_checks():
    boxes = [(2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 6)]
    total = 0
    invs = 0
    skip = 0
    qdist = {}
    q4plus = 0
    topheavy = 0
    counts = {k: 0 for k in ('I3', 'I4', 'I5')}
    violations = {k: 0 for k in ('I3', 'I4', 'I5')}
    tight = {k: 0 for k in ('I3', 'I4', 'I5')}
    min_slack = {k: None for k in ('I3', 'I4', 'I5')}
    h = hashlib.sha256()
    dual_checked = {k: 0 for k in ('I3', 'I4', 'I5')}
    dual_bad = 0
    n_dual = 0
    for m, qmax in boxes:
        for k in kunz.gen_kunz(m, qmax):
            total += 1
            h.update((str(m) + ' ' + ' '.join(map(str, k[1:])) + '\n').encode())
            try:
                inv = kunz.invariants_from_kunz(m, k)
            except ValueError:
                skip += 1
                continue
            invs += 1
            qdist[inv['q']] = qdist.get(inv['q'], 0) + 1
            q = inv['q']
            if q < 4:
                continue
            q4plus += 1
            if inv['alpha'][q] >= 1:
                topheavy += 1
            sl = ineq.slacks_for_invariants(inv)
            for name, val in sl.items():
                counts[name] += 1
                if val < 0:
                    violations[name] += 1
                if val == 0:
                    tight[name] += 1
                if min_slack[name] is None or val < min_slack[name]:
                    min_slack[name] = val
            # exact dual certificate checks on a deterministic subset of actual
            # semigroups (all q>=4 profiles with q<=6 plus every 50th otherwise)
            if q <= 6 or (invs % 50 == 0):
                alpha = tuple(inv['alpha'][1:q])
                p = tuple(inv['p'][1:q])
                aq = inv['alpha'][q]
                if 'I3' in sl:
                    ok, info = lp_dual.dual_I3(q, alpha, p, aq)
                    n_dual += 1
                    dual_checked['I3'] += 1
                    if not ok:
                        dual_bad += 1
                if 'I4' in sl:
                    ok, info = lp_dual.dual_I4(q, alpha, p, aq)
                    n_dual += 1
                    dual_checked['I4'] += 1
                    if not ok:
                        dual_bad += 1
                if 'I5' in sl:
                    ok, info = lp_dual.dual_I5(q, alpha, p, aq)
                    n_dual += 1
                    dual_checked['I5'] += 1
                    if not ok:
                        dual_bad += 1
    return dict(boxes=boxes, total_valid_kunz=total, invariants_qge2=invs,
                skipped_q1=skip, box_canonical_sha256=h.hexdigest(),
                qdist={str(k): v for k, v in sorted(qdist.items())},
                qge4=q4plus, topheavy_qge4=topheavy,
                applicable=counts, violations=violations, tight=tight,
                min_slack=min_slack, dual_checks=n_dual,
                dual_by_kind=dual_checked, dual_bad=dual_bad)


def random_controls(n_trials=6000, seed=20261225):
    rng = random.Random(seed)
    tested = qge4 = topheavy = 0
    counts = {k: 0 for k in ('I3', 'I4', 'I5')}
    violations = {k: 0 for k in ('I3', 'I4', 'I5')}
    h = hashlib.sha256()
    for _ in range(n_trials):
        m = rng.randint(12, 100)
        A = rng.randint(1, min(15, m - 1))
        dels = sorted(rng.sample(range(1, m), A))
        gens = [m] + [m + d for d in dels]
        X = kunz.apery_from_gens(m, gens)
        if X is None:
            continue
        try:
            inv = kunz.invariants_from_apery(m, X)
        except ValueError:
            continue
        tested += 1
        q = inv['q']
        if q < 4:
            continue
        qge4 += 1
        if inv['alpha'][q] >= 1:
            topheavy += 1
        h.update((' '.join(map(str, gens)) + '\n').encode())
        for name, val in ineq.slacks_for_invariants(inv).items():
            counts[name] += 1
            if val < 0:
                violations[name] += 1
    return dict(seed=seed, n_trials=n_trials, tested=tested, qge4=qge4,
                topheavy_qge4=topheavy, applicable=counts,
                violations=violations, gens_sha256=h.hexdigest())


def main():
    t0 = time.time()
    b = box_counts_and_checks()
    assert b['total_valid_kunz'] == 106985, b['total_valid_kunz']
    assert b['invariants_qge2'] == 106978
    assert b['skipped_q1'] == 7
    assert b['topheavy_qge4'] == 50578
    assert all(v == 0 for v in b['violations'].values()), b['violations']
    assert b['dual_bad'] == 0
    r = random_controls()
    assert all(v == 0 for v in r['violations'].values()), r['violations']
    out = dict(box=b, random=r, elapsed_s=None)
    out['elapsed_s'] = round(time.time() - t0, 2)
    path = os.path.join(OUT, 'controls.json')
    with open(path, 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print('CONTROLS PASSED')
    print(json.dumps(out, sort_keys=True))


if __name__ == '__main__':
    main()
