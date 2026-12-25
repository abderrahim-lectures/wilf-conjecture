#!/usr/bin/env python3
"""Exact tests of the carry caps (N5) and the sharpened capacity (2.4)'
(Proposition 3.1 of results/topheavy-beyond.md) on top-heavy signatures.

All arithmetic exact Python int.  Only finite signatures are tested; this is a
verification/audit script, not a proof of the general propositions (which are
accepted prior results).
"""
import sys, os, json
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
from verify_families import family_S5, family_S6, family_P62

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.join(HERE, 'work')


def n5_caps_ok(q, m, rho, alpha, p):
    """Check (N5) level-pair carry caps exactly."""
    def cap(s):
        tot = 0
        for kappa in (-1, 0, 1):
            I = rho if kappa == -1 else (m if kappa == 0 else m - rho - 1)
            S = 0
            for j in range(1, q):
                for k in range(j, q):
                    if j + k + kappa != s:
                        continue
                    if kappa == -1 and j == 1:
                        continue
                    if j == k:
                        S += comb(alpha[j] + 1, 2)
                    else:
                        S += alpha[j] * alpha[k]
            tot += min(I, S)
        return tot
    for s in range(2, q):
        if alpha[s] - p[s] > cap(s):
            return False
    if alpha[q] > cap(q):
        return False
    return True


def cap24_ok(q, m, rho, alpha, p):
    """Check (2.4)' sharpened carry capacity exactly."""
    rstar = m - 1 - rho
    b = {1: alpha[1]}
    for i in range(2, q):
        b[i] = p[i]
    eta = {j: alpha[j] - p[j] for j in range(2, q)}
    eta[q] = alpha[q]
    active = [i for i in range(1, q) if b[i] > 0]
    caps = {j: 0 for j in range(2, q + 1)}

    def gen(idx, remaining, counts):
        if idx == len(active):
            if remaining == 0:
                yield tuple(counts)
            return
        i = active[idx]
        for n in range(0, remaining + 1):
            counts.append((i, n))
            yield from gen(idx + 1, remaining - n, counts)
            counts.pop()

    for rtotal in range(2, q + 1):
        for combo in gen(0, rtotal, []):
            C = 1; s = 0; c1 = 0
            for i, n in combo:
                if n == 0:
                    continue
                C *= comb(b[i] + n - 1, n)
                s += i * n
                if i == 1:
                    c1 += n
            if C == 0:
                continue
            for j in range(2, q + 1):
                lo = (j - s) * m - rho
                hi = (j + 1 - s) * m - rho
                lo2 = c1 - (rtotal - c1) * rho
                hi2 = rtotal * rstar + 1
                size = max(0, min(hi, hi2) - max(lo, lo2))
                caps[j] += min(C, size)
    for j in range(2, q + 1):
        if eta[j] > caps[j]:
            return False
    return True


def main():
    summ = json.load(open(os.path.join(WORK, 'controls_summary.json')))
    # Test all criterion-positive top-heavy semigroups in the exhaustive box:
    # they are exactly the saved set of 98; regenerate signatures and test.
    tested = 0; bad5 = 0; bad24 = 0
    for m in range(2, 9):
        qmax = 8 if m <= 7 else 6
        for k in core.gen_kunz(m, qmax):
            try:
                inv = core.invariants_from_kunz(m, k)
            except ValueError:
                continue
            if inv['q'] >= 4 and inv['alpha'][inv['q']] >= 1 and inv['pmin'] <= inv['pmax']:
                tested += 1
                q = inv['q']; alpha = inv['alpha']; p = inv['p']
                if not n5_caps_ok(q, inv['m'], inv['rho'], alpha, p):
                    bad5 += 1
                if not cap24_ok(q, inv['m'], inv['rho'], alpha, p):
                    bad24 += 1
    assert tested == summ['criterion_positive_topheavy_q4plus']
    assert bad5 == 0 and bad24 == 0
    # Formal families: check (N5) and (2.4)' for the smallest members (and a few)
    fam_tests = []
    for name in ('S5', 'S6'):
        for t in (1, 2):
            d = family_S5(t) if name == 'S5' else family_S6(t)
            q = d['q']; alpha = d['alpha']; p = d['p_lower'] + [0]
            # p_lower has length q, p_q=0; at index q? build p length q+1
            p_full = d['p_lower'] + [0]
            assert len(p_full) == q + 1
            ok5 = n5_caps_ok(q, d['m'], 0, alpha, p_full)
            ok24 = cap24_ok(q, d['m'], 0, alpha, p_full)
            fam_tests.append(dict(family=name, t=t, m=d['m'], n5=ok5, cap24=ok24))
            assert ok5 and ok24
    for q in (4, 5, 6):
        for A in (4, 5, 6):
            d = family_P62(q, A)
            alpha = d['alpha']; p_full = d['p_lower'] + [0]
            assert len(p_full) == q + 1
            ok5 = n5_caps_ok(q, d['m'], 0, alpha, p_full)
            ok24 = cap24_ok(q, d['m'], 0, alpha, p_full)
            fam_tests.append(dict(family='P62', q=q, A=A, m=d['m'], n5=ok5, cap24=ok24))
            assert ok5 and ok24
    out = dict(criterion_positive_topheavy_tested=tested,
               n5_violations=bad5, cap24_violations=bad24,
               formal_family_tests=fam_tests)
    with open(os.path.join(WORK, 'obstructions_extra.json'), 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print('OBSTRUCTIONS_EXTRA PASSED: tested', tested,
          'criterion-positive top-heavy semigroups; N5/cap24 violations =',
          bad5, bad24, '; formal family checks =', len(fam_tests))


if __name__ == '__main__':
    main()
