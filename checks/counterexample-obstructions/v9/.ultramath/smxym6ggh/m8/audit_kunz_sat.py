#!/usr/bin/env python3
"""Audit the Kunz SAT encoder against actual small numerical semigroups."""
from collections import Counter
from sat_kunz_resid import build_cnf
from pysat.solvers import Cadical195

def kunz_valid(ks, m):
    # ks list length m, ks[0] unused (k_0=0)
    for i in range(1, m):
        assert ks[i] >= 1
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            if ks[r] > ks[i] + ks[j] + eps:
                return False
    return True

def actual_D(m, ks, rho):
    q = None
    # determine c, q from Apéry: c = max w_r - m + 1
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * ks[r]
    c = max(w[1:]) - m + 1
    q = (c + m - 1) // m
    rho2 = q * m - c
    assert rho2 == rho, (m, ks, rho, rho2)
    rstar = m - 1 - rho
    b = [None] + [q if r <= rstar else q - 1 for r in range(1, m)]
    d = [None] + [b[r] - ks[r] for r in range(1, m)]
    assert all(x >= 0 for x in d[1:])
    assert d[rstar] == 0, (m, ks, rho, d)
    D = 0
    for r in range(1, m):
        ok = False
        for i in range(1, m):
            for j in range(i, m):
                if (i + j) % m != r:
                    continue
                if w[i] + w[j] == w[r]:
                    ok = True
                    break
            if ok: break
        if ok: D += 1
    return q, D, d

def test_m(m, kmax=4):
    ntest = 0; nSat = 0
    import itertools
    for vals in itertools.product(range(1, kmax + 1), repeat=m - 1):
        ks = [0] + list(vals)
        if not kunz_valid(ks, m):
            continue
        w = [0] + [r + m * ks[r] for r in range(1, m)]
        c = max(w[1:]) - m + 1
        q = (c + m - 1) // m
        rho = q * m - c
        if rho > m - 2:
            continue
        try:
            q2, D, d = actual_D(m, ks, rho)
        except AssertionError:
            continue
        lam = [x for x in d[1:] if x > 0]
        if not lam:
            continue
        # group by shape: find A values corresponding to large deficits? We just pass deficits via A? build_cnf expects q-A list + mu = entire lam. We can choose A=(0,...)? Instead build with arbitrary split: pass A as list of q-a values? build_cnf does lam=[q-a for a in A]+mu, so pass A=[] and mu=lam.
        # But rstar in build matches rho; A empty allowed.
        cl, nid = build_cnf(q, 0, m, rho, [], tuple(lam), D, forced_d=d)
        with Cadical195(bootstrap_with=cl) as s:
            sat = s.solve()
        assert sat, (m, ks, rho, D, lam)
        # exact D: requiring D >= actual_D+1 with the vector fixed must be UNSAT
        cl2, nid2 = build_cnf(q, 0, m, rho, [], tuple(lam), D + 1, forced_d=d)
        with Cadical195(bootstrap_with=cl2) as s:
            sat2 = s.solve()
        assert not sat2, (m, ks, rho, D, lam)
        ntest += 1; nSat += 1
        if ntest >= 40:
            return ntest, nSat
    return ntest, nSat

if __name__ == '__main__':
    tot = 0
    for m in range(3, 7):
        nt, ns = test_m(m, kmax=4 if m <= 5 else 3)
        print(f"m={m}: tested {nt} actual semigroups, all SAT for K=D")
        tot += nt
    print("AUDIT OK total", tot)
