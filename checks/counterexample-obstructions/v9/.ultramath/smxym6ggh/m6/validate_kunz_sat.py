#!/usr/bin/env python3
"""Validate m6/audit_kunz_sat.py against all valid Kunz vectors for small m,q.

For each valid vector d[1..m-1] at (m,q,rho), lam = positive deficits.
1. Build CNF with Dmin=D_actual, add unit clauses fixing X(r,d_r) to the
   actual vector; assert SAT and decoded model equals d.
2. Build CNF with Dmin=D_actual+1, add the same X unit clauses; assert UNSAT.
Thus the encoding neither excludes an actual vector nor admits it above its
true D."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_kunz_sat as KS
from pysat.solvers import Solver

def def_d(q, m, rho, d):
    rstar = m - 1 - rho
    delta = [0] + [1 if r > rstar else 0 for r in range(1, m)]
    if d[rstar] != 0:
        return None
    k = [0] * (m + 1)
    for r in range(1, m):
        b = q - delta[r]
        k[r] = b - d[r]
        if k[r] < 1:
            return None
    for i in range(1, m):
        for j in range(i, m):
            rr = (i + j) % m
            if rr == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[rr]:
                return None
    D = 0
    for r in range(1, m):
        dec = False
        for i in range(1, m):
            j = (r - i) % m
            if j == 0 or i > j:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps == k[r]:
                dec = True; break
        if dec:
            D += 1
    return D, k, delta

def rec_vectors(m, q, rho, d, r, out):
    rstar = m - 1 - rho
    if r == m:
        res = def_d(q, m, rho, d)
        if res is not None:
            out.append(tuple(d[1:]))
        return
    b = q if r <= rstar else q - 1
    vals = [0] if r == rstar else range(0, b)
    for v in vals:
        d[r] = v
        rec_vectors(m, q, rho, d, r + 1, out)

def test_vector(q, m, rho, dvec):
    d = [0] + list(dvec)
    D, k, delta = def_d(q, m, rho, d)
    lam = [x for x in dvec if x > 0]
    if not lam:
        return False
    for Dmin, expect_sat in ((D, True), (D + 1, False)):
        built = KS.build(q, m, rho, lam, Dmin)
        assert built is not None
        cnf, X, dom, rstar, delt, Dec = built
        units = []
        for r in range(1, m):
            units.append(X[(r, d[r])])
        with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
            # add units as assumptions via solve(assumptions=...)
            res = s.solve(assumptions=units)
            if expect_sat:
                assert res, ('actual vector rejected', q, m, rho, dvec, D, Dmin)
                model = s.get_model()
                info, err = KS.decode_and_check(q, m, rho, lam, model, X, dom, rstar, delt)
                assert err is None and all(info['d'][r] == d[r] for r in range(1, m)), (info, err, d)
                assert info['D'] == D
            else:
                assert not res, ('actual vector accepted above D', q, m, rho, dvec, D)
    return True

def main():
    nvec = 0; ntest = 0
    for m in range(4, 8):
        for q in range(2, 6):
            for rho in range(m - 1):
                out = []
                d = [0] * m
                rec_vectors(m, q, rho, d, 1, out)
                for dvec in out:
                    nvec += 1
                    if test_vector(q, m, rho, dvec):
                        ntest += 1
    print(f"VALIDATION OK: {nvec} valid Kunz vectors enumerated, {ntest} with positive deficits tested in both directions")

if __name__ == '__main__':
    main()
