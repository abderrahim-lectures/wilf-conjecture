#!/usr/bin/env python3
"""Generate exact rational dual certificates bounding the integer lattice
candidates (p,q) of every bad stratum/rho pair for q=9 profile (1,2,0^6).

Float LP (scipy) is used ONLY to propose active constraints; every saved
certificate is an exact rational vector lambda >= 0 with A^T lambda = target,
checked exactly by scripts/verify_q9p2.py.  No float is stored in any
certificate assertion.
"""
import os, sys, json, math
from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import q9p2_model as M


def solve_subset(rows, idxs, target):
    """Exact solution of sum_{i in idxs} lam_i * rows[i] = target with
    lam_i rational; return list of (idx, Fraction) or None."""
    k = len(idxs)
    R = [rows[i] for i in idxs]
    T = target
    if k == 1:
        r = R[0]
        lam = None
        for c in range(3):
            if r[c] != 0:
                lam = F(T[c], r[c])
                break
        if lam is None:
            return None
        if all(lam * r[c] == T[c] for c in range(3)) and lam >= 0:
            return [(idxs[0], lam)]
        return None
    if k == 2:
        r0, r1 = R
        # find two coordinates with nonzero det
        for a, b in ((0, 1), (0, 2), (1, 2)):
            det = r0[a] * r1[b] - r0[b] * r1[a]
            if det != 0:
                l0 = F(T[a] * r1[b] - T[b] * r1[a], det)
                l1 = F(r0[a] * T[b] - r0[b] * T[a], det)
                if l0 < 0 or l1 < 0:
                    return None
                if all(l0 * r0[c] + l1 * r1[c] == T[c] for c in range(3)):
                    return [(idxs[0], l0), (idxs[1], l1)]
                return None
        return None
    # k == 3: exact 3x3 solve
    A = [[F(R[j][i]) for j in range(3)] for i in range(3)]
    b = [F(T[i]) for i in range(3)]
    # Gaussian elimination
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        pv = A[col][col]
        for j in range(col, 3):
            A[col][j] /= pv
        b[col] /= pv
        for r in range(3):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, 3):
                    A[r][j] -= fac * A[col][j]
                b[r] -= fac * b[col]
    lam = b
    if any(l < 0 for l in lam):
        return None
    if all(sum(lam[j] * F(R[j][c]) for j in range(3)) == F(T[c]) for c in range(3)):
        return [(idxs[j], lam[j]) for j in range(3) if lam[j] != 0]
    return None


def find_dual(rows, bs, target, xstar=None, marginals=None):
    """Find sparse exact lambda >= 0 with sum lam_i rows[i] = target."""
    n = len(rows)
    # candidate rows: tight at xstar plus nonzero marginals
    cand = []
    if xstar is not None:
        for i in range(n):
            r = rows[i]
            val = r[0] * xstar[0] + r[1] * xstar[1] + r[2] * xstar[2] - bs[i]
            tol = 1e-6 * (1.0 + abs(bs[i]) + abs(r[0] * xstar[0]) + abs(r[1] * xstar[1]) + abs(r[2] * xstar[2]))
            if val >= -tol:
                cand.append(i)
    if marginals is not None:
        for i in range(n):
            if abs(marginals[i]) > 1e-9 and i not in cand:
                cand.append(i)
    # sort by marginal magnitude descending
    if marginals is not None:
        cand.sort(key=lambda i: -abs(marginals[i]))
    cand = cand[:25]
    if not cand:
        cand = list(range(n))[:25]
    for k in (1, 2, 3):
        for idxs in combinations(cand, k):
            sol = solve_subset(rows, idxs, target)
            if sol is not None:
                # verify exact identity and nonneg
                if all(l >= 0 for _, l in sol):
                    acc = [F(0), F(0), F(0)]
                    for idx, l in sol:
                        for c in range(3):
                            acc[c] += l * rows[idx][c]
                    if tuple(acc) == tuple(F(t) for t in target):
                        return sol
    return None


def main():
    recs = M.load_records(os.path.join(HERE, 'work', 'bad_q9_p2_smallrho.jsonl'))
    hyp, S = M.make_hyp()
    print('records', len(recs), 'hyp', len(hyp), flush=True)
    entries = []
    survivors = []
    stats = {}
    for i, rec in enumerate(recs):
        cons = M.sign_constraints(rec, hyp)
        mode = M.pinch_mode(rec, cons)
        assert mode in ('zero', 'half'), (i, mode)
        for rho in rec['hits']:
            rows, bs = M.dual_rows(cons, rho, mode)
            rows_np = np.array(rows, float)
            bs_np = np.array(bs, float)
            entry = {'i': i, 'rho': rho, 'mode': mode}
            bounds = {}
            ok = True
            for name, j, sgn in (('min_p', 1, -1), ('max_p', 1, 1),
                                 ('min_q', 2, -1), ('max_q', 2, 1)):
                if sgn == -1:
                    c = [0.0, 0.0, 0.0]
                    c[j] = 1.0
                    target = [0, 0, 0]
                    target[j] = -1
                else:
                    c = [0.0, 0.0, 0.0]
                    c[j] = -1.0
                    target = [0, 0, 0]
                    target[j] = 1
                res = linprog(c, A_ub=rows_np, b_ub=bs_np,
                              bounds=[(183, None), (None, None), (None, None)],
                              method='highs')
                if res.status != 0:
                    raise RuntimeError(('LP status', i, rho, name, res.status, res.message))
                marg = res.ineqlin.marginals if hasattr(res, 'ineqlin') else None
                sol = find_dual(rows, bs, target, res.x, marg)
                if sol is None:
                    # try with doubled negative marginals sign convention
                    sol = find_dual(rows, bs, target, res.x, None if marg is None else -marg)
                if sol is None:
                    raise RuntimeError(('no exact dual', i, rho, name,
                                        None if marg is None else marg[:10]))
                # exact bound
                val = sum(l * bs[idx] for idx, l in sol)
                if sgn == -1:
                    LB = -val
                    bounds[name] = LB
                else:
                    UB = val
                    bounds[name] = UB
                entry[name] = [[idx, l.numerator, l.denominator] for idx, l in sol]
            LBp, UBp = bounds['min_p'], bounds['max_p']
            LBq, UBq = bounds['min_q'], bounds['max_q']
            if LBp > UBp or LBq > UBq:
                raise RuntimeError(('bad interval', i, rho, LBp, UBp, LBq, UBq))
            lo_p = -((-LBp.numerator) // LBp.denominator)
            hi_p = UBp.numerator // UBp.denominator
            lo_q = -((-LBq.numerator) // LBq.denominator)
            hi_q = UBq.numerator // UBq.denominator
            ncand = 0
            found = []
            for p in range(lo_p, hi_p + 1):
                for q in range(lo_q, hi_q + 1):
                    ncand += 1
                    if M.strict_m_feasible(cons, rho, mode, p, q):
                        found.append((p, q))
            entry['info'] = {'LBp': [LBp.numerator, LBp.denominator],
                             'UBp': [UBp.numerator, UBp.denominator],
                             'LBq': [LBq.numerator, LBq.denominator],
                             'UBq': [UBq.numerator, UBq.denominator],
                             'ncand': ncand}
            entries.append(entry)
            if found:
                survivors.append((i, rho, mode, found))
            stats[('cand', ncand)] = stats.get(('cand', ncand), 0) + 1
        if (i + 1) % 25 == 0:
            print('done rec', i + 1, 'entries', len(entries), 'survivors', len(survivors),
                  flush=True)
    out = {'Q': 9, 'prof': 2, 'nentries': len(entries), 'entries': entries,
           'survivors': survivors}
    with open(os.path.join(HERE, 'certs', 'dual_bounds_q9p2.json'), 'w') as f:
        json.dump(out, f)
    print('TOTAL entries', len(entries), 'survivors', len(survivors))
    print('candidate count distribution:', sorted(stats.items())[:20])
    if survivors:
        print('SURVIVORS:', survivors[:20])


if __name__ == '__main__':
    main()
