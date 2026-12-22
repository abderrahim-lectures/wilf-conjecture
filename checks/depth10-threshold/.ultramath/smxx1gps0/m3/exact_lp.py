#!/usr/bin/env python3
"""Exact primal reconstruction from a HiGHS simplex basis + exact LP audit.

Given a rational LP model  min const + c^T x  s.t. A x <= b, x >= 0,
solve with HiGHS only to obtain a basis, then reconstruct the primal
vertex x in exact Fraction arithmetic by solving the active equations
A_{S,T} x_T = b_S.  Verify primal feasibility and that the dual
certificate value equals the primal objective (strong duality => exact
LP optimum).  No floating point is used in any assertion.
"""
from fractions import Fraction as F
import numpy as np
import highspy
from scipy.sparse import csr_matrix
from math import comb

def solve_linear_exact(rows, rhs, ncols):
    """Solve (possibly overdetermined) exact linear system rows x = rhs.

    rows: list of dict {col: Fraction/int}; rhs: list of Fraction/int.
    Returns solution list length ncols or raises ArithmeticError.
    """
    R = [dict((j, F(v)) for j, v in row.items() if v != 0) for row in rows]
    bb = [F(v) for v in rhs]
    m = len(R)
    pivots = []  # (row_index, col)
    used_rows = set()
    # column-wise Gaussian elimination
    for col in range(ncols):
        piv = None
        for i in range(m):
            if i not in used_rows and R[i].get(col, F(0)) != 0:
                piv = i; break
        if piv is None:
            continue
        # normalize pivot row
        pv = R[piv][col]
        R[piv] = {j: v / pv for j, v in R[piv].items()}
        bb[piv] /= pv
        # eliminate column from all other rows
        for i in range(m):
            if i == piv:
                continue
            fac = R[i].get(col, F(0))
            if fac == 0:
                continue
            for j, v in R[piv].items():
                nv = R[i].get(j, F(0)) - fac * v
                if nv:
                    R[i][j] = nv
                else:
                    R[i].pop(j, None)
            bb[i] -= fac * bb[piv]
        used_rows.add(piv)
        pivots.append((piv, col))
    # check consistency
    for i in range(m):
        if not R[i] and bb[i] != 0:
            raise ArithmeticError(('inconsistent system', i, bb[i]))
    if len(pivots) < ncols:
        raise ArithmeticError(('underdetermined', len(pivots), ncols))
    sol = [F(0)] * ncols
    for piv, col in pivots:
        # row has pivot 1 and other pivot columns eliminated; free cols are 0
        sol[col] = bb[piv]
    return sol

def highs_basis(model):
    rows = model['rows']; N = model['N']; M = len(rows)
    data = []; ri = []; ci = []; rup = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            if v != 0:
                ri.append(i); ci.append(k); data.append(float(v))
        rup[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    lp = highspy.HighsLp()
    lp.num_col_ = N; lp.num_row_ = M
    lp.col_cost_ = c
    lp.col_lower_ = np.zeros(N)
    lp.col_upper_ = np.full(N, 1e30)
    lp.row_lower_ = np.full(M, -1e30)
    lp.row_upper_ = rup
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('presolve', 'off')
    h.passModel(lp)
    h.run()
    basis = h.getBasis()
    kB = int(highspy.HighsBasisStatus.kBasic)
    cs = [int(v) for v in basis.col_status]
    rs = [int(v) for v in basis.row_status]
    return [j for j in range(N) if cs[j] == kB], [i for i in range(M) if rs[i] != kB], h

def exact_primal_from_basis(model, verbose=False):
    N = model['N']; rows = model['rows']; M = len(rows)
    if N == 0:
        return [], F(0) + model['const']
    T, S, h = highs_basis(model)
    Tpos = {j: k for k, j in enumerate(T)}
    eq_rows = []; eq_rhs = []
    for i in S:
        d, ub = rows[i]
        eq_rows.append({Tpos[j]: F(v) for j, v in d.items() if j in Tpos})
        eq_rhs.append(F(ub))
    xT = solve_linear_exact(eq_rows, eq_rhs, len(T)) if T else []
    x = [F(0)] * N
    for j, val in zip(T, xT):
        x[j] = val
    # exact feasibility
    for j, val in enumerate(x):
        if val < 0:
            raise ArithmeticError(('negative primal', j, val))
    for i, (d, ub) in enumerate(rows):
        s = sum((F(v) * x[j] for j, v in d.items()), F(0))
        if s > ub:
            raise ArithmeticError(('row violated', i, s, ub))
    obj = model['const'] + sum((model['c'][j] * x[j] for j in range(N)), F(0))
    # also compute dual from basis for information (optional)
    return x, obj

def exact_dual_from_basis(model):
    """Reconstruct exact dual y_S from HiGHS basis; verify dual feasibility."""
    N = model['N']; rows = model['rows']; M = len(rows)
    if N == 0:
        return [], F(0) + model['const']
    T, S, h = highs_basis(model)
    assert len(T) == len(S), (len(T), len(S))
    Tpos = {j: k for k, j in enumerate(T)}
    # equations indexed by j in T: sum_{i in S} A[i,j] y_i = c_j
    eq_rows = []
    for j in T:
        row = {}
        for kk, i in enumerate(S):
            d, _ = rows[i]
            if j in d:
                row[kk] = F(d[j])
        eq_rows.append(row)
    rhs = [F(model['c'][j]) for j in T]
    yS = solve_linear_exact(eq_rows, rhs, len(S)) if S else []
    y = [F(33)] * M  # sentinel
    for i in range(M):
        y[i] = F(0)
    for kk, i in enumerate(S):
        y[i] = yS[kk]
    # verify y <= 0 and A^T y <= c
    for i in range(M):
        if y[i] > 0:
            raise ArithmeticError(('positive dual', i, y[i]))
    for j in range(N):
        acc = F(0)
        for i, (d, _) in enumerate(rows):
            if j in d:
                acc += d[j] * y[i]
        if acc > model['c'][j]:
            raise ArithmeticError(('dual infeasible', j, acc, model['c'][j]))
    lb = model['const'] + sum((rows[i][1] * y[i] for i in range(M)), F(0))
    return y, lb

if __name__ == '__main__':
    import sys, os, json, gzip, time
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from core import build_model, check_dual
    from pathlib import Path
    ROOT = Path(__file__).resolve().parents[3]
    PRIOR = ROOT / '.ultramath' / 'smxwy35aq' / 'm4'
    # quick test on one cert
    with gzip.open(PRIOR / 'certs' / 'type_q10_n3.jsonl.gz', 'rt') as f:
        found = None
        for line in f:
            r = json.loads(line)
            if r['p'] == [1, 2, 0, 0, 0, 0, 0, 0, 0]:
                found = r; break
    p = tuple(found['p']); q = found['q']
    m = build_model(p, q)
    lb = check_dual(m, found['y'], F(found['lb'][0], found['lb'][1]))
    t0 = time.time()
    x, obj = exact_primal_from_basis(m)
    print('test profile', p, 'lb', lb, 'primal obj', obj, 'equal', obj == lb,
          'time', time.time() - t0)
