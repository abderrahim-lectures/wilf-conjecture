#!/usr/bin/env python3
"""Exact rational dual reconstruction from a HiGHS simplex basis (no rounding).

Given an exact-fraction model (rows A x <= b, bounds as in gen_certs.model_bounds),
solve the LP with HiGHS float, extract a basis, solve the basis equations
A[S,T]^T y_S = c_T exactly over Q by sparse Gaussian elimination, and verify
the dual vector with models.verify_dual.
"""
from fractions import Fraction as F
import numpy as np
import highspy
from scipy.sparse import csr_matrix
import models

def sparse_solve(rows, rhs):
    n = len(rows)
    R = [{j: (v if isinstance(v, F) else F(v)) for j, v in row.items() if v != 0} for row in rows]
    b = [v if isinstance(v, F) else F(v) for v in rhs]
    col_rows = [set() for _ in range(n)]
    for i, row in enumerate(R):
        for j in row: col_rows[j].add(i)
    pivrows = []; pivcols = []; used_rows = set()
    for col in range(n):
        cand = [r for r in col_rows[col] if r not in used_rows]
        if not cand:
            raise ArithmeticError(('singular column', col))
        piv = min(cand, key=lambda r: len(R[r]))
        used_rows.add(piv); pivrows.append(piv); pivcols.append(col)
        pv = R[piv][col]
        inv = F(1) / pv
        prow2 = {j: v * inv for j, v in R[piv].items()}
        b[piv] *= inv
        R[piv] = prow2
        for r in list(col_rows[col]):
            if r == piv or r in used_rows: continue
            fac = R[r].get(col, F(0))
            if fac == 0: continue
            rr = R[r]
            for j, v in prow2.items():
                nv = rr.get(j, F(0)) - fac * v
                if nv:
                    if j not in rr: col_rows[j].add(r)
                    rr[j] = nv
                else:
                    if j in rr:
                        del rr[j]; col_rows[j].discard(r)
            b[r] -= fac * b[piv]
    sol = [F(0)] * n
    for k in range(n - 1, -1, -1):
        col = pivcols[k]; prow = R[pivrows[k]]
        val = b[pivrows[k]]
        for j, v in prow.items():
            if j != col: val -= v * sol[j]
        sol[col] = val
    return sol

def exact_basis_cert(model, bounds):
    rows = model['rows']; N = model['N']; M = len(rows)
    data = []; ri = []; ci = []; rup = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            if v != 0:
                ri.append(i); ci.append(k); data.append(float(v))
        rup[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N))
    c = np.array([float(x) for x in model['c']])
    lb = np.array([-1e30 if l is None else float(l) for l, u in bounds])
    ubv = np.array([1e30 if u is None else float(u) for l, u in bounds])
    lp = highspy.HighsLp()
    lp.num_col_ = N; lp.num_row_ = M
    lp.col_cost_ = c; lp.col_lower_ = lb; lp.col_upper_ = ubv
    lp.row_lower_ = np.full(M, -1e30); lp.row_upper_ = rup
    Ac = A.tocsc()
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Ac.indptr.astype(np.int32)
    lp.a_matrix_.index_ = Ac.indices.astype(np.int32)
    lp.a_matrix_.value_ = Ac.data
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.passModel(lp); h.run()
    basis = h.getBasis()
    kBasic = int(highspy.HighsBasisStatus.kBasic)
    cs = [int(v) for v in basis.col_status]
    rs = [int(v) for v in basis.row_status]
    T = [j for j in range(N) if cs[j] == kBasic]
    S = [i for i in range(M) if rs[i] != kBasic]
    if len(T) != len(S):
        raise ArithmeticError(('basis size mismatch', len(T), len(S)))
    Tpos = {j: ii for ii, j in enumerate(T)}
    rowsM = [None] * len(T); rhs = [None] * len(T)
    for jj, i in enumerate(S):
        d, ub0 = rows[i]
        for j, v in d.items():
            ii = Tpos.get(j)
            if ii is not None:
                if rowsM[ii] is None: rowsM[ii] = {}
                rowsM[ii][jj] = F(v)
    rowsM = [r if r is not None else {} for r in rowsM]
    for ii, j in enumerate(T): rhs[ii] = F(model['c'][j])
    sol = sparse_solve(rowsM, rhs)
    y = []
    for jj, i in enumerate(S):
        val = sol[jj]
        if val > 0:
            raise AssertionError(('basis dual positive', i, val))
        if val != 0:
            y.append([int(i), int(val.numerator), int(val.denominator)])
    lb_exact = models.verify_dual(model, [(i, n, d) for i, n, d in y], F(-1))
    return y, lb_exact
