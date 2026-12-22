#!/usr/bin/env python3
"""Floating-point HiGHS oracle + exact rationalization of duals."""
import numpy as np
import highspy
from scipy.sparse import csr_matrix
from fractions import Fraction as F
import q10_base as B

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

def solve_float(model):
    rows = model['rows']; N = model['N']; M = len(rows)
    if N == 0:
        return float(model['const']), np.zeros(M)
    data = []; ri = []; ci = []; ub = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            if v != 0:
                ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    lp = highspy.HighsLp()
    lp.num_col_ = N; lp.num_row_ = M
    lp.col_cost_ = c; lp.col_lower_ = np.zeros(N); lp.col_upper_ = np.full(N, 1e30)
    lp.row_lower_ = np.full(M, -1e30); lp.row_upper_ = ub
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = A.indptr.astype(np.int32)
    lp.a_matrix_.index_ = A.indices.astype(np.int32)
    lp.a_matrix_.value_ = A.data
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.passModel(lp); h.run()
    try:
        sol = h.getSolution()
        val = h.getObjectiveValue()
        marg = np.array(sol.row_dual)
    except Exception:
        return None, None
    return float(model['const']) + float(val), marg

def rationalize(model, marg, target=F(-1)):
    M = len(model['rows'])
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    for D in DENS:
        y = []
        ok = True
        for i, v in enumerate(raw):
            if v == 0.0: continue
            if v > 1e-9:
                ok = False; break
            q = F(v).limit_denominator(D)
            if q > 0: q = F(0)
            if q != 0:
                y.append([i, int(q.numerator), int(q.denominator)])
        if not ok: continue
        try:
            lb = B.verify_dual(model, [(i, n, d) for i, n, d in y], target)
            return y, lb
        except AssertionError:
            continue
    return None, None
