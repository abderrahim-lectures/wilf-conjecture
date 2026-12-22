#!/usr/bin/env python3
"""Exact dual repair for one (profile, Farey cell) record.

Solves the cell relaxation's primal LP with HiGHS (float oracle only), solves
the optimal basis exactly over Q (exact_basis.sparse_solve), then greedily
repairs any residual exact infeasibilities in Fraction arithmetic (choosing
the min-cost increasing row).  The resulting y (y_i <= 0, A^T y <= c) is
written as one JSONL record only after it passes BOTH the generator-side
exact check (m1_gen_certs.verify_cell_dual) and the independent verifier
check (verify_q.check_cell_full).
"""
import sys, os, json, argparse
from fractions import Fraction as F
from math import gcd
import numpy as np
import highspy
from scipy.sparse import csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/homology-resolutions-3'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-general-q10/q11_q12'))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import m1_gen_certs as G
import model_free as MF
import models_Q as MQ
import exact_basis as EB
import verify_q as VQ


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--p', required=True, help='comma-separated profile')
    ap.add_argument('--lam', required=True)
    ap.add_argument('--mu', required=True)
    ap.add_argument('--op', type=int, required=True)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    q = a.q
    p = tuple(int(x) for x in a.p.split(','))
    lam = F(a.lam); mu = F(a.mu); op = bool(a.op)
    n = sum(p)
    assert len(p) == q - 2 and p[0] >= 1
    shift = F(MF.Phi(q, n) - MF.Bfun(q, n))
    target = F(-1) - shift
    cm = MQ.base_model(p, lam, mu, op, q, cache=MQ.profile_cache(p, q))
    rows = cm['rows']; N = cm['N']; M = len(rows); c = cm['c']; const = F(cm['const'])
    data = []; ri = []; ci = []; rup = np.zeros(M)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            if v != 0:
                ri.append(i); ci.append(k); data.append(float(v))
        rup[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(M, N)); Ac = A.tocsc()
    lp = highspy.HighsLp(); lp.num_col_ = N; lp.num_row_ = M
    lp.col_cost_ = np.array([float(x) for x in c])
    lp.col_lower_ = np.zeros(N); lp.col_upper_ = np.full(N, 1e30)
    lp.row_lower_ = np.full(M, -1e30); lp.row_upper_ = rup
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Ac.indptr.astype(np.int32)
    lp.a_matrix_.index_ = Ac.indices.astype(np.int32)
    lp.a_matrix_.value_ = Ac.data
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    h.passModel(lp); h.run()
    basis = h.getBasis(); kB = int(highspy.HighsBasisStatus.kBasic)
    cs = [int(v) for v in basis.col_status]; rs = [int(v) for v in basis.row_status]
    T = [j for j in range(N) if cs[j] == kB]; S = [i for i in range(M) if rs[i] != kB]
    assert len(T) == len(S)
    Tpos = {j: ii for ii, j in enumerate(T)}
    rowsM = [None] * len(T); rhs = [None] * len(T)
    for jj, i in enumerate(S):
        d, ub0 = rows[i]
        for j, v in d.items():
            ii = Tpos.get(j)
            if ii is not None:
                if rowsM[ii] is None:
                    rowsM[ii] = {}
                rowsM[ii][jj] = F(v)
    rowsM = [r if r is not None else {} for r in rowsM]
    for ii, j in enumerate(T):
        rhs[ii] = F(c[j])
    try:
        sol = EB.sparse_solve(rowsM, rhs)
        z = [F(0)] * M
        okz = True
        for jj, i in enumerate(S):
            val = sol[jj]
            if val > 0:
                okz = False
            if val != 0:
                z[i] = -val
        if not okz:
            z = [F(0)] * M
    except Exception:
        z = [F(0)] * M
    # exact feasibility bookkeeping and greedy repair
    ubf = [F(u) for d, u in rows]
    slack = [F(x) for x in c]
    posrows = [[] for _ in range(N)]
    for i, (d, u) in enumerate(rows):
        for k, aa in d.items():
            if aa > 0:
                posrows[k].append((i, F(aa)))
        if z[i]:
            for k, aa in d.items():
                slack[k] += z[i] * F(aa)
    obj = sum(z[i] * ubf[i] for i in range(M) if z[i])
    for it in range(50000):
        bad = [k for k in range(N) if slack[k] < 0]
        if not bad:
            break
        k = min(bad, key=lambda kk: slack[kk])
        if not posrows[k]:
            raise SystemExit('no positive row for violated column %d' % k)
        best = None
        for i, aa in posrows[k]:
            delta = (-slack[k]) / aa
            cost = delta * ubf[i]
            if best is None or cost < best[0]:
                best = (cost, i, delta)
        _, i, delta = best
        z[i] += delta
        for kk, aa in rows[i][0].items():
            slack[kk] += delta * F(aa)
        obj += delta * ubf[i]
    assert all(s >= 0 for s in slack), 'repair did not finish'
    D = 1
    for zi in z:
        if zi:
            D = D * zi.denominator // gcd(D, zi.denominator)
    y = []; g = D
    for i, zi in enumerate(z):
        if zi:
            v = -int(zi * D)
            if v:
                y.append([i, v]); g = gcd(g, abs(v))
    D //= g
    y = [[i, v // g] for i, v in y]
    lb = G.verify_cell_dual(cm, [[i, v, D] for i, v in y])
    LB = lb + shift
    assert LB > -1, LB
    ytrip = [[i, v, D] for i, v in y]
    rec = dict(q=q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu), op=int(op),
               y=ytrip, lb=[int(LB.numerator), int(LB.denominator)])
    lb2 = VQ.check_cell_full(rec, q)
    assert lb2 == LB
    with open(a.out, 'w') as f:
        f.write(json.dumps(rec, separators=(',', ':')) + '\n')
    print('REPAIRED q=%d p=%s cell=(%s,%s,%s): support=%d LB=%s (> -1) saved %s'
          % (q, p, lam, mu, op, len(y), LB, a.out))


if __name__ == '__main__':
    main()
