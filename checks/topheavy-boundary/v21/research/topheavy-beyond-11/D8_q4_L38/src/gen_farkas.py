#!/usr/bin/env python3
"""Generator-side model + exact Farkas certificate generator for the
Hilbert/Macaulay feasibility LP of a (q, alpha, profile) signature.

Certificate assertion is exact; floating point (HiGHS via scipy) is used only
to propose dual vectors, every one is re-checked in exact Fraction arithmetic
before being written.
"""
import json, sys, time, gzip
from math import comb
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack


def multiset_count(b, k):
    if k == 0:
        return 1
    if b <= 0:
        return 0
    return comb(b + k - 1, k)


def enumerate_types(q, b):
    """All types tau = multiplicity tuple over active levels u (b_u>0), size r>=2.
    Returns list of (counts_tuple, r, S, lo, hi, cap), sorted by counts_tuple."""
    levels = sorted(u for u, v in b.items() if v > 0)
    out = []

    def rec(i, r, S, n1, cap, counts):
        if i == len(levels):
            if r >= 2:
                c1 = n1 + 1 - r
                lo = max(r, S + min(0, c1), 2)
                hi = min(q, S + r - 1)
                if lo <= hi and cap > 0:
                    ct = tuple((u, k) for u, k in counts if k > 0)
                    out.append((ct, r, S, lo, hi, cap))
            return
        u = levels[i]
        bv = b[u]
        for k in range(0, q + 1):
            nS = S + u * k
            if k > 0 and nS > 2 * q:
                break
            w = multiset_count(bv, k)
            counts.append((u, k))
            rec(i + 1, r + k, nS, n1 + (k if u == 1 else 0), cap * w, counts)
            counts.pop()

    rec(0, 0, 0, 0, 1, [])
    out.sort(key=lambda t: t[0])
    return out


def build_model(q, alpha, p):
    """Returns dict with sparse matrices, ubs, labels, types, vars, n.
    Variables ordered by (type_index, j)."""
    n = sum(p)
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    tys = enumerate_types(q, b)
    vars_ = []  # (ti, j)
    for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
        for j in range(lo, hi + 1):
            vars_.append((ti, j))
    N = len(vars_)
    var_index = {v: i for i, v in enumerate(vars_)}
    # equality rows E:j, j=2..q
    beq = []
    for j in range(2, q):
        beq.append(alpha[j - 1] - p[j - 1])
    beq.append(alpha[q - 1])
    meq = q - 1
    # inequality rows
    row_labels = []
    row_ub = []
    rows_data = []  # list of dict vi->coef

    # C rows
    for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
        d = {}
        for j in range(lo, hi + 1):
            vi = var_index[(ti, j)]
            d[vi] = 1
        row_labels.append(('C', counts))
        row_ub.append(cap)
        rows_data.append(d)

    # D rows
    for r in range(2, q + 1):
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            if tys[ti][1] == r:
                d[vi] = 1
        if d:
            row_labels.append(('D', r))
            row_ub.append(comb(n + r - 2, r))
            rows_data.append(d)

    # Macaulay rows
    pfull = [0] + list(p)
    for w in range(1, q + 1):
        H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
        for r in range(2, q + 1):
            cur = {}
            prev = {}
            for vi, (ti, j) in enumerate(vars_):
                rr = tys[ti][1]
                if rr == r and j <= r + w - 1:
                    cur[vi] = cur.get(vi, 0) + 1
                if rr == r - 1 and j <= r - 1 + w - 1:
                    prev[vi] = prev.get(vi, 0) + 1
            if r == 2:
                if cur:
                    d = {vi: 2 * v for vi, v in cur.items()}
                    row_labels.append(('M2', w))
                    row_ub.append((H1 + 1) * H1)
                    rows_data.append(d)
            else:
                if cur or prev:
                    d = {}
                    for vi, v in cur.items():
                        d[vi] = d.get(vi, 0) + r * v
                    for vi, v in prev.items():
                        d[vi] = d.get(vi, 0) - (H1 + r - 1) * v
                    d = {vi: v for vi, v in d.items() if v != 0}
                    if d:
                        row_labels.append(('M', r, w))
                        row_ub.append(0)
                        rows_data.append(d)

    # equality matrix
    eq_data = []
    for j in range(2, q + 1):
        d = {}
        for vi, (ti, jj) in enumerate(vars_):
            if jj == j:
                d[vi] = 1
        eq_data.append(d)

    return dict(q=q, alpha=alpha, p=p, n=n, b=b, tys=tys, vars_=vars_, N=N,
                beq=beq, meq=meq, row_labels=row_labels, row_ub=row_ub,
                rows_data=rows_data, eq_data=eq_data)


def sparse_rows(rows_data, N):
    if not rows_data:
        return csr_matrix((0, N))
    r, c, v = [], [], []
    for i, d in enumerate(rows_data):
        for j, coef in d.items():
            r.append(i); c.append(j); v.append(float(coef))
    return csr_matrix((v, (r, c)), shape=(len(rows_data), N))


def exact_check_cert(model, y, z):
    """Exact Fraction check of Farkas certificate.
    y: list length meq; z: dict row_index->Fraction >=0.
    Conditions: comb_i = sum_eq y_j*1_{var in eq_j} + sum_rows z_r*coef_{r,i} >=0 for all i,
    and rhs = y·beq + z·ub < 0."""
    N = model['N']
    q = model['q']
    # build coefficients
    coeff = [F(0)] * N
    for j in range(model['meq']):
        yj = y[j]
        if yj:
            for vi, coef in model['eq_data'][j].items():
                coeff[vi] += yj * coef
    for ri, zr in z.items():
        if zr < 0:
            return False, 'negative z'
        for vi, coef in model['rows_data'][ri].items():
            coeff[vi] += zr * coef
    for c in coeff:
        if c < 0:
            return False, 'negative coeff'
    rhs = sum(y[j] * model['beq'][j] for j in range(model['meq']))
    for ri, zr in z.items():
        rhs += zr * model['row_ub'][ri]
    if not (rhs < 0):
        return False, 'rhs not negative'
    return True, rhs


def solve_feasible(model):
    N = model['N']
    if N == 0:
        return all(v == 0 for v in model['beq'])
    Aeq = sparse_rows(model['eq_data'], N)
    beq = np.array(model['beq'], dtype=float)
    Aub = sparse_rows(model['rows_data'], N)
    bub = np.array(model['row_ub'], dtype=float)
    res = linprog(c=np.zeros(N), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                  bounds=(0, None), method='highs')
    return res.status == 0


def farkas_cert(model, max_den=10**9):
    """Solve dual feasibility LP, rationalize, exact-check.
    Returns (y_list, z_dict) or None."""
    N = model['N']
    if N == 0:
        return None
    meq = model['meq']
    mub = len(model['rows_data'])
    Aeq = sparse_rows(model['eq_data'], N)
    Aub = sparse_rows(model['rows_data'], N)
    beq = np.array(model['beq'], dtype=float)
    bub = np.array(model['row_ub'], dtype=float)
    # variables [y+ (meq), y- (meq), z (mub)]
    C1 = hstack([-Aeq.T, Aeq.T, -Aub.T])
    C2 = hstack([csr_matrix(beq.reshape(1, -1)), csr_matrix(-beq.reshape(1, -1)),
                 csr_matrix(bub.reshape(1, -1))])
    cvec = np.zeros(2 * meq + mub)
    res = linprog(cvec, A_ub=C1, b_ub=np.zeros(N), A_eq=C2,
                  b_eq=np.array([-1.0]), bounds=(0, None), method='highs')
    if res.status != 0:
        return None
    yp = res.x[:meq]
    ym = res.x[meq:2 * meq]
    zf = res.x[2 * meq:]
    yf = yp - ym
    # try rationalizations of increasing denominator, also try scaling by a common factor
    for D in [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 50, 100, 300, 1000, 10**4, 10**5, 10**6, 10**8, max_den]:
        y = [F(float(v)).limit_denominator(D) for v in yf]
        z = {}
        ok = True
        for ri, v in enumerate(zf):
            fv = F(float(v)).limit_denominator(D)
            if fv < 0:
                ok = False; break
            if fv != 0:
                z[ri] = fv
        if not ok:
            continue
        good, info = exact_check_cert(model, y, z)
        if good:
            return y, z
    return None


def key_from_row(t, q):
    a = tuple(t[1:q])
    ps = tuple(t[q:2 * q - 2])
    idx = 2 * q - 2
    aq = t[idx + 3]
    p = (a[0] + 1,) + ps
    return (a, p, aq)


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('sigfile')
    ap.add_argument('q', type=int)
    ap.add_argument('out_jsonl')
    ap.add_argument('out_surv_keys')
    ap.add_argument('--maxkeys', type=int, default=0)
    ap.add_argument('--maxden', type=int, default=10**9)
    args = ap.parse_args()
    q = args.q
    keys = {}
    order = []
    for ln in open(args.sigfile):
        t = list(map(int, ln.split()))
        if len(t) < 2 * q + 6:
            continue
        key = key_from_row(t, q)
        if key not in keys:
            keys[key] = 0
            order.append(key)
        keys[key] += 1
    if args.maxkeys:
        order = order[:args.maxkeys]
    print('distinct keys', len(order), flush=True)
    t0 = time.time()
    nfeas = 0
    ncert = 0
    fails = []
    feas_keys = []

    def label_json(lab):
        return [label_to_json(x) for x in lab]

    def label_to_json(x):
        if isinstance(x, tuple):
            return [label_to_json(y) for y in x]
        return x

    with gzip.open(args.out_jsonl, 'wt') as fout:
        for idx, (a, p, aq) in enumerate(order):
            alpha = a + (aq,)
            model = build_model(q, alpha, p)
            cert = farkas_cert(model, max_den=args.maxden)
            if cert is not None:
                y, z = cert
                rec = {
                    'q': q,
                    'alpha': list(a),
                    'p': list(p),
                    'aq': aq,
                    'y': [[v.numerator, v.denominator] for v in y],
                    'zlabel': [[label_to_json(model['row_labels'][ri]), v.numerator, v.denominator]
                               for ri, v in sorted(z.items())],
                }
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n')
                ncert += 1
            else:
                feas = solve_feasible(model)
                if feas:
                    nfeas += 1
                    feas_keys.append((a, p, aq))
                else:
                    fails.append((a, p, aq))
                    print('CERT FAIL', a, p, aq, flush=True)
            if (idx + 1) % 500 == 0:
                print(f'progress {idx+1}/{len(order)} feas={nfeas} cert={ncert} fails={len(fails)} time={time.time()-t0:.1f}s', flush=True)
    print(f'DONE keys={len(order)} feasible={nfeas} certified={ncert} fails={len(fails)} time={time.time()-t0:.1f}s')
    with open(args.out_surv_keys, 'w') as f:
        for a, p, aq in feas_keys:
            f.write(json.dumps({'alpha': list(a), 'p': list(p), 'aq': aq}, separators=(',', ':')) + '\n')
        for a, p, aq in fails:
            f.write(json.dumps({'alpha': list(a), 'p': list(p), 'aq': aq, 'fail': True}, separators=(',', ':')) + '\n')
    print('fails', fails[:5])


if __name__ == '__main__':
    main()
