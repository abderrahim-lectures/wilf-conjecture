#!/usr/bin/env python3
"""Branch-and-bound certificate generator for q=8 bad cases using LP+(C)
and x-integrality (only where needed). Produces exact rational tree certs."""
import sys, json, time, os
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
sys.path.insert(0, 'scripts')
from q8model import build_model

DENS = (10**3, 10**4, 10**5, 10**6, 10**7, 10**9, 10**12)

def xcaps(model):
    caps = []
    for ti, j in model['vars']:
        caps.append(model['types'][ti][2])
    return caps

def solve_node_float(model, fixed):
    """Return (val, xfull) or (None,None) if infeasible."""
    N = len(model['c']); M = len(model['rows'])
    keep = [i for i in range(N) if i not in fixed]
    pos = {old: new for new, old in enumerate(keep)}
    # objective constant includes fixed variable objective contributions
    const = F(model['const'])
    for old, v in fixed.items():
        const += model['c'][old] * v
    # adjust rows
    A_rows = []; b_rows = []
    for d, ub in model['rows']:
        r = F(ub); dd = {}
        for old, v in d.items():
            if old in fixed:
                r -= v * fixed[old]
            else:
                dd[pos[old]] = v
        if dd:
            A_rows.append(dd); b_rows.append(r)
        else:
            if r < 0:
                return None, None  # infeasible (exact integer/rational rows)
    nk = len(keep)
    if nk == 0:
        return float(const), np.zeros(N)
    c = np.array([float(model['c'][i]) for i in keep])
    A = np.zeros((len(A_rows), nk)); b = np.array([float(r) for r in b_rows])
    for i, dd in enumerate(A_rows):
        for k, v in dd.items(): A[i, k] = float(v)
    bounds = [(0, None)] * nk
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
    if not res.success:
        return None, None
    xf = np.zeros(N)
    for j, old in enumerate(keep): xf[old] = res.x[j]
    for old, v in fixed.items(): xf[old] = v
    return float(const) + res.fun, xf

def exact_check_node(model, fixed, y):
    """Verify weak duality at node with fixed vars. y: list of F length M."""
    N = len(model['c']); M = len(model['rows'])
    c = model['c']
    for yi in y:
        if yi > 0: return None, 'sign'
    # dual feasibility on all free variables
    acc = [F(0)] * N
    for i, yi in enumerate(y):
        if yi == 0: continue
        d, ub = model['rows'][i]
        for k, v in d.items():
            acc[k] += yi * v
    for k in range(N):
        if k in fixed: continue
        if acc[k] > c[k]: return None, ('infeas', k, acc[k], c[k])
    # compute lower bound
    lb = F(model['const'])
    for k, v in fixed.items():
        lb += c[k] * v
    for i, yi in enumerate(y):
        if yi == 0: continue
        d, ub = model['rows'][i]
        rhs = F(ub)
        for k, v in d.items():
            if k in fixed: rhs -= v * fixed[k]
        lb += yi * rhs
    return lb, None

def rationalize_dual(model, fixed, marg):
    if marg is None: return None, None
    M = len(model['rows'])
    for den in DENS:
        y = [F(0)] * M
        for i, v in enumerate(marg):
            if abs(v) > 1e-11:
                y[i] = F(float(v)).limit_denominator(den)
        lb, err = exact_check_node(model, fixed, y)
        if lb is not None and lb > -1:
            return y, lb
    return None, None

def get_float_dual(model, fixed):
    """Solve float LP and return marginals on original rows."""
    N = len(model['c']); M = len(model['rows'])
    keep = [i for i in range(N) if i not in fixed]
    pos = {old: new for new, old in enumerate(keep)}
    const = F(model['const'])
    for old, v in fixed.items(): const += model['c'][old] * v
    A_rows = []; b_rows = []; rowidx = []
    for ri, (d, ub) in enumerate(model['rows']):
        r = F(ub); dd = {}
        for old, v in d.items():
            if old in fixed: r -= v * fixed[old]
            else: dd[pos[old]] = v
        if dd:
            A_rows.append(dd); b_rows.append(r); rowidx.append(ri)
    nk = len(keep)
    if nk == 0:
        return float(const), np.zeros(N), None
    c = np.array([float(model['c'][i]) for i in keep])
    A = np.zeros((len(A_rows), nk)); b = np.array([float(r) for r in b_rows])
    for i, dd in enumerate(A_rows):
        for k, v in dd.items(): A[i, k] = float(v)
    bounds = [(0, None)] * nk
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
    if not res.success:
        return None, None, None
    xf = np.zeros(N)
    for j, old in enumerate(keep): xf[old] = res.x[j]
    for old, v in fixed.items(): xf[old] = v
    marg_full = np.zeros(M)
    if res.ineqlin is not None and res.ineqlin.marginals is not None:
        for newi, ri in enumerate(rowidx):
            marg_full[ri] = res.ineqlin.marginals[newi]
    return float(const) + res.fun, xf, marg_full

def build_tree(model, fixed=None, nodes_counter=None, verbose=False):
    if fixed is None: fixed = {}
    if nodes_counter is not None: nodes_counter[0] += 1
    val, xf, marg = get_float_dual(model, fixed)
    if val is None:
        # infeasible node: try to get exact Farkas certificate using dual of feasibility LP?
        # We can certify by solving LP max 0? For now use a tiny feasibility phase with scipy and record special LEAF_INFEAS marker with float rhs violation; exact Farkas to be built.
        return ['INFEAS_FLOAT'], None
    # Try exact leaf if float suggests > -1 or even if slightly below
    if val > -1 - 1e-6:
        y, lb = rationalize_dual(model, fixed, marg)
        if y is not None:
            return ['LEAF', [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]], lb
    # choose branch variable
    N = model['N']; TOT = model['TOT']
    best = None; bestscore = 0.0; kind = None
    for i in range(N, TOT):
        if i in fixed: continue
        v = xf[i]; score = min(v, 1.0 - v)
        if score > 1e-6 and score > bestscore:
            bestscore = score; best = i; kind = 'z'
    if best is None:
        caps = xcaps(model)
        for i in range(N):
            if i in fixed: continue
            v = xf[i]
            fl = np.floor(v); ce = np.ceil(v)
            score = min(v - fl, ce - v)
            if score > 1e-6 and score > bestscore:
                # only support cap<=1 binary branching for now
                if caps[i] > 1:
                    raise RuntimeError(('x cap>1 branch needed', i, caps[i], v, model['p']))
                bestscore = score; best = i; kind = 'x'
    if best is None:
        # all z and x integral; if val <= -1 then integral solution violates? check exact
        y, lb = rationalize_dual(model, fixed, marg)
        if y is not None and lb > -1:
            return ['LEAF', [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]], lb
        raise RuntimeError(('no fractional var and exact lb<=-1', val, lb, model['p'], fixed))
    left = build_tree(model, {**fixed, best: 0}, nodes_counter, verbose)
    right = build_tree(model, {**fixed, best: 1}, nodes_counter, verbose)
    return ['BRANCH', best, left[0], right[0]], min(left[1] if left[1] is not None else F(10**9),
                                                    right[1] if right[1] is not None else F(10**9))

def verify_tree_exact(model, tree, fixed=None, depth=0):
    """Exact verification; returns min lower bound over leaves."""
    if fixed is None: fixed = {}
    kind = tree[0]
    if kind == 'LEAF':
        y = [F(0)] * len(model['rows'])
        for i, num, den in tree[1]:
            y[i] = F(num, den)
        lb, err = exact_check_node(model, fixed, y)
        if lb is None:
            raise AssertionError(('leaf infeasible dual', err, fixed))
        if lb <= -1:
            raise AssertionError(('leaf bound <= -1', lb, fixed))
        return lb
    if kind == 'BRANCH':
        i = tree[1]
        assert i not in fixed
        # validate branch domain
        if i >= model['N']:
            pass  # z binary
        else:
            caps = xcaps(model)
            assert caps[i] <= 1, ('x branch cap>1', i, caps[i])
        l = verify_tree_exact(model, tree[2], {**fixed, i: 0}, depth + 1)
        r = verify_tree_exact(model, tree[3], {**fixed, i: 1}, depth + 1)
        return min(l, r)
    raise AssertionError(('bad node', kind))

def main():
    bad = []
    for fn in ['certs/q8_lp_bad_n3_5.json', 'certs/q8_lp_bad_n6_8.json']:
        for line in open(fn):
            if line.strip(): bad.append(json.loads(line))
    print('bad cases', len(bad), flush=True)
    t0 = time.time()
    out = []
    for bi, b in enumerate(bad):
        p = tuple(b['p']); lam = F(b['lam']); mu = F(b['mu']); op = bool(b['op'])
        m = build_model(p, lam, mu, op, with_C=True)
        cnt = [0]
        t1 = time.time()
        tree, lb = build_tree(m, {}, cnt)
        lb2 = verify_tree_exact(m, tree)
        rec = dict(n=m['n'], p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                   tree=tree)
        out.append(rec)
        print(f'{bi+1}/{len(bad)} {p} {lam} {mu} {int(op)} nodes={cnt[0]} lb={lb2} time={time.time()-t1:.2f}', flush=True)
    json.dump(out, open('certs/q8_trees.json', 'w'))
    print('DONE', len(out), 'trees time %.1f' % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
