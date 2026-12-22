#!/usr/bin/env python3
"""Float branch-and-bound test for q=8 bad cases using LP+(C) and x-integrality."""
import sys, time, ast, collections
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q8model import *

EPS = 1e-7

def solve_node(model, fixed):
    """fixed: dict var index -> value (for z binary or x integer lower/upper).
    We support fixing variables to exact value; x branching on cap1 uses 0/1.
    Returns (val, xvec, duals) or None if infeasible."""
    N = len(model['c']); M = len(model['rows'])
    keep = [i for i in range(N) if i not in fixed]
    pos = {old: new for new, old in enumerate(keep)}
    c = np.array([float(model['c'][i]) for i in keep])
    const = float(model['const'])
    # adjust const and bounds
    for old, v in fixed.items():
        const += float(model['c'][old]) * v
    A_rows = []; b_rows = []
    for d, ub in model['rows']:
        r = float(ub)
        dd = {}
        for old, v in d.items():
            if old in fixed:
                r -= float(v) * fixed[old]
            else:
                dd[pos[old]] = float(v)
        if dd:
            A_rows.append(dd); b_rows.append(r)
        else:
            if r < -1e-9:
                return None, None, None
    nk = len(keep)
    if nk == 0:
        return const, np.array([]), np.array([])
    A = np.zeros((len(A_rows), nk)); b = np.array(b_rows)
    for i, dd in enumerate(A_rows):
        for k, v in dd.items(): A[i, k] = v
    bounds = []
    for old in keep:
        if old >= model['N']:  # z
            bounds.append((0, 1))
        else:
            bounds.append((0, None))
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
    if not res.success:
        return None, None, None
    val = const + res.fun
    xfull = np.zeros(N)
    for j, old in enumerate(keep): xfull[old] = res.x[j]
    for old, v in fixed.items(): xfull[old] = v
    # duals: ineqlin.marginals correspond to A_rows
    return val, xfull, res.ineqlin.marginals

def bb(model, maxnodes=20000, branch_on_x=True):
    """Branch on z binary and (optionally) x integrality (cap1 fix 0/1)."""
    root_fixed = {}
    stack = [root_fixed]
    nodes = 0; leaves = 0; maxdepth = 0
    tree_nodes = 0
    while stack:
        fixed = stack.pop()
        nodes += 1
        val, x, dual = solve_node(model, fixed)
        if val is None or val > -1 + 1e-7:
            leaves += 1
            continue
        if len(fixed) > maxdepth: maxdepth = len(fixed)
        # find fractional variable to branch
        cand = None; best = 0.0
        # z variables first? prioritize fractional z
        for i in range(model['N'], model['TOT']):
            if i in fixed: continue
            v = x[i]
            frac = abs(v - round(v))
            if frac > 1e-6:
                score = min(v, 1 - v)
                if score > best:
                    best = score; cand = ('z', i, v)
        if cand is None and branch_on_x:
            for i in range(model['N']):
                if i in fixed: continue
                cap = None  # cap determined by type rows, but integrality general
                v = x[i]
                frac = abs(v - round(v))
                if frac > 1e-6:
                    score = min(v - np.floor(v), np.ceil(v) - v)
                    if score > best:
                        best = score; cand = ('x', i, v)
        if cand is None:
            print('STRANGE: no fractional candidate but val<=-1', val)
            leaves += 1; continue
        kind, i, v = cand
        if kind == 'z':
            stack.append({**fixed, i: 0})
            stack.append({**fixed, i: 1})
        else:
            fl = np.floor(v); ce = np.ceil(v)
            # for now only cap1 x variables (fl=0, ce=1); we fix 0 or 1
            stack.append({**fixed, i: int(fl)})
            stack.append({**fixed, i: int(ce)})
        if nodes > maxnodes:
            print('MAXNODES EXCEEDED'); return None
    return nodes, leaves, maxdepth

if __name__ == '__main__':
    cases = [
        ((3,0,0,0,0,0), F(0), F(0), False),
        ((4,0,0,0,0,0), F(0), F(0), False),
        ((5,0,0,0,0,0), F(0), F(0), False),
        ((6,0,0,0,0,0), F(0), F(0), False),
        ((2,1,0,0,0,0), F(0), F(1,7), True),
        ((3,1,0,0,0,0), F(0), F(1,7), True),
        ((4,1,0,0,0,0), F(0), F(1,7), True),
        ((5,1,0,0,0,0), F(0), F(1,7), True),
        ((1,2,0,0,0,0), F(1,4), F(2,7), True),
        ((1,3,0,0,0,0), F(1,4), F(2,7), True),
        ((2,2,0,0,0,0), F(1,4), F(2,7), True),
        ((3,2,0,0,0,0), F(0), F(1,7), True),
        ((6,1,0,0,0,0), F(0), F(1,7), True),
    ]
    for p, lam, mu, op in cases:
        m = build_model(p, lam, mu, op, with_C=True)
        t0 = time.time()
        r = bb(m, maxnodes=5000, branch_on_x=True)
        print(p, lam, mu, op, '->', r, 'time %.2f' % (time.time() - t0), flush=True)
