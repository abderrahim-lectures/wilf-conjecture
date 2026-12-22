#!/usr/bin/env python3
"""Independent exact-rational verification of the q=8 all-profile bound
W_0(S) >= Phi_8(n) for 3 <= n <= 8 and p_7 = 0.

Every finite claim is checked with fractions.Fraction (no floating point):
  * 61466 LP dual certificates for the type/level/band relaxation;
  * 58 branch trees (binary z-supports for (C), and x-integrality where
    needed) whose leaves carry LP dual certificates.
Also checks exact coverage of all profiles and all 36 alpha-cells.
"""
import sys, json, time, os
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'scripts'))
from q8model import build_model, all_profiles, cell_list, Q

def verify_lp(model, y_pairs, target=F(-1)):
    N = len(model['c']); M = len(model['rows'])
    y = [F(0)] * M
    for i, num, den in y_pairs:
        if not (0 <= i < M): raise AssertionError(('row index', i, M))
        y[i] = F(num, den)
    acc = [F(0)] * N
    dual = F(0)
    for i, yi in enumerate(y):
        if yi == 0: continue
        if yi > 0: raise AssertionError(('dual sign', i, yi))
        d, ub = model['rows'][i]
        for k, v in d.items():
            acc[k] += yi * v
        dual += yi * ub
    c = model['c']
    for k in range(N):
        if acc[k] > c[k]:
            raise AssertionError(('dual infeasible', k, acc[k], c[k]))
    lb = model['const'] + dual
    if lb <= target:
        raise AssertionError(('bound not > -1', lb))
    return lb

def xcaps(model):
    return [model['types'][ti][2] for ti, j in model['vars']]

def verify_leaf(model, fixed, y_pairs, target=F(-1)):
    N = len(model['c']); M = len(model['rows'])
    c = model['c']
    y = [F(0)] * M
    for i, num, den in y_pairs:
        if not (0 <= i < M): raise AssertionError(('row index', i, M))
        y[i] = F(num, den)
    for yi in y:
        if yi > 0: raise AssertionError(('dual sign', yi))
    # dual feasibility on free vars
    acc = [F(0)] * N
    for i, yi in enumerate(y):
        if yi == 0: continue
        d, ub = model['rows'][i]
        for k, v in d.items():
            acc[k] += yi * v
    for k in range(N):
        if k in fixed: continue
        if acc[k] > c[k]:
            raise AssertionError(('node dual infeasible', k, acc[k], c[k]))
    # exact objective lower bound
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
    if lb <= target:
        raise AssertionError(('node bound not > -1', lb, fixed))
    return lb

def verify_tree(model, tree, fixed=None, caps=None):
    if fixed is None: fixed = {}
    if caps is None: caps = xcaps(model)
    kind = tree[0]
    if kind == 'LEAF':
        return verify_leaf(model, fixed, tree[1])
    if kind == 'BRANCH':
        i = tree[1]
        if i in fixed: raise AssertionError(('repeated branch', i))
        if not (0 <= i < model['TOT']): raise AssertionError(('bad branch var', i))
        if i < model['N']:
            # x integrality branch requires x integer and upper bound <= 1
            if caps[i] > 1:
                raise AssertionError(('x branch with cap>1', i, caps[i]))
        l = verify_tree(model, tree[2], {**fixed, i: 0}, caps)
        r = verify_tree(model, tree[3], {**fixed, i: 1}, caps)
        return min(l, r)
    raise AssertionError(('bad tree node', kind))

def main():
    base = sys.argv[1] if len(sys.argv) > 1 else '.'
    lp_files = [os.path.join(base, 'certs/q8_lp_n3_5.jsonl'),
                os.path.join(base, 'certs/q8_lp_n6_8.jsonl')]
    tree_file = os.path.join(base, 'certs/q8_trees.json')
    expected = set()
    for n in range(3, 9):
        for p in all_profiles(n):
            for lam, mu, op in cell_list():
                expected.add((tuple(p), str(lam), str(mu), int(op)))
    seen = {}
    t0 = time.time()
    minlp = None; nlp = 0
    for fn in lp_files:
        for line in open(fn):
            if not line.strip(): continue
            rec = json.loads(line)
            p = tuple(rec['p']); key = (p, rec['lam'], rec['mu'], int(rec['op']))
            if key in seen: raise AssertionError(('duplicate', key))
            lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
            m = build_model(p, lam, mu, op, with_C=False)
            lb = verify_lp(m, rec['y'])
            seen[key] = ('lp', lb)
            nlp += 1
            if minlp is None or lb < minlp[0]:
                minlp = (lb, key)
    trees = json.load(open(tree_file))
    ntree = 0; mintree = None; minleaf = None
    for rec in trees:
        p = tuple(rec['p']); key = (p, rec['lam'], rec['mu'], int(rec['op']))
        if key in seen: raise AssertionError(('duplicate tree key', key))
        lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
        m = build_model(p, lam, mu, op, with_C=True)
        lb = verify_tree(m, rec['tree'])
        seen[key] = ('tree', lb)
        ntree += 1
        if mintree is None or lb < mintree[0]:
            mintree = (lb, key)
    missing = expected - set(seen)
    extra = set(seen) - expected
    if missing: raise AssertionError(('missing cases', len(missing), list(missing)[:5]))
    if extra: raise AssertionError(('extra cases', len(extra), list(extra)[:5]))
    print('EXACT VERIFICATION PASSED')
    print('cases:', len(expected), 'lp:', nlp, 'trees:', ntree)
    print('min LP lower bound:', minlp)
    print('min(tree) lower bound:', mintree)
    print('min(LP margin+1):', minlp[0] + 1)
    print('min(tree margin+1):', mintree[0] + 1)
    print('time %.2fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
