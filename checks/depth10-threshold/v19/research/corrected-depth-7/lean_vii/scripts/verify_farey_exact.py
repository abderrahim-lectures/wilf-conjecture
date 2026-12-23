#!/usr/bin/env python3
"""Exact standalone verification of the 47 closed Farey-exception profiles
(41 corrected m7 + 6 m1) against the 113-entry remaining list.

All arithmetic is Python int / fractions.Fraction; no float is used in any
certificate assertion.  Checks: exact H(q,n), membership in the 113 list,
exact rational dual/Farkas inequalities, stored lb equality, lb > H(q,n)-1,
full Farey-cell coverage, B&B tree structure/stats, and the remaining lists
(72 after m7, 66 after m7+m1).
"""
import os, sys, json, glob
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import farey_models as fm

DATA = os.path.join(ROOT, 'data', 'farey')

def rat(pair):
    return F(int(pair[0]), int(pair[1]))

def parse_dual_list(entries):
    out = []
    seen = set()
    for e in entries:
        assert len(e) == 3, ('dual triple', e)
        ri, num, den = int(e[0]), int(e[1]), int(e[2])
        assert den != 0
        assert ri not in seen, ('duplicate dual row', ri)
        seen.add(ri)
        out.append((ri, F(num, den)))
    return out

def bound_rows(bounds):
    out = []
    for (k, typ, val) in bounds:
        k = int(k); val = int(val)
        if typ == 'le':
            out.append(({k: F(1)}, F(val)))
        elif typ == 'ge':
            out.append(({k: F(-1)}, F(-val)))
        else:
            raise AssertionError(('bad bound type', typ))
    return out

def combine_rows(nm, bounds):
    return list(nm['rows']) + bound_rows(bounds)

def verify_dual(nm, ineq, eq, bounds=()):
    rows = combine_rows(nm, bounds)
    mu = parse_dual_list(ineq)
    nu = parse_dual_list(eq)
    acc = {}
    dobj = F(0)
    for ri, yi in mu:
        assert ri < len(rows), ('row index', ri, len(rows))
        assert yi <= 0, ('positive ineq multiplier', ri, yi)
        d, ub = rows[ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    for ri, yi in nu:
        assert ri < len(nm['eqs']), ('eq index', ri, len(nm['eqs']))
        d, ub = nm['eqs'][ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    for k in range(nm['N']):
        assert acc.get(k, F(0)) <= nm['c'][k], ('dual infeasible', k, acc.get(k, F(0)), nm['c'][k])
    return nm['const'] + dobj

def verify_farkas(nm, ineq, eq, bounds=()):
    rows = combine_rows(nm, bounds)
    mu = parse_dual_list(ineq)
    nu = parse_dual_list(eq)
    acc = {}
    dobj = F(0)
    for ri, yi in mu:
        assert ri < len(rows), ('row index', ri, len(rows))
        assert yi <= 0, ('positive ineq multiplier', ri, yi)
        d, ub = rows[ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    for ri, yi in nu:
        assert ri < len(nm['eqs']), ('eq index', ri, len(nm['eqs']))
        d, ub = nm['eqs'][ri]
        dobj += yi * ub
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * a
    assert dobj > 0, ('farkas objective', dobj)
    for k in range(nm['N']):
        assert acc.get(k, F(0)) <= 0, ('farkas ray', k, acc.get(k, F(0)))
    return dobj

def verify_tree(nm, tree, H, int_names):
    vars_ = nm['vars']
    cnt = dict(nodes=0, leaves=0, farkas=0, maxdepth=0)
    minlb = [None]
    def rec(node, bounds, depth):
        cnt['nodes'] += 1
        cnt['maxdepth'] = max(cnt['maxdepth'], depth)
        kind = node['kind']
        if kind == 'leaf':
            assert node['bounds'] == [[k, t, int(v)] for (k, t, v) in bounds], ('leaf bounds path', node['bounds'], bounds)
            lb = verify_dual(nm, node['dual_ineq'], node['dual_eq'], bounds)
            assert lb == rat(node['lb']), ('leaf lb mismatch', lb, node['lb'])
            assert lb > H - 1, ('leaf bound <= H-1', lb, H)
            if minlb[0] is None or lb < minlb[0]:
                minlb[0] = lb
            cnt['leaves'] += 1
            return
        if kind == 'farkas':
            assert node['bounds'] == [[k, t, int(v)] for (k, t, v) in bounds], ('farkas bounds path', node['bounds'], bounds)
            dobj = verify_farkas(nm, node['dual_ineq'], node['dual_eq'], bounds)
            assert dobj == rat(node['farkas']), ('farkas value mismatch', dobj, node['farkas'])
            cnt['farkas'] += 1
            return
        assert kind == 'node', ('bad tree kind', kind)
        k = int(node['var']); lo = int(node['floor'])
        assert vars_[k][0] in int_names, ('branch var not integer', k, vars_[k])
        rec(node['left'], bounds + [(k, 'le', lo)], depth + 1)
        rec(node['right'], bounds + [(k, 'ge', lo + 1)], depth + 1)
    rec(tree, [], 0)
    return cnt, minlb[0]

def cell_key(lam, mu, op):
    return (lam, mu, bool(op))

def model_for_record(q, p, rec, wrapper_model):
    cf = rec['cellfree']
    lam = None if rec.get('lam') is None else F(*rec['lam'])
    mu = None if rec.get('mu_cell') is None else F(*rec['mu_cell'])
    model = rec.get('model', wrapper_model)
    if model in (None, 'aug', 'mixed'):
        model = 'aug'
    if model == 'aug':
        assert rec.get('moment') is True, ('moment false', q, p[:4])
        assert isinstance(rec.get('shadow'), bool), ('shadow flag', rec.get('shadow'))
        m = fm.build_aug_raw(p, q, lam=lam, mu=mu, cellfree=cf,
                             moment=True, shadow=rec['shadow'])
        return fm.to_nonneg_aug(m), ('y',), model
    elif model == 'indz':
        m = fm.build_indz_raw(p, q, lam=lam, mu=mu, cellfree=cf)
        return fm.to_nonneg_indz(m), ('z', 'b'), model
    raise AssertionError(('unknown model', model))

def main():
    rem113 = json.load(open(os.path.join(DATA, 'remaining_open_after_m8.json')))
    assert len(rem113) == 113
    remmap = {}
    for r in rem113:
        key = (int(r['q']), int(r['n']), tuple(int(x) for x in r['p']))
        assert key not in remmap
        H = fm.h_cell(key[0], key[1])
        assert int(r['H']) == H, ('113 H', key)
        remmap[key] = H
    print('113-list verified: 113 entries, exact H recomputed for all')

    verified = {}
    minlb = [None, None]
    totals = dict(dual_records=0, bnb_cells=0, bnb_nodes=0, bnb_leaves=0, bnb_farkas=0)

    def register(key, worst, label, nrec):
        assert key in remmap, ('not in 113', key)
        assert key not in verified, ('duplicate profile', key)
        assert worst is not None and worst > remmap[key] - 1, ('bound <= H-1', key, worst, remmap[key])
        verified[key] = dict(lb=[worst.numerator, worst.denominator], label=label)
        if minlb[0] is None or worst < minlb[0]:
            minlb[0] = worst; minlb[1] = key

    def check_cert_file(path, expected_wrapper_model=None):
        d = json.load(open(path))
        q, n, p = int(d['q']), int(d['n']), tuple(int(x) for x in d['p'])
        H = int(d['H'])
        key = (q, n, p)
        assert sum(p) == n and fm.h_cell(q, n) == H
        assert key in remmap and remmap[key] == H
        wmodel = d.get('model', expected_wrapper_model)
        if wmodel == 'mixed':
            wmodel = None
        recs = d['certs']
        assert int(d.get('cells', len(recs))) == len(recs)
        cellfree_wrapper = (d.get('mode') == 'cellfree')
        exp_cells = fm.cells(q)
        if cellfree_wrapper:
            assert len(recs) == 1
        else:
            assert len(recs) == len(exp_cells), ('cell count', key, len(recs), len(exp_cells))
            got = set()
            for rec in recs:
                k = cell_key(F(*rec['lam']), F(*rec['mu_cell']), rec['is_open'])
                assert k not in got, ('dup cell', key, k)
                got.add(k)
            assert got == set(exp_cells), ('cell coverage', key)
        worst = None
        for rec in recs:
            assert int(rec['q']) == q and int(rec['n']) == n
            assert tuple(int(x) for x in rec['p']) == p and int(rec['H']) == H
            assert bool(rec['cellfree']) == cellfree_wrapper, ('cellfree mismatch', key)
            nm, int_names, used = model_for_record(q, p, rec, wmodel)
            lb = verify_dual(nm, rec['dual_ineq'], rec['dual_eq'])
            assert lb == rat(rec['lb']), ('lb mismatch', key, lb, rec['lb'])
            assert lb > H - 1, ('bound <= H-1', key, lb, H)
            worst = lb if worst is None else min(worst, lb)
            totals['dual_records'] += 1
        if 'worst_lb' in d:
            assert worst == rat(d['worst_lb']), ('worst_lb wrapper', key, worst, d['worst_lb'])
        register(key, worst, os.path.basename(path), len(recs))
        return key, worst, len(recs)

    def check_bnb_file(path, expected_model):
        d = json.load(open(path))
        q, n, p = int(d['q']), int(d['n']), tuple(int(x) for x in d['p'])
        H = int(d['H']); key = (q, n, p)
        assert sum(p) == n and fm.h_cell(q, n) == H
        assert key in remmap and remmap[key] == H
        model = d.get('model', expected_model)
        assert model in ('aug_bnb', 'indz_bnb'), model
        recs = d['cellrecs']; exp_cells = fm.cells(q)
        assert int(d['cells']) == len(recs) == len(exp_cells)
        got = set()
        for cr in recs:
            k = cell_key(F(*cr['lam']), F(*cr['mu']), cr['is_open'])
            assert k not in got
            got.add(k)
        assert got == set(exp_cells), ('bnb cell coverage', key)
        warm = dict(nodes=0, leaves=0, farkas=0)
        worst = None
        for cr in recs:
            lam = F(*cr['lam']); mu = F(*cr['mu'])
            if model == 'aug_bnb':
                m = fm.build_aug_raw(p, q, lam=lam, mu=mu, cellfree=False,
                                     moment=True, shadow=True)
                nm = fm.to_nonneg_aug(m); int_names = ('y',)
            else:
                m = fm.build_indz_raw(p, q, lam=lam, mu=mu, cellfree=False)
                nm = fm.to_nonneg_indz(m); int_names = ('z', 'b')
            cnt, mlb = verify_tree(nm, cr['tree'], H, int_names)
            st = cr['stats']
            assert int(st['nodes']) == cnt['nodes'], ('stats nodes', key)
            assert int(st['leaves']) == cnt['leaves'], ('stats leaves', key)
            assert int(st['infeas']) == cnt['farkas'], ('stats infeas', key)
            for kk in warm:
                warm[kk] += cnt[kk]
            if worst is None or mlb < worst:
                worst = mlb
            totals['bnb_cells'] += 1
        totals['bnb_nodes'] += warm['nodes']
        totals['bnb_leaves'] += warm['leaves']
        totals['bnb_farkas'] += warm['farkas']
        if 'totals' in d:
            t = d['totals']
            assert int(t['nodes']) == warm['nodes'] and int(t['leaves']) == warm['leaves'] and int(t['infeas']) == warm['farkas'], ('bnb totals', key)
        register(key, worst, os.path.basename(path), len(recs))
        return key, worst, len(recs), warm

    # ---- m7 A: 30 aug profiles ----
    manA = json.load(open(os.path.join(DATA, 'm7_certs', 'manifest_closed.json')))
    assert len(manA) == 30
    nA = 0
    for item in manA:
        path = os.path.join(DATA, 'm7_certs', os.path.basename(item['file']))
        check_cert_file(path, 'aug'); nA += 1
    # ---- m7 B: 9 indz profiles ----
    manB = json.load(open(os.path.join(DATA, 'm7_certs_extra', 'manifest_extra.json')))
    assert len(manB) == 9
    nB = 0
    for item in manB:
        path = os.path.join(DATA, 'm7_certs_extra', item['file'])
        check_cert_file(path, 'indz'); nB += 1
    # ---- m7 C: 2 bnb profiles ----
    bnb_m7 = sorted(glob.glob(os.path.join(DATA, 'm7_certs_extra', 'bnb_*.json')))
    assert len(bnb_m7) == 2
    nC = 0
    for path in bnb_m7:
        check_bnb_file(path, None); nC += 1
    # ---- m1: 6 new profiles ----
    files_m1 = sorted(glob.glob(os.path.join(DATA, 'm1_certs_new', '*.json')))
    assert len(files_m1) == 6, files_m1
    n1 = 0
    for path in files_m1:
        d = json.load(open(path))
        if 'cellrecs' in d:
            check_bnb_file(path, 'indz_bnb')
        else:
            check_cert_file(path, None)
        n1 += 1
    assert nA == 30 and nB == 9 and nC == 2 and n1 == 6
    assert len(verified) == 47, len(verified)

    # remaining after m7 = 113 - 41
    m7keys = set(k for k, v in verified.items() if v['label'].startswith(('q', 'indz_', 'bnb_')))
    # labels overlap names; recompute sets from m7 files explicitly for remaining check
    rem72 = json.load(open(os.path.join(DATA, 'remaining_open_after_m7.json')))
    assert len(rem72) == 72
    rem72keys = {(int(r['q']), int(r['n']), tuple(int(x) for x in r['p'])) for r in rem72}
    assert len(rem72keys) == 72
    rem66 = json.load(open(os.path.join(DATA, 'remaining_after_m1.json')))
    assert len(rem66) == 66
    rem66keys = {(int(r['q']), int(r['n']), tuple(int(x) for x in r['p'])) for r in rem66}
    assert len(rem66keys) == 66
    assert rem66keys < rem72keys < set(remmap)
    assert len(set(remmap) - set(verified)) == 66
    assert set(remmap) - set(verified) == rem66keys
    assert set(remmap) - rem66keys == set(verified)
    for r in rem66:
        k = (int(r['q']), int(r['n']), tuple(int(x) for x in r['p']))
        assert int(r['H']) == fm.h_cell(k[0], k[1])
    for r in rem72:
        k = (int(r['q']), int(r['n']), tuple(int(x) for x in r['p']))
        assert int(r['H']) == fm.h_cell(k[0], k[1])

    mlb, mkey = minlb
    print('M7+M1 FAREY EXACT VERIFICATION PASSED')
    print('closed profiles: m7 A=%d B=%d C=%d (41) + m1=%d => %d total' % (nA, nB, nC, n1, len(verified)))
    print('exact dual records=%d; bnb cells=%d nodes=%d dual_leaves=%d farkas_leaves=%d' %
          (totals['dual_records'], totals['bnb_cells'], totals['bnb_nodes'],
           totals['bnb_leaves'], totals['bnb_farkas']))
    print('min exact lb = %d/%d at q=%d n=%d p=%s' % (mlb.numerator, mlb.denominator, mkey[0], mkey[1], list(mkey[2])))
    print('remaining after m7=72, after m7+m1=66 (exact lists match)')
    print('SHA-short-verified later by verify.sh sha256sum -c')

if __name__ == '__main__':
    main()
