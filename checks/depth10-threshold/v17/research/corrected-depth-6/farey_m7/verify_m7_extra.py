#!/usr/bin/env python3
"""Exact verifier for the corrected m7 Farey-exception certificates.

Verifies:
  (A) 30 profiles in certs/ (auglp moment/shadow type-window duals, cellfree or
      full Farey-cell coverage);
  (B) 9 profiles in certs_extra/ indz_* (individual downward-closure LP duals,
      cellfree or full cell coverage);
  (C) 2 branch-and-bound profiles in certs_extra/ bnb_* (all Farey cells, exact
      dual/Farkas leaves; tree structure checked).
Every profile must be in the 113-entry remaining_open_after_m8 list with its
exact H(q,n) recomputed by h_farey.H_cell; every certified bound must be > H-1.
All arithmetic is Python int / fractions.Fraction; no floating point in any
certificate assertion.  Outputs exact remaining list after m7.
"""
import os, sys, json, hashlib
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'code'))
import typewindow as tw
import h_farey
import auglp as au
import exact_certs2 as ec
import exact_indz as ei
import indz_lp as iz
import bnb_exact as bx

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for ch in iter(lambda: f.read(1 << 20), b''):
            h.update(ch)
    return h.hexdigest()

def main():
    rem = json.load(open(os.path.join(HERE, 'remaining_open_after_m8.json')))
    remmap = {(r['q'], r['n'], tuple(r['p'])): r for r in rem}
    assert len(remmap) == len(rem) == 113
    Hcache = {}
    def Hq(q, n):
        if (q, n) not in Hcache:
            Hcache[(q, n)] = h_farey.H_cell(q, n)[0]
        return Hcache[(q, n)]
    for (q, n, p), r in remmap.items():
        assert Hq(q, n) == r['H'], ('H mismatch 113', q, n, r['H'], Hq(q, n))

    verified = {}   # key -> dict(base_lb=..., cells=...)
    minlb = None; minlbinfo = None
    nrec_total = 0

    def register(key, base_lb, cells):
        nonlocal minlb, minlbinfo
        assert key in remmap, ('not in 113', key)
        assert key not in verified, ('duplicate profile', key)
        assert base_lb > remmap[key]['H'] - 1, ('bound <= H-1', key, base_lb)
        verified[key] = dict(lb=[base_lb.numerator, base_lb.denominator], cells=cells)
        if minlb is None or base_lb < minlb:
            minlb = base_lb; minlbinfo = key

    # ---------- (A) manifest_closed: 30 profiles, ec.check_cert ----------
    man = json.load(open(os.path.join(HERE, 'certs', 'manifest_closed.json')))
    assert len(man) == 30
    ncA = 0; nA = 0
    for item in man:
        path = os.path.join(HERE, 'certs', item['file'])
        data = json.load(open(path))
        q = data['q']; n = data['n']; p = tuple(data['p']); H = data['H']
        key = (q, n, p)
        assert n == sum(p) and H == Hq(q, n) and H == remmap[key]['H']
        recs = data['certs']
        if data['mode'] == 'cellfree':
            assert len(recs) == 1
            cells = 0
        else:
            assert data['mode'] == 'cellwise'
            assert len(recs) == len(tw.cells(q)), ('cell count', key)
            got = {(F(*r['lam']), F(*r['mu_cell']), r['is_open']) for r in recs}
            exp = {(a, b, op) for a, b, op in tw.cells(q)}
            assert got == exp and len(got) == len(recs), ('cell coverage', key)
            cells = len(recs)
        worst = None
        for rec in recs:
            assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p and rec['H'] == H
            assert rec['cellfree'] == (data['mode'] == 'cellfree')
            assert rec['shadow'] == data['shadow']
            lb = ec.check_cert(rec)
            assert lb == F(*rec['lb'])
            assert lb > H - 1, ('A bound', key, lb, H)
            worst = lb if worst is None else min(worst, lb)
            nrec_total += 1; ncA += 1
        assert worst == F(*data['worst_lb']), ('worst_lb mismatch', key)
        register(key, worst, cells)
        nA += 1

    # ---------- (B) manifest_extra indz: 9 profiles ----------
    mane = json.load(open(os.path.join(HERE, 'certs_extra', 'manifest_extra.json')))
    assert len(mane) == 9
    nB = 0; ncB = 0
    for item in mane:
        path = os.path.join(HERE, 'certs_extra', item['file'])
        data = json.load(open(path))
        q = data['q']; n = data['n']; p = tuple(data['p']); H = data['H']
        key = (q, n, p)
        assert data['model'] == 'indz' and n == sum(p) and H == Hq(q, n) and H == remmap[key]['H']
        recs = data['certs']
        if data['mode'] == 'cellfree':
            assert len(recs) == 1; cells = 0
        else:
            assert data['mode'] == 'cellwise'
            assert len(recs) == len(tw.cells(q)), ('indz cell count', key)
            got = {(F(*r['lam']), F(*r['mu_cell']), r['is_open']) for r in recs}
            exp = {(a, b, op) for a, b, op in tw.cells(q)}
            assert got == exp and len(got) == len(recs), ('indz coverage', key)
            cells = len(recs)
        worst = None
        for rec in recs:
            assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p and rec['H'] == H
            assert rec['model'] == 'indz' and rec['cellfree'] == (data['mode'] == 'cellfree')
            lb = ei.check_cert_indz(rec)
            assert lb == F(*rec['lb'])
            assert lb > H - 1, ('B bound', key, lb, H)
            worst = lb if worst is None else min(worst, lb)
            nrec_total += 1; ncB += 1
        assert worst == F(*data['worst_lb']), ('indz worst_lb mismatch', key)
        register(key, worst, cells)
        nB += 1

    # ---------- (C) 2 branch-and-bound files ----------
    bnb_files = ['bnb_q7_n6_1_5_0_0_0_0.json', 'bnb_indz_q7_n4_1_3_0_0_0_0.json']
    nC = 0; ncC = 0; tree_stats = {}
    exp_cells_cache = {}
    for fn in bnb_files:
        path = os.path.join(HERE, 'certs_extra', fn)
        data = json.load(open(path))
        q = data['q']; n = data['n']; p = tuple(data['p']); H = data['H']
        key = (q, n, p)
        assert n == sum(p) and H == Hq(q, n) and H == remmap[key]['H']
        cells = tw.cells(q)
        assert data['cells'] == len(cells) == len(data['cellrecs']), ('bnb cells', key)
        exp = {(a, b, op) for a, b, op in cells}
        got = set()
        nodes = leaves = fark = 0
        worst = None
        for cr in data['cellrecs']:
            lam = F(*cr['lam']); mu = F(*cr['mu']); op = cr['is_open']
            assert (lam, mu, op) in exp, ('bnb cell not in list', key, lam, mu, op)
            assert (lam, mu, op) not in got, ('bnb duplicate cell', key)
            got.add((lam, mu, op))
            if data['model'] == 'aug_bnb':
                base = au.build_aug(p, q, lam=lam, mu=mu, is_open=op,
                                    cellfree=False, moment=True, shadow='coarse')
                nm = ec.to_nonneg_model(base); names = ('y',)
            elif data['model'] == 'indz_bnb':
                base = iz.build_indz(p, q, lam=lam, mu=mu, cellfree=False)
                nm = ei.to_nonneg_indz(base); names = ('z', 'b')
            else:
                raise AssertionError(('bnb model', data['model']))
            cnt = bx.verify_tree(nm, cr['tree'], H, int_names=names)
            nodes += cnt['nodes']; leaves += cnt['leaves']; fark += cnt['farkas']
            st = cr.get('stats', {})
            assert st.get('nodes', cnt['nodes']) == cnt['nodes']
            assert st.get('leaves', cnt['leaves']) == cnt['leaves']
            assert st.get('infeas', cnt['farkas']) == cnt['farkas']
            # exact lb of a dual leaf is stored in tree; collect extremal by scanning
            def leaves_lb(node):
                if node['kind'] == 'leaf':
                    yield F(*node['lb'])
                elif node['kind'] == 'node':
                    yield from leaves_lb(node['left']); yield from leaves_lb(node['right'])
            for lbv in leaves_lb(cr['tree']):
                worst = lbv if worst is None else min(worst, lbv)
            ncC += 1; nrec_total += 1
        assert got == exp, ('bnb coverage', key)
        if 'totals' in data:
            t = data['totals']
            assert t['nodes'] == nodes and t['leaves'] == leaves and t['infeas'] == fark, ('bnb totals', key)
        assert worst is not None
        register(key, worst, len(cells))
        tree_stats[fn] = dict(nodes=nodes, leaves=leaves, farkas=fark)
        nC += 1

    assert nA == 30 and nB == 9 and nC == 2 and len(verified) == 41
    remaining = [r for r in rem if (r['q'], r['n'], tuple(r['p'])) not in verified]
    out = dict(
        verified_A=nA, verified_B=nB, verified_C=nC, verified_total=len(verified),
        exact_dual_records=nrec_total,
        min_exact_lb=[minlb.numerator, minlb.denominator],
        min_exact_lb_profile=list(minlbinfo[2]),
        min_exact_lb_q=minlbinfo[0], min_exact_lb_n=minlbinfo[1],
        tree_stats=tree_stats,
        remaining_count=len(remaining),
    )
    for r in remaining:
        assert (r['q'], r['n'], tuple(r['p'])) not in verified
        assert r['H'] == Hq(r['q'], r['n'])
    with open(os.path.join(HERE, 'remaining_open_after_m7.json'), 'w') as f:
        json.dump(remaining, f)
    with open(os.path.join(HERE, 'verified_m7_summary.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print('M7 EXTRA VERIFIED: A=30 (auglp) B=9 (indz) C=2 (bnb), total=%d profiles, %d exact dual/Farkas checks'
          % (len(verified), nrec_total))
    print('min exact lb = %s = %.6f at q=%d n=%d p=%s'
          % (minlb, float(minlb), minlbinfo[0], minlbinfo[1], list(minlbinfo[2])))
    print('bnb tree stats:', tree_stats)
    print('remaining open after m7: %d (of 113)' % len(remaining))
    for name in ['remaining_open_after_m7.json', 'verified_m7_summary.json']:
        print('SHA256', sha256(os.path.join(HERE, name)), name)
    print('M7 EXTRA EXACT VERIFICATION PASSED')

if __name__ == '__main__':
    main()
