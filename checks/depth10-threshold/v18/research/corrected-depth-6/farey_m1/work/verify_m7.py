#!/usr/bin/env python3
"""Independent exact verifier for the m7 (swarm smxz9sn7u) Farey-exception
certificates: 30 aug-space certs in m7copy/certs plus 11 extra certs
(indz LP duals and exact B&B trees) in m7copy/certs_extra.
All arithmetic is Python int/Fraction.  Usage: python3 verify_m7.py [--json OUT]
"""
import json, os, sys, glob, hashlib
from fractions import Fraction as F
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
M7 = os.path.join(HERE, '..', 'm7copy')
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(M7, 'work'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw
import auglp as au
import indz_lp as iz
import exact_certs2 as ec
import exact_indz as ei
import bnb_exact as bx
from h_farey import H_cell

REM_PATH = os.path.join(REPO, 'research/corrected-depth-4/audit_m8_support_farey/certs/remaining_open_after_m8.json')

def cells_match(q, recs, lamkey='lam', mukey='mu', opkey='is_open'):
    exp = tw.cells(q)
    assert len(recs) == len(exp), ('cell count', len(recs), len(exp))
    for rec, (lam, mu, opf) in zip(recs, exp):
        assert F(*rec[lamkey]) == lam, ('lam', rec[lamkey], lam)
        assert F(*rec[mukey]) == mu, ('mu', rec[mukey], mu)
        assert bool(rec[opkey]) == bool(opf), ('open', rec[opkey], opf)

def verify_aug_profile(data, q, n, p, H):
    recs = data['certs']
    mode = data['mode']
    shadow = bool(data['shadow'])
    lbs = []
    if mode == 'cellfree':
        assert len(recs) == 1
        recs_check = [(recs[0], True)]
    elif mode == 'cellwise':
        cells_match(q, recs, lamkey='lam', mukey='mu_cell')
        recs_check = [(r, False) for r in recs]
    else:
        raise AssertionError(('mode', mode))
    for rec, cf in recs_check:
        assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p
        assert rec['H'] == H
        assert rec['cellfree'] == cf, ('cellfree', cf)
        assert bool(rec['shadow']) == shadow
        assert rec.get('moment', True) is True
        lb = ec.check_cert(rec)
        assert lb == F(*rec['lb']), ('lb mismatch', lb, rec['lb'])
        assert lb > H - 1, ('not > H-1', lb, H)
        lbs.append(lb)
    worst = min(lbs)
    assert worst == F(*data['worst_lb']), ('worst mismatch', worst, data['worst_lb'])
    return len(recs), worst

def verify_indz_profile(data, q, n, p, H):
    recs = data['certs']
    mode = data['mode']
    lbs = []
    if mode == 'cellfree':
        assert len(recs) == 1
        recs_check = [(recs[0], True)]
    elif mode == 'cellwise':
        cells_match(q, recs, lamkey='lam', mukey='mu_cell')
        recs_check = [(r, False) for r in recs]
    else:
        raise AssertionError(('mode', mode))
    for rec, cf in recs_check:
        assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p
        assert rec['H'] == H
        assert rec['model'] == 'indz'
        assert rec['cellfree'] == cf
        lb = ei.check_cert_indz(rec)
        assert lb == F(*rec['lb']), ('lb mismatch', lb, rec['lb'])
        assert lb > H - 1, ('not > H-1', lb, H)
        lbs.append(lb)
    worst = min(lbs)
    assert worst == F(*data['worst_lb']), ('worst mismatch', worst, data['worst_lb'])
    return len(recs), worst

def verify_bnb_profile(data, q, n, p, H):
    model = data['model']
    recs = data['cellrecs']
    assert len(recs) == len(tw.cells(q))
    assert data['cells'] == len(recs)
    nodes_tot = leaves_tot = farkas_tot = 0
    minlb = None
    for cr, (lam, mu, opf) in zip(recs, tw.cells(q)):
        assert F(*cr['lam']) == lam and F(*cr['mu']) == mu and bool(cr['is_open']) == bool(opf)
        if model == 'aug_bnb':
            base = au.build_aug(p, q, lam=lam, mu=mu, is_open=opf,
                                cellfree=False, moment=True, shadow='coarse')
            nm = ec.to_nonneg_model(base)
            cnt = bx.verify_tree(nm, cr['tree'], H, int_names=('y',))
        elif model == 'indz_bnb':
            base = iz.build_indz(p, q, lam=lam, mu=mu, cellfree=False)
            nm = ei.to_nonneg_indz(base)
            cnt = bx.verify_tree(nm, cr['tree'], H, int_names=('z', 'b'))
        else:
            raise AssertionError(('model', model))
        # stats consistency (nodes/leaves/infeas)
        st = cr['stats']
        assert st['nodes'] == cnt['nodes'], ('nodes stats', st, cnt)
        # in bnb_exact stats['leaves'] counts dual leaves (not farkas)
        assert st['leaves'] == cnt['leaves'], ('leaves stats', st, cnt)
        assert st['infeas'] == cnt['farkas'], ('infeas stats', st, cnt)
        nodes_tot += cnt['nodes']
        leaves_tot += cnt['leaves']
        farkas_tot += cnt['farkas']
        # also recompute min leaf lb for reporting
        def collect(t):
            nonlocal minlb
            if t['kind'] == 'leaf':
                lb = F(*t['lb'])
                if minlb is None or lb < minlb: minlb = lb
            elif t['kind'] == 'node':
                collect(t['left']); collect(t['right'])
        collect(cr['tree'])
    if model == 'aug_bnb':
        tot = data['totals']
        assert tot['nodes'] == nodes_tot
        assert tot['leaves'] == leaves_tot
        assert tot['infeas'] == farkas_tot
    return len(recs), minlb, nodes_tot, leaves_tot, farkas_tot

def main():
    rem = json.load(open(REM_PATH))
    remset = {(r['q'], r['n'], tuple(r['p'])): r['H'] for r in rem}
    assert len(remset) == 113, len(remset)
    profiles = {}
    record_counts = Counter()
    minlb_all = None
    bnb_nodes = bnb_leaves = bnb_farkas = bnb_certs = 0
    files = []
    for sub in ('certs', 'certs_extra'):
        for fp in sorted(glob.glob(os.path.join(M7, sub, '*.json'))):
            bn = os.path.basename(fp)
            if bn.startswith('manifest'):
                continue
            files.append(fp)
    files.sort()
    for fp in files:
        data = json.load(open(fp))
        q, n, p = data['q'], data['n'], tuple(data['p'])
        H = data['H']
        key = (q, n, p)
        assert key in remset, ('not in remaining_open_after_m8', fp, key)
        assert remset[key] == H, ('H != rem H', fp, H, remset[key])
        Hrec, _ = H_cell(q, n)
        assert Hrec == H, ('H recompute', fp, Hrec, H)
        assert key not in profiles, ('duplicate profile', key, fp, profiles.get(key))
        if 'certs' in data:
            if data.get('model') == 'indz':
                nrec, worst = verify_indz_profile(data, q, n, p, H)
                kind = 'indz_' + data['mode']
            else:
                nrec, worst = verify_aug_profile(data, q, n, p, H)
                kind = 'aug_' + data['mode'] + ('_shadow' if data.get('shadow') else '')
            profiles[key] = dict(file=os.path.relpath(fp, HERE), kind=kind,
                                 records=nrec, worst=[worst.numerator, worst.denominator])
            record_counts[kind] += nrec
            if minlb_all is None or worst < minlb_all: minlb_all = worst
        elif 'cellrecs' in data:
            nrec, mlb, nt, lt, ft = verify_bnb_profile(data, q, n, p, H)
            profiles[key] = dict(file=os.path.relpath(fp, HERE), kind=data['model'],
                                 records=nrec, nodes=nt, leaves=lt, farkas=ft,
                                 min_leaf_lb=None if mlb is None else [mlb.numerator, mlb.denominator])
            bnb_nodes += nt; bnb_leaves += lt; bnb_farkas += ft; bnb_certs += nrec
            record_counts[data['model']] += nrec
            if mlb is not None and (minlb_all is None or mlb < minlb_all): minlb_all = mlb
        else:
            raise AssertionError(('unknown schema', fp))
    assert len(profiles) == 41, ('expected 41 profiles', len(profiles))
    remaining = [r for r in rem if (r['q'], r['n'], tuple(r['p'])) not in profiles]
    assert len(remaining) == 72, len(remaining)
    out = dict(
        n_closed=len(profiles), n_remaining=len(remaining),
        record_counts=dict(record_counts),
        min_exact_lb=None if minlb_all is None else [minlb_all.numerator, minlb_all.denominator],
        bnb_nodes=bnb_nodes, bnb_leaves=bnb_leaves, bnb_farkas=bnb_farkas, bnb_cells=bnb_certs,
        closed={f'{q},{n},{",".join(map(str,p))}': v for (q,n,p),v in sorted(profiles.items())},
        remaining=remaining,
        remaining_by_qn={f'{q},{n}':c for (q,n),c in sorted(Counter((r['q'],r['n']) for r in remaining).items())},
        files={os.path.relpath(fp, HERE): hashlib.sha256(open(fp,'rb').read()).hexdigest() for fp in files},
    )
    if '--json' in sys.argv:
        outp = sys.argv[sys.argv.index('--json') + 1]
        json.dump(out, open(outp, 'w'), indent=1, sort_keys=True)
    print(f"M7 CERT VERIFICATION PASSED: {len(profiles)} profiles, {sum(record_counts.values())} certificate records")
    print('  record counts:', dict(record_counts))
    print(f"  B&B: cells={bnb_certs}, nodes={bnb_nodes}, dual_leaves={bnb_leaves}, farkas_leaves={bnb_farkas}")
    print(f"  min exact lower bound = {minlb_all} = {float(minlb_all):.6f}")
    print(f"  remaining after m7 = {len(remaining)} profiles (from 113)")
    print('  remaining by (q,n):', out['remaining_by_qn'])
    # SHA256SUMS for our copy of m7 certs
    return out

if __name__ == '__main__':
    main()
