#!/usr/bin/env python3
"""Exact verifier for all Farey-exception certificates in this package:
  - m7 (swarm smxz9sn7u) certificates copied verbatim in ../m7copy/{certs,certs_extra}
  - our additional exact certificates in ../certs_new
Checks: profile membership in the 113 open list and exact H(q,n), full
Farey-cell coverage, exact rational dual feasibility (int/Fraction), exact
lower bound > H-1, B&B tree validity/integer branching, SHA-256 manifest.
Writes verified_farey_summary.json, remaining_after_m1.json, SHA256SUMS.
"""
import json, os, sys, glob, hashlib
from fractions import Fraction as F
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
PKG = os.path.abspath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(PKG, 'm7copy', 'work'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw
import auglp as au
import indz_lp as iz
import exact_certs2 as ec
import exact_indz as ei
import bnb_exact as bx
from h_farey import H_cell

REM_PATH = os.path.join(REPO, 'research/corrected-depth-4/audit_m8_support_farey/certs/remaining_open_after_m8.json')
OPEN148_PATH = os.path.join(REPO, 'research/corrected-depth-4/audit_m8_support_farey/certs/open_148_profiles.json')

def comb(a,b): return __import__('math').comb(a,b)

def check_cells(q, recs, lamkey='lam', mukey='mu_cell'):
    exp = tw.cells(q)
    assert len(recs) == len(exp), ('cell count', len(recs), len(exp))
    for rec, (lam, mu, opf) in zip(recs, exp):
        assert F(*rec[lamkey]) == lam, ('lam mismatch', rec[lamkey], lam)
        assert F(*rec[mukey]) == mu, ('mu mismatch', rec[mukey], mu)
        assert bool(rec['is_open']) == bool(opf), ('open mismatch', rec['is_open'], opf)

def verify_aug_recs(data, q, n, p, H):
    recs = data['certs']; mode = data['mode']; shadow = bool(data.get('shadow', False))
    if mode == 'cellfree':
        assert len(recs) == 1
    elif mode == 'cellwise':
        check_cells(q, recs)
    else: raise AssertionError(('mode', mode))
    lbs = []
    for i, rec in enumerate(recs):
        cf = (mode == 'cellfree')
        assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p and rec['H'] == H
        assert rec['cellfree'] == cf
        assert bool(rec.get('shadow', False)) == shadow
        assert rec.get('moment', True) is True
        lb = ec.check_cert(rec)
        assert lb == F(*rec['lb'])
        assert lb > H - 1
        lbs.append(lb)
    if 'worst_lb' in data:
        assert min(lbs) == F(*data['worst_lb'])
    return len(recs), min(lbs)

def verify_indz_recs(data, q, n, p, H):
    recs = data['certs']; mode = data['mode']
    if mode == 'cellfree':
        assert len(recs) == 1
    elif mode == 'cellwise':
        check_cells(q, recs)
    else: raise AssertionError(('mode', mode))
    lbs = []
    for rec in recs:
        cf = (mode == 'cellfree')
        assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p and rec['H'] == H
        assert rec['model'] == 'indz' and rec['cellfree'] == cf
        lb = ei.check_cert_indz(rec)
        assert lb == F(*rec['lb'])
        assert lb > H - 1
        lbs.append(lb)
    if 'worst_lb' in data:
        assert min(lbs) == F(*data['worst_lb'])
    return len(recs), min(lbs)

def verify_mixed_recs(data, q, n, p, H):
    recs = data['certs']
    check_cells(q, recs)
    lbs = []; kinds = Counter()
    for rec in recs:
        mod = rec['model']
        assert rec['q'] == q and rec['n'] == n and tuple(rec['p']) == p and rec['H'] == H
        assert rec['cellfree'] is False
        if mod == 'aug':
            assert bool(rec['shadow']) is True and rec.get('moment', True) is True
            lb = ec.check_cert(rec)
        elif mod == 'indz':
            lb = ei.check_cert_indz(rec)
        else: raise AssertionError(('mixed model', mod))
        assert lb == F(*rec['lb'])
        assert lb > H - 1
        lbs.append(lb); kinds[mod] += 1
    assert min(lbs) == F(*data['worst_lb'])
    return len(recs), min(lbs), dict(kinds)

def verify_bnb_profile(data, q, n, p, H):
    model = data['model']; recs = data['cellrecs']
    exp = tw.cells(q)
    assert len(recs) == len(exp) and data['cells'] == len(recs)
    nt = lt = ft = 0; minlb = None
    for cr, (lam, mu, opf) in zip(recs, exp):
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
        else: raise AssertionError(('bnb model', model))
        st = cr['stats']
        assert st['nodes'] == cnt['nodes'] and st['leaves'] == cnt['leaves'] and st['infeas'] == cnt['farkas']
        nt += cnt['nodes']; lt += cnt['leaves']; ft += cnt['farkas']
        def walk(t):
            nonlocal minlb
            if t['kind'] == 'leaf':
                lb = F(*t['lb'])
                if minlb is None or lb < minlb: minlb = lb
            elif t['kind'] == 'node':
                walk(t['left']); walk(t['right'])
        walk(cr['tree'])
    if model == 'aug_bnb':
        tot = data['totals']
        assert tot['nodes'] == nt and tot['leaves'] == lt and tot['infeas'] == ft
    return len(recs), minlb, nt, lt, ft

def main():
    rem = json.load(open(REM_PATH))
    remset = {(r['q'], r['n'], tuple(r['p'])): r['H'] for r in rem}
    assert len(remset) == 113
    open148 = json.load(open(OPEN148_PATH))
    assert len(open148) == 148
    profiles = {}
    record_counts = Counter(); cell_counts = Counter()
    minlb_all = None
    bnb_tot = Counter()
    cert_files = []
    # m7 original cert files
    for sub in ('certs', 'certs_extra'):
        for fp in sorted(glob.glob(os.path.join(PKG, 'm7copy', sub, '*.json'))):
            if os.path.basename(fp).startswith('manifest'): continue
            cert_files.append(('m7', fp))
    for fp in sorted(glob.glob(os.path.join(PKG, 'certs_new', '*.json'))):
        cert_files.append(('new', fp))
    for src, fp in cert_files:
        data = json.load(open(fp))
        q, n, p = data['q'], data['n'], tuple(data['p'])
        H = data['H']; key = (q, n, p)
        assert key in remset, ('profile not in 113', key, fp)
        assert remset[key] == H, ('H mismatch rem', key, H, remset[key])
        assert H_cell(q, n)[0] == H, ('H recompute mismatch', key, H, H_cell(q,n)[0])
        assert key not in profiles, ('duplicate profile', key, fp, profiles[key])

        if 'cellrecs' in data:
            nrec, mlb, nt, lt, ft = verify_bnb_profile(data, q, n, p, H)
            profiles[key] = dict(source=src, file=os.path.relpath(fp, PKG), kind=data['model'],
                                 cells=data['cells'], records=nrec, nodes=nt, leaves=lt, farkas=ft,
                                 min_lb=None if mlb is None else [mlb.numerator, mlb.denominator])
            record_counts[data['model']] += nrec; cell_counts[data['model']] += data['cells']
            bnb_tot['nodes'] += nt; bnb_tot['leaves'] += lt; bnb_tot['farkas'] += ft
            if mlb is not None and (minlb_all is None or mlb < minlb_all): minlb_all = mlb
        elif 'certs' in data and data.get('model') == 'mixed':
            nrec, mlb, kinds = verify_mixed_recs(data, q, n, p, H)
            profiles[key] = dict(source=src, file=os.path.relpath(fp, PKG), kind='mixed',
                                 cells=nrec, kinds=kinds, worst_lb=[mlb.numerator, mlb.denominator])
            record_counts['mixed'] += nrec; cell_counts['mixed'] += nrec
            for mk,mv in kinds.items(): record_counts['mixed_'+mk] += mv
            if minlb_all is None or mlb < minlb_all: minlb_all = mlb
        elif 'certs' in data and data.get('model') == 'indz':
            nrec, mlb = verify_indz_recs(data, q, n, p, H)
            kind = 'indz_' + data['mode']
            profiles[key] = dict(source=src, file=os.path.relpath(fp, PKG), kind=kind,
                                 cells=nrec, worst_lb=[mlb.numerator, mlb.denominator])
            record_counts[kind] += nrec; cell_counts[kind] += nrec
            if minlb_all is None or mlb < minlb_all: minlb_all = mlb
        elif 'certs' in data:
            nrec, mlb = verify_aug_recs(data, q, n, p, H)
            kind = 'aug_' + data['mode'] + ('_shadow' if data.get('shadow') else '')
            profiles[key] = dict(source=src, file=os.path.relpath(fp, PKG), kind=kind,
                                 cells=nrec, worst_lb=[mlb.numerator, mlb.denominator])
            record_counts[kind] += nrec; cell_counts[kind] += nrec
            if minlb_all is None or mlb < minlb_all: minlb_all = mlb
        else:
            raise AssertionError(('unknown schema', fp))

    remaining = [r for r in rem if (r['q'], r['n'], tuple(r['p'])) not in profiles]
    # summary checks
    assert len(profiles) == 47, len(profiles)
    assert len(remaining) == 66, len(remaining)
    support_counts = Counter(max(j+1 for j,x in enumerate(r['p']) if x>0) for r in remaining)
    out = dict(
        n_initial_open=113, n_closed=len(profiles), n_closed_m7=sum(1 for v in profiles.values() if v['source']=='m7'),
        n_closed_new=sum(1 for v in profiles.values() if v['source']=='new'),
        n_remaining=len(remaining),
        record_counts=dict(record_counts), cell_counts=dict(cell_counts),
        bnb_totals=dict(bnb_tot),
        min_exact_lb=None if minlb_all is None else [minlb_all.numerator, minlb_all.denominator],
        closed={f'{q},{n},{",".join(map(str,p))}': v for (q,n,p),v in sorted(profiles.items())},
        remaining=remaining,
        remaining_support_counts=dict(support_counts),
        remaining_by_qn={f'{q},{n}':c for (q,n),c in sorted(Counter((r['q'],r['n']) for r in remaining).items())},
        cert_sha256={os.path.relpath(fp, PKG): hashlib.sha256(open(fp,'rb').read()).hexdigest()
                     for _, fp in cert_files},
    )
    json.dump(out, open(os.path.join(HERE, 'verified_farey_summary.json'), 'w'), indent=1, sort_keys=True)
    json.dump(remaining, open(os.path.join(HERE, 'remaining_after_m1.json'), 'w'), indent=1)
    # SHA256SUMS of certificates (m7 copy + new) and our verifiers
    lines = []
    for name, fp in cert_files:
        lines.append(f"{hashlib.sha256(open(fp,'rb').read()).hexdigest()}  {os.path.relpath(fp, PKG)}")
    lines.append(f"{hashlib.sha256(open(__file__,'rb').read()).hexdigest()}  work/{os.path.basename(__file__)}")
    open(os.path.join(HERE, 'SHA256SUMS.txt'), 'w').write('\n'.join(sorted(lines)) + '\n')
    print(f"FAREY EXCEPTION VERIFICATION PASSED")
    print(f"  initial 113 open -> closed {len(profiles)} (m7 {out['n_closed_m7']}, new {out['n_closed_new']}), remaining {len(remaining)}")
    print(f"  certificate records: {sum(record_counts.values())} total; {dict(record_counts)}")
    print(f"  cells: {dict(cell_counts)}")
    print(f"  B&B totals: {dict(bnb_tot)}")
    print(f"  min exact lower bound across all records = {minlb_all} = {float(minlb_all):.6f}")
    print(f"  remaining supports: {dict(support_counts)}")
    print(f"  remaining by (q,n): {out['remaining_by_qn']}")
    print(f"  wrote work/remaining_after_m1.json, work/verified_farey_summary.json, work/SHA256SUMS.txt")

if __name__ == '__main__':
    main()
