#!/usr/bin/env python3
"""Account for the 148 open non-concentrated profiles after the exact
bounds produced here: cell-wise duals (14 profiles) and full-alpha 3D
CAD bounds (q=7,8,9 n=3 profiles).  Writes certs/resolved_summary.json and
certs/remaining_open_after_m8.json; exact integer/rational checks only."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h_farey import H_cell
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def classify_n3(p):
    q = len(p) + 1
    assert sum(p) == 3 and p[0] >= 1
    if p[0] == 2:
        u = [j for j in range(2, q) if p[j - 1] == 1]
        assert len(u) == 1
        return (1, u[0], False)
    if p[0] == 1:
        lv = []
        for j in range(2, q):
            lv += [j] * p[j - 1]
        assert len(lv) == 2
        if lv[0] == lv[1]:
            return (lv[0], lv[0], True)
        return (lv[0], lv[1], False)
    raise AssertionError(('concentrated n=3 profile', p))

def main():
    exc = json.load(open(os.path.join(HERE, 'certs', 'open_148_profiles.json')))
    excset = {(z['q'], tuple(z['p'])): z for z in exc}
    assert len(excset) == 148
    # (A) cellwise exact certificates
    cw = json.load(open(os.path.join(HERE, 'certs', 'cellwise_extra_certs.json')))
    cwset = set()
    for r in cw:
        H = H_cell(r['q'], r['n'])[0]
        assert r['H'] == H
        assert F(*r['lb']) > F(H) - 1
        cwset.add((r['q'], tuple(r['p'])))
    assert len(cwset) == 14 and cwset <= set(excset)
    # (B) full-alpha CAD bounds from work/cadfull_*.json
    full = []
    for fn in sorted(os.listdir(os.path.join(HERE, 'work'))):
        if not fn.startswith('cadfull_') or not fn.endswith('.json'):
            continue
        if fn.startswith('cadfull_support12_'):
            continue
        d = json.load(open(os.path.join(HERE, 'work', fn)))
        full.append(d)
    # add support12 parsed logs for q7 p1,p2 and q8 p1,p2
    for Q, P in [(7, 1), (7, 2), (8, 1), (8, 2)]:
        fp = os.path.join(HERE, 'work', f'cadfull_q{Q}_p{P}.json')
        if not os.path.exists(fp):
            fp = os.path.join(HERE, 'work', f'cadfull_support12_q{Q}_p{P}_fromlog.json')
        if os.path.exists(fp):
            d = json.load(open(fp))
            d = dict(d); d['_source'] = fp
            full.append(d)
    fullset = {}
    for d in full:
        Q = d['Q']
        if 'p' in d:
            p = tuple(d['p'])
        else:
            pid = d['prof']
            p = {0: tuple([3] + [0]*(Q-2)), 1: tuple([2,1]+[0]*(Q-3)),
                 2: tuple([1,2]+[0]*(Q-3))}[pid]
        H = H_cell(Q, 3)[0]
        # For prof0 the profile has Lp=0 (concentrated), so it is not in the
        # non-concentrated conjecture; only record n=3 nonconcentrated.
        if sum(p[:1]) and p[0] == 3:
            continue
        useful = (d['minC'] >= H)
        rec = dict(Q=Q, p=list(p), minC=d['minC'], H=H, proved=useful,
                   cells=d.get('cells'), samples=d.get('samples'))
        fullset[(Q, p)] = rec
    fullresolved = {k for k, v in fullset.items() if v['proved']}
    # cross-check with exceptions
    for k in sorted(fullresolved):
        if k in excset:
            pass
    resolved = cwset | (fullresolved & set(excset))
    remaining = [z for z in exc if (z['q'], tuple(z['p'])) not in resolved]
    out = dict(total_open_148=148,
               cellwise_resolved=sorted([list(k) for k in cwset]),
               fullCAD_resolved_in_148=sorted([[k[0], list(k[1])] for k in (fullresolved & set(excset))]),
               union_resolved_count=len(resolved),
               remaining_count=len(remaining),
               fullCAD_all=sorted([[v['Q'], v['p'], v['minC'], v['H'], v['proved']] for v in fullset.values()]))
    json.dump(out, open(os.path.join(HERE, 'certs', 'resolved_summary.json'), 'w'), indent=1)
    json.dump(remaining, open(os.path.join(HERE, 'certs', 'remaining_open_after_m8.json'), 'w'), indent=0)
    print('cellwise resolved profiles:', len(cwset))
    print('full CAD resolved exception profiles:', len(fullresolved & set(excset)))
    print('union resolved:', len(resolved), 'remaining:', len(remaining))
    print('full CAD records:')
    for v in sorted(fullset.values(), key=lambda z: (z['Q'], z['p'])):
        print('  Q', v['Q'], 'p', v['p'], 'minC', v['minC'], 'H', v['H'], 'proved', v['proved'])

if __name__ == '__main__':
    main()
