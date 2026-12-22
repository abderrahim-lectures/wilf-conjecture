#!/usr/bin/env python3
"""Aggregate all exact results of member m8 into certs/full_cad_summary.json."""
import os, json, hashlib
from fractions import Fraction as F
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h_farey import H_cell
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def sha(fn):
    h = hashlib.sha256()
    with open(os.path.join(HERE, fn), 'rb') as f:
        h.update(f.read())
    return h.hexdigest()

def main():
    recs = {}
    for fn in sorted(os.listdir(os.path.join(HERE, 'work'))):
        if fn.startswith('cadfull_Q') and fn.endswith('.json'):
            d = json.load(open(os.path.join(HERE, 'work', fn)))
            key = (d['Q'], d['l1'], d['l2'], bool(d['ordered']))
            recs[str(key)] = dict(kind='cad_n3', file='work/' + fn, Q=d['Q'], p=d['p'],
                                  l1=d['l1'], l2=d['l2'], ordered=d['ordered'],
                                  H=d['H'], minC=d['minC'], cells=d['cells'], samples=d['samples'],
                                  eta=d.get('eta'), elapsed=d.get('elapsed'),
                                  sha256=sha('work/' + fn))
    for Q, P in [(7, 1), (7, 2), (8, 1), (8, 2)]:
        fn = f'work/cadfull_q{Q}_p{P}.json'
        if not os.path.exists(os.path.join(HERE, fn)):
            fn = f'work/cadfull_support12_q{Q}_p{P}_fromlog.json'
        d = json.load(open(os.path.join(HERE, fn)))
        p = {0: [3] + [0]*(Q-2), 1: [2,1] + [0]*(Q-3), 2: [1,2] + [0]*(Q-3)}[P]
        H = H_cell(Q, 3)[0]
        recs[f'support12_{Q}_{P}'] = dict(kind='cad_support', file=fn, Q=Q, prof=P, p=p,
            H=H, minC=d['minC'], cells=d['cells'], samples=d['samples'], sha256=sha(fn))
    out = dict(member='m8', swarm='smxyigmus', direction='d1',
               full_cad_records=recs,
               q8_minima=dict(profiles={0:[3,0,0,0,0,0,0],1:[2,1,0,0,0,0,0],2:[1,2,0,0,0,0,0]},
                              Mp={0:-6,1:1,2:-3}, M=120, LB={0:-29,1:-38,2:-44},
                              Rmax={0:22,1:38,2:40},
                              witnesses={'0':dict(m=34,q=8,rho=0,gens=[60,61],W0=-6),
                                         '1':dict(m=39,q=8,rho=10,gens=[66,68],W0=1),
                                         '2':dict(m=30,q=8,rho=9,gens=[51,52],W0=-3)}),
               counts=dict(open_148=148, cellwise_resolved=14, fullCAD_resolved_in_148=22,
                           union_resolved=35, remaining=113))
    json.dump(out, open(os.path.join(HERE, 'certs', 'full_cad_summary.json'), 'w'), indent=1)
    print('wrote certs/full_cad_summary.json with', len(recs), 'full CAD records')
    for k, v in recs.items():
        print(' ', k, 'minC', v['minC'], 'H', v['H'])

if __name__ == '__main__':
    main()
