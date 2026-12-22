#!/usr/bin/env python3
"""Reproduce the exact 148 open non-concentrated profile list (n>=3) and
exact H(q,n) values from the m6 partial certificate archive.
Writes/verifies certs/open_148_profiles.json; exact int/Fraction only."""
import sys, os, json, gzip
from collections import Counter
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h_farey import H_cell
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RANGES = [(7, 6), (8, 7), (9, 8), (10, 5), (11, 5), (12, 5)]
EXPECT_EXC = {(7,2):1,(7,3):1,(7,4):2,(7,5):3,(7,6):1,
              (8,2):1,(8,3):3,(8,4):5,(8,5):6,(8,6):5,(8,7):5,
              (9,2):2,(9,3):4,(9,4):6,(9,5):8,(9,6):9,(9,7):8,(9,8):7,
              (10,2):1,(10,3):4,(10,4):8,(10,5):8,
              (11,2):2,(11,3):6,(11,4):9,(11,5):8,
              (12,2):2,(12,3):6,(12,4):11,(12,5):15}
def main():
    path = os.path.join(HERE, 'certs', 'q7_12_partial_certs.jsonl.gz')
    recs = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            recs.append(json.loads(line))
    assert len(recs) == 11658
    Hcache = {}
    def Hval(q, n):
        if (q, n) not in Hcache:
            Hcache[(q, n)] = H_cell(q, n)[0]
        return Hcache[(q, n)]
    exc_by = Counter(); exc = []
    for r in recs:
        q, n, p = r['q'], r['n'], r['p']
        H = Hval(q, n)
        assert r['H'] == H, (q, n, r['H'], H)
        Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
        assert r['Lp'] == Lp
        if not r['proved_H']:
            exc_by[(q, n)] += 1
            if n >= 3:
                sup = max(j for j in range(1, q) if p[j - 1] > 0)
                exc.append(dict(q=q, n=n, p=p, H=H, Lp=Lp, lb=r['lb'], support=sup))
    assert dict(exc_by) == EXPECT_EXC, (dict(exc_by), EXPECT_EXC)
    assert len(exc) == 148
    exc.sort(key=lambda z: (z['q'], z['n'], z['p']))
    out = os.path.join(HERE, 'certs', 'open_148_profiles.json')
    json.dump(exc, open(out, 'w'), indent=0)
    print('REPRODUCED 148 open non-concentrated profiles (n>=3)')
    print('exception counts by (q,n):', dict(sorted(exc_by.items())))
    print('support counts:', dict(sorted(Counter(z['support'] for z in exc).items())))
    print('wrote', out)
if __name__ == '__main__':
    main()
