#!/usr/bin/env python3
"""Independent exact verifier for certs/q12_boundary_support12.jsonl.gz."""
import sys, os, json, gzip
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_certs as V

def main():
    fn = os.path.join(HERE, 'certs', 'q12_boundary_support12.jsonl.gz')
    recs = [json.loads(l) for l in gzip.open(fn, 'rt') if l.strip()]
    q = 12; seen = set(); bad = 0; minLB = {}
    for rec in recs:
        assert rec['q'] == q
        n = rec['n']; p = tuple(rec['p'])
        if rec['mode'] == 'free':
            lb = V.check_free(rec, q); key = (n, p, 'free')
        else:
            lb = V.check_cell(rec, q); key = (n, p, rec['lam'], rec['mu'], rec['op'])
        assert key not in seen; seen.add(key); bad += 0
        if n not in minLB or lb < minLB[n][0]: minLB[n] = (lb, p, key)
    expected = set()
    cellkeys = [(str(lam), str(mu), int(op)) for lam, mu, op in V.cell_list(q)]
    for n in (11, 12):
        for p2 in range(1, n):
            p = tuple([n - p2, p2] + [0] * 8)
            # must have either one free record or all cells
            keys_here = [k for k in seen if k[0] == n and k[1] == p]
            assert len(keys_here) > 0, (n, p)
            if len(keys_here) == 1:
                assert keys_here[0][2:] == ('free',), (n, p, keys_here)
            else:
                assert len(keys_here) == len(cellkeys)
                assert {k[2:] for k in keys_here} == set(cellkeys)
            expected.add((n, p))
    print('q=12 support12 boundary profiles=%d records=%d free=%d cell=%d bad=%d' % (
        len(expected), len(recs), sum(1 for r in recs if r['mode']=='free'),
        sum(1 for r in recs if r['mode']=='cell'), bad))
    for n in (11, 12):
        lb, p, key = minLB[n]
        print('  n=%d minLB=%s (%.6f) at %s %s' % (n, lb, float(lb), list(p), key[2:]))
    print('EXACT VERIFICATION PASSED')

if __name__ == '__main__':
    main()
