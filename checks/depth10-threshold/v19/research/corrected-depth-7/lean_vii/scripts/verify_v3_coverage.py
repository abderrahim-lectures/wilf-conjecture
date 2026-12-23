#!/usr/bin/env python3
"""Exact coverage check for the completed depth-28 v3 certificate file.

Checks: all 2,651 kept profiles are certified; 2,646 free profiles have
exactly one free record; 5 cell profiles each have the complete 460-cell
bundle with exact canonical Farey cell keys; no extra/duplicate profiles;
records = 4,946.  Pure Python int / fractions.Fraction (no float).
"""
import os, sys, json, hashlib
from collections import defaultdict
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import farey_models as fm

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    kept = []
    for line in open(os.path.join(ROOT, 'data', 'q28_residual_after_margin.jsonl')):
        if line.strip():
            r = json.loads(line)
            assert r['q'] == 28 and len(r['p']) == 26 and sum(r['p']) == r['n']
            kept.append(tuple(r['p']))
    kept_set = set(kept)
    assert len(kept) == 2651 and len(kept_set) == 2651
    cells28 = set((str(a), str(b), int(op)) for (a, b, op) in fm.cells(28))
    assert len(cells28) == 460
    byp = defaultdict(list)
    nrec = 0
    nfree_rec = 0
    ncell_rec = 0
    min_lb = None
    min_info = None
    for line in open(os.path.join(ROOT, 'data', 'q28_residual_v3.jsonl')):
        if not line.strip():
            continue
        r = json.loads(line)
        nrec += 1
        assert r['q'] == 28 and len(r['p']) == 26 and sum(r['p']) == r['n']
        lb = F(*r['lb'])
        if min_lb is None or lb < min_lb:
            min_lb = lb
            min_info = (r['mode'], r['n'], tuple(r['p']), r.get('lam'), r.get('mu'), r.get('op'))
        p = tuple(r['p'])
        if r['mode'] == 'free':
            nfree_rec += 1
            byp[p].append(('free', None))
        elif r['mode'] == 'cell':
            ncell_rec += 1
            lam = str(F(r['lam']))
            mu = str(F(r['mu']))
            op = int(r['op'])
            byp[p].append(('cell', (lam, mu, op)))
        else:
            raise AssertionError(('bad mode', r['mode']))
    assert set(byp) == kept_set, (len(set(byp)), len(kept_set), len(set(byp) ^ kept_set))
    free_profiles = 0
    cell_profiles = 0
    for p, lst in byp.items():
        if len(lst) == 1 and lst[0][0] == 'free':
            free_profiles += 1
            continue
        assert all(x[0] == 'cell' for x in lst), p
        keys = [x[1] for x in lst]
        assert len(keys) == 460 and len(set(keys)) == 460, (p, len(keys), len(set(keys)))
        assert set(keys) == cells28, p
        cell_profiles += 1
    assert free_profiles == 2646 and cell_profiles == 5, (free_profiles, cell_profiles)
    assert nrec == nfree_rec + ncell_rec == 2646 + 5 * 460 == 4946
    assert nfree_rec == 2646 and ncell_rec == 2300
    expect_min = F(52110783413, 10000000000)
    assert min_lb == expect_min, (min_lb, expect_min)
    assert min_info[0] == 'free' and min_info[1] == 14
    assert min_info[2] == (5, 9) + (0,) * 24
    print('V3 COVERAGE PASSED: profiles=%d records=%d free_profiles=%d cell_profiles=%d cell_keys=%d'
          % (len(byp), nrec, free_profiles, cell_profiles, len(cells28)))
    print('v3_min_lb=%d/%d at n=%d p=%s' % (min_lb.numerator, min_lb.denominator, min_info[1], list(min_info[2])))
    print('v3_sha256', sha256(os.path.join(ROOT, 'data', 'q28_residual_v3.jsonl')))

if __name__ == '__main__':
    main()
