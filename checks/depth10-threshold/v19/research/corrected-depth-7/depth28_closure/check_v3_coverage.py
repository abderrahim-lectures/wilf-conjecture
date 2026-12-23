#!/usr/bin/env python3
"""Fast exact structural/coverage check for certs/q28_residual_v3.jsonl."""
import os, sys, json, hashlib
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_certs as V
D6 = os.path.join(HERE, '..', '..', '..', 'research', 'corrected-depth-6', 'depth28')
exp = [tuple(json.loads(l)['p']) for l in open(os.path.join(D6, 'q28_residual_after_margin.jsonl')) if l.strip()]
assert len(exp) == 2651 and len(set(exp)) == 2651
recs = [json.loads(l) for l in open(os.path.join(HERE, 'certs', 'q28_residual_v3.jsonl')) if l.strip()]
byp = {}
for r in recs:
    byp.setdefault(tuple(r['p']), []).append(r)
assert set(byp) == set(exp), (len(set(exp) - set(byp)), len(set(byp) - set(exp)))
cellkeys = set((str(a), str(b), int(o)) for a, b, o in V.cell_list(28))
assert len(cellkeys) == 460
modes = Counter()
for p, lst in byp.items():
    if len(lst) == 1 and lst[0]['mode'] == 'free':
        modes['free'] += 1
    else:
        keys = set((str(r['lam']), str(r['mu']), int(r['op'])) for r in lst)
        assert all(r['mode'] == 'cell' for r in lst), p
        assert len(lst) == 460 and keys == cellkeys, (p, len(lst), len(keys))
        modes['cell'] += 1
assert len(recs) == modes['free'] + 460 * modes['cell']
assert all(r['q'] == 28 and len(r['p']) == 26 and r['n'] == sum(r['p']) for r in recs)
sha = hashlib.sha256(open(os.path.join(HERE, 'certs', 'q28_residual_v3.jsonl'), 'rb').read()).hexdigest()
print('profiles=%d records=%d modes=%s sha256=%s' % (len(byp), len(recs), dict(modes), sha))
print('V3 COVERAGE CHECK PASSED')
