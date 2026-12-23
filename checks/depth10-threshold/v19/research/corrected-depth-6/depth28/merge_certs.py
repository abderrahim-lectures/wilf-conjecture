#!/usr/bin/env python3
"""Merge q28 residual certificate files into final certs/q28_residual.jsonl.

Reads the expected 2651 profiles from q28_residual_after_margin.jsonl and all
candidate record files, groups records by profile, requires every profile to
have either one complete free record or the complete 460-cell bundle, picks
one complete bundle per profile (deduplicating any overlap), and writes the
merged file in expected-profile order.
"""
import os, sys, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_certs as V

def main():
    exp = []
    for l in open(os.path.join(HERE, 'q28_residual_after_margin.jsonl')):
        r = json.loads(l); exp.append(tuple(r['p']))
    expset = set(exp)
    cells = V.cell_list(28)
    cellkeys = set((str(a), str(b), int(o)) for a, b, o in cells)
    assert len(cellkeys) == 460
    files = [os.path.join(HERE, 'certs', f) for f in [
        'q28_residual.jsonl', 'q28_residual_part2.jsonl',
        'q28_residual_A.jsonl', 'q28_residual_B.jsonl',
        'q28_extra3.jsonl']]
    bundles = {}   # p -> dict(kind, records)
    stats = {}
    for fn in files:
        if not os.path.exists(fn):
            continue
        byp = {}
        nrec = 0
        for l in open(fn):
            if not l.strip():
                continue
            r = json.loads(l); nrec += 1
            p = tuple(r['p'])
            byp.setdefault(p, []).append(r)
        complete = 0
        for p, recs in byp.items():
            if p not in expset:
                print('WARN profile not expected in', fn, p[:5], len(recs)); continue
            ok = False; kind = None
            if len(recs) == 1 and recs[0]['mode'] == 'free':
                ok = True; kind = 'free'
            elif all(r['mode'] == 'cell' for r in recs):
                keys = set((str(r['lam']), str(r['mu']), int(r['op'])) for r in recs)
                if len(recs) == len(keys) == 460 and keys == cellkeys:
                    ok = True; kind = 'cell'
            if ok:
                complete += 1
                if p not in bundles:
                    bundles[p] = (kind, recs)
        stats[os.path.basename(fn)] = (nrec, len(byp), complete)
        print('file', os.path.basename(fn), 'records', nrec, 'profiles', len(byp), 'complete_bundles', complete)
    missing = [p for p in exp if p not in bundles]
    print('expected', len(exp), 'merged profiles', len(bundles), 'missing', len(missing))
    if missing:
        print('first missing:', [list(p[:8]) for p in missing[:10]])
        return 1
    out = os.path.join(HERE, 'certs', 'q28_residual_merged.jsonl')
    with open(out, 'w') as fo:
        for p in exp:
            kind, recs = bundles[p]
            for r in recs:
                fo.write(json.dumps(r, separators=(',', ':')) + '\n')
    print('wrote', out, 'sha256', __import__('hashlib').sha256(open(out, 'rb').read()).hexdigest())
    return 0

if __name__ == '__main__':
    sys.exit(main())
