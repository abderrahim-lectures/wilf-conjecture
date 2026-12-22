#!/usr/bin/env python3
"""Merge per-slice JSONL certificate files into one gzipped file.

Deduplicates by record key (p, mode, lam, mu, op): identical duplicates from
overlapping resumed slices are collapsed; genuinely conflicting duplicates are
reported and kept (the independent verifier will reject them).  Reports exact
per-n / per-mode counts, compares the profile set with the expected set from
the cap table + boundary list, and prints SHA-256 of the output.
"""
import os, sys, json, gzip, hashlib, argparse, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import importlib.util
spec = importlib.util.spec_from_file_location('vq', os.path.join(HERE, 'verify_q.py'))
vq = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vq)


def key(r):
    if r['mode'] == 'free':
        return (tuple(r['p']), 'free')
    return (tuple(r['p']), 'cell', r['lam'], r['mu'], r['op'])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--table', default=vq.REPO + '/.ultramath/smxxp7k8a/m6/out/cap_table.json')
    ap.add_argument('files', nargs='+')
    a = ap.parse_args()
    q = a.q
    seen = {}
    conflict = 0
    nread = 0
    for fn in a.files:
        with open(fn) as f:
            for line in f:
                if not line.strip():
                    continue
                nread += 1
                r = json.loads(line)
                assert r['q'] == q
                k = key(r)
                if k in seen:
                    if seen[k] != r:
                        conflict += 1
                    continue
                seen[k] = r
    recs = list(seen.values())
    byn = collections.Counter()
    bymode = collections.Counter()
    byprof = collections.defaultdict(list)
    for r in recs:
        n = sum(r['p'])
        byn[(n, r['mode'])] += 1
        bymode[r['mode']] += 1
        byprof[tuple(r['p'])].append(r['mode'])
    exp = vq.exp_profiles(q, a.table)
    missing = exp - set(byprof)
    extra = set(byprof) - exp
    # coverage shape per profile
    ncells = len(vq.V.cell_list(q))
    badcov = []
    nfree = ncellp = 0
    for p, ms in byprof.items():
        if ms == ['free']:
            nfree += 1
        elif len(ms) == ncells and all(m == 'cell' for m in ms):
            ncellp += 1
        else:
            badcov.append((p, len(ms)))
    print('q=%d read=%d unique=%d conflicts=%d' % (q, nread, len(recs), conflict))
    print('modes:', dict(bymode), 'profiles free=%d cell=%d badcov=%d' % (nfree, ncellp, len(badcov)))
    print('expected profiles=%d seen=%d missing=%d extra=%d' % (len(exp), len(byprof), len(missing), len(extra)))
    for n in sorted(set(sum(p) for p in exp)):
        print('  n=%2d free=%5d cell=%5d profiles=%4d' % (
            n, byn[(n, 'free')], byn[(n, 'cell')], sum(1 for p in byprof if sum(p) == n)))
    if badcov:
        print('BADCOV sample:', badcov[:10])
    if missing:
        print('MISSING sample:', list(missing)[:10])
    if extra:
        print('EXTRA sample:', list(extra)[:10])
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    with gzip.open(a.out, 'wt') as f:
        for r in recs:
            f.write(json.dumps(r, separators=(',', ':')) + '\n')
    h = hashlib.sha256()
    with open(a.out, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    print('WROTE', a.out, 'SHA256', h.hexdigest())
    if missing or extra or badcov or conflict:
        print('ASSEMBLY INCOMPLETE')
        raise SystemExit(1)


if __name__ == '__main__':
    main()
