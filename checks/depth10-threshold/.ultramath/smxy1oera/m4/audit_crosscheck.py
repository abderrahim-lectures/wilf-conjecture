#!/usr/bin/env python3
"""Clean-room cross-check (m4, d5) of the q=18 / q=19 residual dual
records produced under direction d1 by member m5.  Uses the independent
models of clean_model.py (no import of m5 code).  Exact int/Fraction."""
import os, sys, json, gzip, time, hashlib, argparse
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import clean_model as C
import audit_q17 as A

REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M6 = os.path.join(REPO, '.ultramath', 'smxxp7k8a', 'm6')
M5 = os.path.join(REPO, '.ultramath', 'smxy1oera', 'm5')


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def expected_profiles(q):
    T = json.load(open(os.path.join(M6, 'out', 'cap_table.json')))
    exp = set()
    res_counts = {}
    for n in range(3, q - 1):
        J = T[str(q)][str(n)]['Jmin']
        if J > 2:
            cnt = 0
            for c in A.compositions_into(n, J - 1, 1):
                if c == (n,) + (0,) * (J - 2):
                    continue
                exp.add(c + (0,) * (q - 2 - (J - 1)))
                cnt += 1
            res_counts[n] = cnt
    for n in (q - 1, q):
        for p2 in range(1, n):
            exp.add((n - p2, p2) + (0,) * (q - 4))
    return exp, res_counts


def check_file(q, path, verbose=True):
    t0 = time.time()
    recs = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            recs.append(json.loads(line))
    exp, res_counts = expected_profiles(q)
    cache = {}
    byp = {}
    minlb = None
    for i, rec in enumerate(recs):
        assert rec['q'] == q
        if rec['mode'] == 'free':
            lb = A.check_free_record(rec, q, cache)
            key = None
        elif rec['mode'] == 'cell':
            lb = A.check_cell_record(rec, q, cache)
            key = (F(rec['lam']), F(rec['mu']), bool(rec['op']))
        else:
            raise AssertionError(rec['mode'])
        p = tuple(rec['p'])
        byp.setdefault(p, []).append((rec['mode'], key, lb))
        if minlb is None or lb < minlb:
            minlb = lb
        if verbose and (i + 1) % 1000 == 0:
            print(f'  q={q} records checked {i+1}/{len(recs)} elapsed {time.time()-t0:.1f}s', flush=True)
    got = set(byp)
    missing = exp - got
    extra = got - exp
    assert not missing and not extra, (len(missing), len(extra), list(missing)[:2], list(extra)[:2])
    want_cells = set(C.cells(q))
    nfree = ncell = 0
    cell_profiles = []
    for p, lst in byp.items():
        modes = [x[0] for x in lst]
        if modes == ['free']:
            nfree += 1
        else:
            assert all(m == 'cell' for m in modes) and len(modes) == len(want_cells), (p, len(modes))
            keys = [x[1] for x in lst]
            assert len(set(keys)) == len(want_cells) and set(keys) == want_cells, ('cell coverage', p)
            ncell += 1
            cell_profiles.append(p)
    return dict(q=q, path=os.path.relpath(path, REPO), sha256=sha256_file(path),
                records=len(recs), profiles=len(byp), expected_profiles=len(exp),
                residual_counts=res_counts, free_profiles=nfree, cell_profiles=ncell,
                cells_per_profile=len(want_cells), min_lb=str(minlb),
                elapsed=round(time.time() - t0, 1))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, default=18)
    ap.add_argument('--file', default=None)
    args = ap.parse_args()
    path = args.file or os.path.join(M5, 'certs', 'new_q%d.jsonl.gz' % args.q)
    print(json.dumps(check_file(args.q, path, True), indent=2, sort_keys=True))
    print('CROSSCHECK Q=%d PASSED' % args.q)
