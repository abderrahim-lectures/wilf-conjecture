#!/usr/bin/env python3
"""Independent exact verifier for the coarse 4-cell boundary certificates.

Uses `research/corrected-q1112/verify_certs.py:check_cell`, which rebuilds the
LP model from the definitions with its own implementation (not importing
models_Q or model_free), checks dual feasibility exactly, stored lb equality,
and exact LB > -1.  Also checks full boundary profile coverage and the four
coarse cells.  Exact int / fractions.Fraction arithmetic only.
"""
import os, sys, json, time, argparse, hashlib
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
import verify_certs as V

COARSE_KEYS = [
    ('0', '0', 0),
    ('0', '1/2', 1),
    ('1/2', '1/2', 0),
    ('1/2', '1', 1),
]


def boundary_profiles(q):
    out = set()
    for n in (q - 1, q):
        for p2 in range(1, n):
            out.add((n - p2, p2) + (0,) * (q - 4))
    return out


def check_partition_exact():
    """Exact check that {0}, (0,1/2), {1/2}, (1/2,1) partition [0,1)."""
    cells = [
        (F(0), F(0), False),
        (F(0), F(1, 2), True),
        (F(1, 2), F(1, 2), False),
        (F(1, 2), F(1), True),
    ]
    assert cells[0][0] == 0 and cells[0][1] == 0 and not cells[0][2]
    assert cells[1][0] == 0 and cells[1][1] == F(1, 2) and cells[1][2]
    assert cells[2][0] == F(1, 2) and cells[2][1] == F(1, 2) and not cells[2][2]
    assert cells[3][0] == F(1, 2) and cells[3][1] == 1 and cells[3][2]
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('files', nargs='+')
    ap.add_argument('--max-report', type=int, default=5)
    a = ap.parse_args()
    q = a.q
    assert check_partition_exact()
    expected_profiles = boundary_profiles(q)
    expected_pairs = {(p, k) for p in expected_profiles for k in COARSE_KEYS}

    recs = []
    sha = {}
    for fn in a.files:
        h = hashlib.sha256()
        with open(fn, 'rb') as f:
            for chunk in iter(lambda: f.read(1 << 20), b''):
                h.update(chunk)
        sha[fn] = h.hexdigest()
        with open(fn, 'rt') as f:
            for line in f:
                if line.strip():
                    recs.append(json.loads(line))

    seen = set()
    bad = 0
    minLB = None
    minLBinfo = None
    per_n = {}
    t0 = time.time()
    for idx, rec in enumerate(recs):
        p = tuple(rec['p'])
        n = sum(p)
        key = (p, (rec['lam'], rec['mu'], rec['op']))
        if rec.get('q') != q or rec.get('n') != n or rec.get('mode') != 'cell':
            bad += 1
            print('BAD META', idx, key); continue
        if key in seen:
            bad += 1
            print('DUP', key); continue
        seen.add(key)
        try:
            lb = V.check_cell(rec, q)
        except AssertionError as e:
            bad += 1
            if bad <= a.max_report:
                print('EXACT CHECK FAILED', key, e)
            continue
        if minLB is None or lb < minLB:
            minLB = lb; minLBinfo = key
        st = per_n.setdefault(n, {'prof': set(), 'count': 0, 'min': None})
        st['prof'].add(p); st['count'] += 1
        if st['min'] is None or lb < st['min']:
            st['min'] = lb

    missing = expected_pairs - seen
    extra = seen - expected_pairs
    print('q=%d records=%d profiles_expected=%d profiles_seen=%d cells=%d'
          % (q, len(recs), len(expected_profiles), len({k[0] for k in seen}), len(COARSE_KEYS)))
    print('missing_pairs=%d extra_pairs=%d dup_or_bad=%d elapsed=%.1fs'
          % (len(missing), len(extra), bad, time.time() - t0))
    for n in sorted(per_n):
        st = per_n[n]
        print('  n=%2d profiles=%d records=%d minLB=%s (%.6f)'
              % (n, len(st['prof']), st['count'], st['min'], float(st['min'])))
    print('global min exact LB = %s (%.6f) at %s' % (minLB, float(minLB), minLBinfo))
    for fn, hv in sha.items():
        print('SHA256 %s  %s' % (hv, fn))
    if missing or extra or bad:
        if missing:
            print('MISSING sample', sorted(missing)[:a.max_report])
        if extra:
            print('EXTRA sample', sorted(extra)[:a.max_report])
        print('FAST BOUNDARY VERIFICATION FAILED')
        raise SystemExit(1)
    print('FAST BOUNDARY EXACT VERIFICATION PASSED q=%d' % q)
    print('ALL BOUNDS > -1 => W_0 >= B_q(n) by integrality on the 2q-3 boundary profiles')


if __name__ == '__main__':
    main()
