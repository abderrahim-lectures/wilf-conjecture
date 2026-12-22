#!/usr/bin/env python3
"""Independent exact verifier for depth-q residual profile dual certificates.

Model builder is the independent implementation in
research/corrected-q1112/verify_certs.py (own type enumeration, windows,
Fraction/integer arithmetic).  Checks for every stored record:
  free: D>0 integer, y_i<=0, A^T y <= D c, exact LB > -1, stored lb match;
  cell: rational y_i<=0, A^T y <= c, exact LB > -1, stored lb match;
and full coverage: each expected profile has either exactly one free record
or exactly the complete Farey cell list of depth q (no duplicates/extra).

Usage: python3 verify_q.py --q 18 certs/new_q18.jsonl.gz [...]
"""
import os, sys, json, gzip, time, argparse, hashlib
from math import comb
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
import verify_certs as V


def Br(n, r): return comb(n + r - 2, r)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Phi(q, n): return n * n - comb(n + q - 2, q - 1)


def check_free_full(rec, q):
    p = tuple(rec['p']); n = sum(p)
    assert rec['q'] == q and rec['n'] == n and len(p) == q - 2 and p[0] >= 1
    model = V.build_free_independent(p, q)
    D = rec['D']; rows = model['rows']; N = model['N']; c = model['c']
    assert isinstance(D, int) and D > 0
    acc = [0] * N; dobj = 0; seen = set()
    for ri, num in rec['y']:
        assert 0 <= ri < len(rows) and ri not in seen and isinstance(num, int) and num <= 0
        seen.add(ri)
        d, ub = rows[ri]; dobj += num * ub
        for k, a in d.items():
            acc[k] += num * a
    for k in range(N):
        assert acc[k] <= D * c[k], ('free dual infeasible', q, p, k, acc[k], D * c[k])
    L0 = F(model['const']) + F(dobj, D)
    LB = L0 + (Phi(q, n) - Bfun(q, n))
    assert LB > -1, ('free lb <= -1', q, p, LB)
    assert F(rec['lb'][0], rec['lb'][1]) == LB, ('free lb mismatch', q, p)
    return LB


def check_cell_full(rec, q):
    p = tuple(rec['p']); n = sum(p)
    assert rec['q'] == q and rec['n'] == n and len(p) == q - 2 and p[0] >= 1
    lam = F(rec['lam']); mu = F(rec['mu']); op = bool(rec['op'])
    model = V.build_cell_independent(p, lam, mu, op, q)
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [F(0)] * N; dobj = F(0); seen = set()
    for ri, num, den in rec['y']:
        assert 0 <= ri < len(rows) and ri not in seen and den > 0
        seen.add(ri)
        yi = F(num, den); assert yi <= 0
        d, ub = rows[ri]; dobj += yi * ub
        for k, a in d.items():
            acc[k] += yi * a
    for k in range(N):
        assert acc[k] <= c[k], ('cell dual infeasible', q, p, str(lam), str(mu), op, k, acc[k], c[k])
    LB = model['const'] + dobj + (Phi(q, n) - Bfun(q, n))
    assert LB > -1, ('cell lb <= -1', q, p, str(lam), str(mu), op, LB)
    assert F(rec['lb'][0], rec['lb'][1]) == LB, ('cell lb mismatch', q, p)
    return LB


def comps_fixed(total, length, p1min=True):
    if length == 1:
        yield (total,)
        return
    if not p1min:
        for v in range(total + 1):
            for tail in comps_fixed(total - v, length - 1, False):
                yield (v,) + tail
        return
    for p1 in range(1, total + 1):
        for rest in comps_fixed(total - p1, length - 1, False):
            yield (p1,) + rest


def exp_profiles(q, table_path):
    T = json.load(open(table_path))
    out = set()
    for n in range(3, q - 1):
        ent = T.get(str(q), {}).get(str(n))
        if not ent:
            continue
        J = ent.get('Jmin')
        if not J or J <= 2:
            continue
        L = J - 1
        for c in comps_fixed(n, L, True):
            if c[0] == n:
                continue
            out.add(tuple(c) + (0,) * (q - 2 - L))
    for n in (q - 1, q):
        for p2 in range(1, n):
            out.add((n - p2, p2) + (0,) * (q - 4))
    return out


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--table', default=os.path.join(REPO, '.ultramath/smxxp7k8a/m6/out/cap_table.json'))
    ap.add_argument('files', nargs='+')
    a = ap.parse_args()
    q = a.q
    t0 = time.time()
    recs = []
    for fn in a.files:
        with gzip.open(fn, 'rt') as f:
            for line in f:
                if line.strip():
                    recs.append(json.loads(line))
    print('loaded', len(recs), 'records from', len(a.files), 'file(s); elapsed %.1f' % (time.time() - t0), flush=True)
    byp = {}
    pern = {}
    minlb = None
    for i, rec in enumerate(recs):
        assert rec['q'] == q
        p = tuple(rec['p'])
        if rec['mode'] == 'free':
            lb = check_free_full(rec, q)
            key = None
        else:
            assert rec['mode'] == 'cell'
            lb = check_cell_full(rec, q)
            key = (rec['lam'], rec['mu'], rec['op'])
        byp.setdefault(p, []).append((rec['mode'], key, lb))
        n = sum(p)
        st = pern.setdefault(n, {'prof': set(), 'free': 0, 'cell': 0, 'minlb': None})
        st['prof'].add(p); st[rec['mode']] += 1
        if st['minlb'] is None or lb < st['minlb']:
            st['minlb'] = lb
        if minlb is None or lb < minlb:
            minlb = lb
        if (i + 1) % 500 == 0:
            print(' checked', i + 1, '/', len(recs), 'elapsed %.1f' % (time.time() - t0), flush=True)
    exp = exp_profiles(q, a.table)
    missing = exp - set(byp); extra = set(byp) - exp
    badcov = []
    cellkeys = set((str(lam), str(mu), int(op)) for lam, mu, op in V.cell_list(q))
    modes = {'free': 0, 'cell': 0}
    for p, lst in byp.items():
        ms = [x[0] for x in lst]
        if ms == ['free']:
            modes['free'] += 1
        else:
            keys = [x[1] for x in lst]
            if 'free' in ms or len(keys) != len(set(keys)) or set(keys) != cellkeys:
                badcov.append(p)
            else:
                modes['cell'] += 1
    print('profiles expected=%d seen=%d missing=%d extra=%d badcov=%d modes=%s' % (
        len(exp), len(byp), len(missing), len(extra), len(badcov), modes), flush=True)
    for n in sorted(pern):
        st = pern[n]
        print('  n=%2d profiles=%5d free=%5d cell=%5d minLB=%s (%.6f)' % (
            n, len(st['prof']), st['free'], st['cell'], st['minlb'], float(st['minlb'])), flush=True)
    print('global minLB', minlb, flush=True)
    for fn in a.files:
        print('SHA256', sha256(fn), fn, flush=True)
    assert not missing and not extra and not badcov, (list(missing)[:3], list(extra)[:3], badcov[:3])
    print('EXACT VERIFICATION PASSED q=%d; elapsed %.1f' % (q, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
