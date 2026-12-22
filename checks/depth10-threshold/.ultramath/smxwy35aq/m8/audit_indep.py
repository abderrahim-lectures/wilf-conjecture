#!/usr/bin/env python3
"""Independent exact audit of the existing q=11/12 base certificate files.

Reconstructs the LP model from the definitions with model_indep.py (exact
Fraction arithmetic only), checks every stored dual vector (sparsity, y<=0,
A^T y <= c), compares the exact weak-duality lower bound with the stored lb,
checks L_B = lb + Phi_q(n) - B_q(n) > -1, and checks full profile/cell
coverage (non-concentrated p, p_{q-1}=0, 1<=p_1<=n, all Farey cells).

Usage: python3 audit_indep.py [file ...]
With no arguments audits all eight files.
"""
import gzip, json, os, sys, time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model_indep as M

ROOT = '../../../research/corrected-general-q10/m6_ext/out'
FILES = [f'base_q{q}_n{n}.jsonl.gz' for q in (11, 12) for n in (3, 4, 5, 6)]


def check_chunk(args):
    q, chunk = args
    bad = []
    seen = []
    mn = None
    for r in chunk:
        try:
            p = tuple(r['p'])
            lam = F(r['lam']); mu = F(r['mu']); op = bool(r['op'])
            model = M.build_model(p, lam, mu, op, q)
            lb = M.verify_dual(model, r['y'])
            stored = F(r['lb'][0], r['lb'][1])
            if lb != stored:
                bad.append((p, str(lam), str(mu), op, 'lb_mismatch', str(lb), str(stored)))
                continue
            n = sum(p)
            lbB = lb + M.Phi(q, n) - M.Bfun(q, n)
            if not (lbB > F(-1)):
                bad.append((p, str(lam), str(mu), op, 'lbB', str(lbB)))
                continue
            seen.append((p, str(lam), str(mu), op))
            if mn is None or lbB < mn[0]:
                mn = (lbB, (p, str(lam), str(mu), op))
        except Exception as e:
            bad.append(('EXC', str(e), repr(r)[:200]))
    return bad, seen, mn


def audit_file(fn, procs=4):
    q = 11 if 'q11' in fn else 12
    n = int(fn.split('_n')[1].split('.')[0])
    t0 = time.time()
    recs = []
    with gzip.open(os.path.join(ROOT, fn), 'rt') as f:
        for line in f:
            if line.strip():
                recs.append(json.loads(line))
    chunks = [recs[i:i+200] for i in range(0, len(recs), 200)]
    seen = set(); bad = []; mn = None
    with Pool(procs) as pool:
        for bd, ss, m in pool.imap_unordered(check_chunk, [(q, c) for c in chunks]):
            bad.extend(bd)
            for key in ss:
                if key in seen:
                    bad.append(('DUP', key))
                seen.add(key)
            if m is not None and (mn is None or m[0] < mn[0]):
                mn = m
    # expected coverage of non-concentrated profiles x all cells
    expected = set()
    for p in M.profiles_p0(n, q):
        if all(x == 0 for x in p[1:-1]):
            continue
        for lam, mu, op in M.cells(q):
            expected.add((tuple(p), str(lam), str(mu), op))
    missing = expected - seen
    extra = seen - expected
    ok = not bad and not missing and not extra
    print(f'q={q} n={n} file={fn} cases={len(seen)} expected={len(expected)} '
          f'bad={len(bad)} missing={len(missing)} extra={len(extra)} '
          f'min_lbB={mn[0] if mn else None} at {mn[1] if mn else None} '
          f'elapsed={time.time()-t0:.1f}s', flush=True)
    if bad:
        print('  first bad:', bad[:3], flush=True)
    return ok


if __name__ == '__main__':
    files = sys.argv[1:] or FILES
    allok = True
    for fn in files:
        allok &= audit_file(fn)
    print('ALL INDEPENDENT AUDITS PASSED' if allok else 'AUDIT FAILED')
    raise SystemExit(0 if allok else 1)
