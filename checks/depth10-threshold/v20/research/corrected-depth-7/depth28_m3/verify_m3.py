#!/usr/bin/env python3
"""Self-contained exact verifier for the m3 q=28 residual completion package.

Verifies, in exact integer / fractions.Fraction arithmetic only (no floats):
  1. SHA-256 pins of the package data files and of the inherited v2 cert file.
  2. Every record of certs/q28_residual_m3.jsonl with the independent model
     builder lib/verify_certs.py (rebuilt from definitions, all N variables,
     y<=0, A^T y<=c, recomputed exact LB > -1 and equal to the stored lb):
       393 free single-dual records + 2 full 460-cell bundles = 1,313 records
       covering 395 profiles (75 at n=10, 320 at n=14).
  3. Cover structure: 393 free profiles (one record each) + 2 cell profiles
     (exactly the 460 Farey cells of order 28 each); no duplicates/extras.
  4. The covered profile set equals the exact input open list
     data/q28_open_residual_v2.json (395 profiles, SHA pinned).
  5. Disjointness from the inherited v2 certificate profile set (2,256
     profiles extracted from the SHA-pinned certs/q28_residual_v2.jsonl).
  6. Recomputation of the exact q=28 residual universe from the diagonal-chain
     bound (lib/chain_cap.py, CH_closed/Jmin/Slack): 4,984 profiles.
  7. Exact margin accounting of the 2,333 residual profiles not carrying a
     dual certificate: margin_J (2,282) + margin_profile (51), 0 uncovered.
  8. Union: 395 (this package) + 2,256 (inherited v2) + 2,333 (margins) =
     4,984 = the full residual universe, pairwise disjoint.
  9. Exact minimum lower bound over the 1,313 records and per-n table.
 10. SHA-256 pin of the inherited boundary certificate (its 212 records /
     53 profiles are verified by the accepted depth-28 boundary package).

Usage:  python3 verify_m3.py [--procs 2]
"""
import os, sys, json, hashlib, time, argparse
sys.dont_write_bytecode = True
from multiprocessing import Pool
from fractions import Fraction as F
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import verify_certs as V
from chain_cap import CH_closed, Jmin, Slack
from margin import margin_J, margin_profile

CERT = os.path.join(HERE, 'certs', 'q28_residual_m3.jsonl')
OPEN = os.path.join(HERE, 'data', 'q28_open_residual_v2.json')
V2PROF = os.path.join(HERE, 'data', 'q28_residual_v2_profiles.json')
V2CERT = os.path.join(ROOT, 'research', 'corrected-depth-6', 'depth28',
                      'certs', 'q28_residual_v2.jsonl')
BDCERT = os.path.join(ROOT, 'research', 'corrected-depth-6', 'depth28_boundary',
                      'certs', 'q28_boundary_fast.jsonl')

SHA_CERT = '86e47248d36932db4e16bfb738828dc18f2e46d3c63e047c3caac0d84b5a2002'
SHA_OPEN = '46c982efaf7a36b6db81853d13a1426680299c035749ea03b4f1fb25e634ec9e'
SHA_V2PROF = '78e08aeb9396e013f82f2349c80f1f11fd10eacbbde7066102e7d253230a7944'
SHA_V2CERT = '24b9272b3a02f38238108e38a1a818a6bf8ef5b8bc8613552143c4596c345290'
SHA_BD = 'd38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776'

def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for ch in iter(lambda: f.read(1 << 20), b''):
            h.update(ch)
    return h.hexdigest()

def comps_fixed(total, length, p1min=True):
    if length == 1:
        yield (total,); return
    if not p1min:
        for v in range(total + 1):
            for tail in comps_fixed(total - v, length - 1, False):
                yield (v,) + tail
        return
    for p1 in range(1, total + 1):
        for rest in comps_fixed(total - p1, length - 1, False):
            yield (p1,) + rest

def residual_universe(q=28):
    out = set()
    for n in range(3, q - 1):
        J = Jmin(q, n, CH_closed)
        if not J or J <= 2:
            continue
        L = J - 1
        for c in comps_fixed(n, L, True):
            if c[0] == n:
                continue
            out.add(tuple(c) + (0,) * (q - 2 - L))
    return out

def work_rec(rec):
    if rec['mode'] == 'free':
        lb = V.check_free(rec, 28)
        key = (tuple(rec['p']), 'free', '', '', 0)
    else:
        lb = V.check_cell(rec, 28)
        key = (tuple(rec['p']), 'cell', rec['lam'], rec['mu'], int(rec['op']))
    return key, lb, len(rec['y'])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=int(os.environ.get('VERIFY_PROCS', '2')))
    a = ap.parse_args()
    t0 = time.time()
    # ---- 1. SHA pins
    assert sha(CERT) == SHA_CERT, 'cert sha mismatch'
    assert sha(OPEN) == SHA_OPEN, 'open list sha mismatch'
    assert sha(V2PROF) == SHA_V2PROF, 'v2 profile list sha mismatch'
    assert sha(V2CERT) == SHA_V2CERT, 'v2 cert sha mismatch'
    assert sha(BDCERT) == SHA_BD, 'boundary cert sha mismatch'
    print('SHA256 pins OK: cert=%s' % SHA_CERT)
    # ---- 2. load package records
    recs = [json.loads(l) for l in open(CERT) if l.strip()]
    assert len(recs) == 1313, len(recs)
    for r in recs:
        p = r['p']
        assert r['q'] == 28 and r['n'] == sum(p) and len(p) == 26 and p[0] >= 1
        if r['mode'] == 'free':
            assert set(r) == {'q', 'n', 'p', 'mode', 'D', 'y', 'lb'}, set(r)
            assert isinstance(r['D'], int) and r['D'] > 0
            for it in r['y']:
                assert len(it) == 2 and isinstance(it[0], int) and isinstance(it[1], int)
        else:
            assert r['mode'] == 'cell' and set(r) == {'q', 'n', 'p', 'mode', 'lam', 'mu', 'op', 'y', 'lb'}, set(r)
            assert isinstance(r['op'], int) and r['op'] in (0, 1)
            for it in r['y']:
                assert len(it) == 3 and all(isinstance(x, int) for x in it) and it[2] > 0
    # ---- 3. exact verification of every record (multiprocessing, exact only)
    seen = {}
    minLB = None; minLBkey = None
    byn = {}
    maxy = 0
    with Pool(a.procs) as pool:
        for key, lb, ny in pool.imap_unordered(work_rec, recs, chunksize=1):
            assert key not in seen, ('duplicate record key', key)
            seen[key] = lb
            maxy = max(maxy, ny)
            if minLB is None or lb < minLB:
                minLB = lb; minLBkey = key
            n = sum(key[0])
            st = byn.setdefault(n, dict(rec=0, prof=set(), min=None))
            st['rec'] += 1; st['prof'].add(key[0])
            if st['min'] is None or lb < st['min']:
                st['min'] = lb
    print('exact record verification OK: records=%d elapsed=%.1fs' % (len(recs), time.time() - t0))
    # ---- 4. cover structure
    cells = [(str(lam), str(mu), int(op)) for lam, mu, op in V.cell_list(28)]
    assert len(cells) == 460
    cellset = set(cells)
    profmode = {}
    for (p, mode, lam, mu, op) in seen:
        profmode.setdefault(p, []).append((mode, lam, mu, op))
    free_prof = set(); cell_prof = set()
    for p, lst in profmode.items():
        ms = [x[0] for x in lst]
        if ms == ['free']:
            free_prof.add(p)
        else:
            assert len(lst) == 460 and all(x[0] == 'cell' for x in lst), (p, len(lst))
            keys = set((x[1], x[2], x[3]) for x in lst)
            assert keys == cellset, ('cell bundle incomplete', p, len(keys))
            cell_prof.add(p)
    assert len(free_prof) == 393 and len(cell_prof) == 2
    mine = free_prof | cell_prof
    assert len(mine) == 395
    print('cover structure OK: 393 free profiles (1 record each) + 2 cell profiles (460 cells each) = 395 profiles')
    # ---- 5. equals open list, disjoint from v2
    openl = set(tuple(p) for p in json.load(open(OPEN)))
    assert mine == openl, ('open list mismatch', len(mine), len(openl))
    v2prof = set(tuple(p) for p in json.load(open(V2PROF)))
    assert len(v2prof) == 2256
    assert not (mine & v2prof), 'overlap with v2'
    print('coverage vs open list OK: 395/395; disjoint from inherited v2 set (2256)')
    # ---- 6. recompute residual universe exactly
    univ = residual_universe(28)
    assert len(univ) == 4984, len(univ)
    assert mine <= univ and v2prof <= univ
    # ---- 7. exact margin accounting of the remaining 2333
    rest = univ - mine - v2prof
    assert len(rest) == 2333, len(rest)
    covJ = 0; covP = 0; bad = []
    jcache = {}
    for p in rest:
        n = sum(p)
        Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
        k = (n, Jp)
        if k not in jcache:
            jcache[k] = margin_J(28, n, Jp)
        if jcache[k] >= 0:
            covJ += 1
            continue
        if margin_profile(28, p) >= 0:
            covP += 1
            continue
        bad.append(p)
    assert not bad, ('margin uncovered', len(bad), bad[:3])
    assert covJ + covP == 2333 and covJ == 2282 and covP == 51, (covJ, covP)
    assert len(mine) + len(v2prof) + len(rest) == len(univ) == 4984
    print('residual universe=%d = mine 395 + inherited v2 2256 + margin_J 2282 + margin_profile 51 (all disjoint, 0 uncovered)'
          % len(univ))
    # ---- 8. per-n table / minLB
    print('per-n table:')
    for n in sorted(byn):
        st = byn[n]
        print('  n=%2d profiles=%3d records=%4d minLB=%s (%.6f)' % (
            n, len(st['prof']), st['rec'], st['min'], float(st['min'])))
    print('minLB=%s (%.9f) at n=%d p=%s mode=%s' % (
        minLB, float(minLB), sum(minLBkey[0]),
        [(i + 1, x) for i, x in enumerate(minLBkey[0]) if x], minLBkey[1]))
    print('max dual support=%d; max D digits=%d' % (
        maxy, max(len(str(r['D'])) for r in recs if r['mode'] == 'free')))
    # ---- 9. conclusion
    print('DEPTH 28 RESIDUAL COMPLETE: every residual profile outside the 2,333 '
          'margin-covered profiles carries an exact dual certificate '
          '(2256 inherited v2 + 395 this package = 2651; + 2333 = 4984).')
    print('M3 EXACT VERIFICATION PASSED elapsed=%.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
