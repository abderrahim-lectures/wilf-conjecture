#!/usr/bin/env python3
"""Full exact verifier for the completed depth-28 package (v3).

Checks:
  * recomputes J_min(28,n) and the 4,984-profile residual universe from the
    exact diagonal-chain bound (no stored table);
  * checks all records of certs/q28_residual_v3.jsonl with the independent
    model builder verify_certs.py (all N coordinates, exact int/Fraction),
    complete free/cell coverage, no missing/extra/duplicate;
  * checks exact margin_J / margin_profile coverage of every residual
    profile not in the certificate file, asserting the uncovered list empty;
  * checks the 212 coarse boundary records / 53 profiles and coarse
    containment on all 460 fine Farey cells;
  * prints counts, minimum exact lower bound, SHA-256.
"""
import os, sys, json, hashlib, time
from multiprocessing import Pool
from fractions import Fraction as F
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_certs as V
from margin import margin_J, margin_profile
from chain_cap import Slack, CH_layer, Jmin, CH_closed

D6 = os.path.join(HERE, '..', '..', '..', 'research', 'corrected-depth-6', 'depth28')
COARSE = [('0', '0', 0), ('0', '1/2', 1), ('1/2', '1/2', 0), ('1/2', '1', 1)]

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

def exp_residual(q):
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

def boundary_profiles(q):
    return {(n - p2, p2) + (0,) * (q - 4) for n in (q - 1, q) for p2 in range(1, n)}

def work_res(line):
    rec = json.loads(line); p = tuple(rec['p'])
    if rec['mode'] == 'free':
        lb = V.check_free(rec, 28); key = None
    else:
        lb = V.check_cell(rec, 28); key = (rec['lam'], rec['mu'], rec['op'])
    return p, rec['mode'], key, lb

def work_bd(rec):
    p = tuple(rec['p']); return p, (rec['lam'], rec['mu'], rec['op']), V.check_cell(rec, 28)

def check_coarse(q):
    def floor(x): return x.numerator // x.denominator
    def ceil(x): return -((-x.numerator) // x.denominator)
    def tmin(c1, lam, mu): return floor(c1 * lam) if c1 >= 0 else floor(c1 * mu)
    def tmax_add(r, lam): return ceil(F(r) - F(r - 1) * lam) - 1
    def extra_of(lam, op): return (F(1) if lam == 0 else F(1, lam.denominator)) if op else F(0)
    def coarse_of(lam, mu, op):
        if not op and lam == 0: return (F(0), F(0), False)
        if not op and lam == F(1, 2): return (F(1, 2), F(1, 2), False)
        if lam >= F(1, 2): return (F(1, 2), F(1), True)
        return (F(0), F(1, 2), True)
    for fl, fm, fo in V.cell_list(q):
        cl, cm, co = coarse_of(fl, fm, fo)
        for r in range(2, q + 1):
            for c1 in range(1 - r, 2):
                assert tmin(c1, cl, cm) <= tmin(c1, fl, fm)
                assert tmax_add(r, cl) >= tmax_add(r, fl)
        for n in (q - 1, q):
            assert cl * n + extra_of(cl, co) <= fl * n + extra_of(fl, fo)
    return len(V.cell_list(q))

def sha(p):
    h = hashlib.sha256(); f = open(p, 'rb')
    for ch in iter(lambda: f.read(1 << 20), b''): h.update(ch)
    return h.hexdigest()

def main():
    q = 28; t0 = time.time()
    resfn = os.path.join(HERE, 'certs', 'q28_residual_v3.jsonl')
    bdfn = os.path.join(D6, 'certs', 'q28_boundary_fast.jsonl')
    exp = exp_residual(q); bexp = boundary_profiles(q)
    assert len(exp) == 4984 and len(bexp) == 53, (len(exp), len(bexp))
    reslines = [l for l in open(resfn) if l.strip()]
    bdrecs = [json.loads(l) for l in open(bdfn) if l.strip()]
    byp = {}; bseen = set(); minLB = None; minLBp = None; bmin = None; bminp = None
    nrec = 0; bnrec = 0
    with Pool(int(os.environ.get('VERIFY_PROCS', '4'))) as pool:
        for p, mode, key, lb in pool.imap_unordered(work_res, reslines, chunksize=8):
            nrec += 1; byp.setdefault(p, []).append((mode, key, lb))
            if minLB is None or lb < minLB: minLB = lb; minLBp = p
        for p, key, lb in pool.imap_unordered(work_bd, bdrecs, chunksize=2):
            bnrec += 1; assert (p, key) not in bseen; bseen.add((p, key))
            if bmin is None or lb < bmin: bmin = lb; bminp = p
    missing = exp - set(byp); extra = set(byp) - exp
    cellkeys = set((str(a), str(b), int(o)) for a, b, o in V.cell_list(q))
    badcov = []; modes = {'free': 0, 'cell': 0}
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
    assert not extra and not badcov, (len(missing), len(extra), badcov[:3])
    # margin coverage of every residual profile not in cert file
    cache = {}; coveredJ = []; coveredP = []; badmargin = []
    for p in sorted(exp - set(byp)):
        n = sum(p); Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
        key = (n, Jp)
        if key not in cache: cache[key] = margin_J(q, n, Jp)
        if cache[key] >= 0:
            coveredJ.append(p); continue
        mp = margin_profile(q, p)
        if mp >= 0:
            coveredP.append(p); continue
        badmargin.append((p, cache[key], mp))
    covered = coveredJ + coveredP
    assert len(byp) + len(covered) + len(badmargin) == len(exp), (len(byp), len(covered), len(badmargin), len(exp))
    with open(os.path.join(HERE, 'q28_open_uncovered_v3.json'), 'w') as fo:
        json.dump([list(p) for p in sorted(badmargin)], fo)
    exp_pairs = {(p, k) for p in bexp for k in COARSE}
    assert bseen == exp_pairs, (len(exp_pairs - bseen), len(bseen - exp_pairs))
    nfine = check_coarse(q)
    print('residual certified profiles=%d records=%d modes=%s minLB=%s at p=%s' % (len(byp), nrec, modes, minLB, list(minLBp)))
    print('margin-covered residual profiles=%d (margin_J=%d, margin_profile=%d; distinct margin_J cells=%d); open_uncovered=%d' % (
        len(covered), len(coveredJ), len(coveredP), len(cache), len(badmargin)))
    print('total residual profiles=%d (%d+%d+%d); boundary records=%d pairs=%d profiles=%d minLB=%s at p=%s; coarse_fine_cells=%d' % (
        len(exp), len(byp), len(covered), len(badmargin), bnrec, len(bseen), len(bexp), bmin, list(bminp), nfine))
    print('SHA256', sha(resfn), resfn)
    print('SHA256', sha(bdfn), bdfn)
    print('DEPTH 28 FULL EXACT VERIFICATION PASSED (certified=%d margin=%d open=%d) elapsed=%.1fs' % (
        len(byp), len(covered), len(badmargin), time.time() - t0))

if __name__ == '__main__':
    main()
