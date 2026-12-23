#!/usr/bin/env python3
"""Exact verifier for the depth-28 residual completion package (m4).

Default (fast, self-contained):
  * checks SHA-256 of the package certificate/data files;
  * verifies all 854 new exact dual records with the independent exact
    model builder lib/verify_certs.py (integer / fractions.Fraction only);
  * checks record counts, per-profile coverage of the 395 open profiles,
    full 460-cell bundle for p=(1,9,0^24), disjointness and min exact LB.

--full-v2 additionally:
  * checks SHA-256 of the accepted v2 residual certificate (4092 records)
    and boundary certificate;
  * re-verifies all 4092 v2 records exactly;
  * recomputes the 4984-profile q=28 residual universe from the exact
    diagonal-chain reduction (lib/chain_cap.py, no stored cap table);
  * checks certified v2 (2256) union our package (395) are disjoint and
    cover all 2651 non-margin profiles, and that exact margin_J /
    margin_profile covers the remaining 2333 profiles (uncovered=0).

No floating point is used anywhere in this script.
"""
import os, sys, json, hashlib, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
MDIR = os.path.abspath(os.path.join(HERE, '..'))
ROOT = os.path.abspath(os.path.join(MDIR, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(MDIR, 'lib'))
import verify_certs as V
import chain_cap
import margin

Q = 28
FREE_FN = os.path.join(MDIR, 'certs/q28_open_free.jsonl')
CELL_FN = os.path.join(MDIR, 'certs/q28_open_cells_hard.jsonl')
OPEN_FN = os.path.join(MDIR, 'data/q28_open_residual_v2.json')
V2_FN = os.path.join(ROOT, 'research/corrected-depth-6/depth28/certs/q28_residual_v2.jsonl')
BD_FN = os.path.join(ROOT, 'research/corrected-depth-6/depth28/certs/q28_boundary_fast.jsonl')

EXPECT_SHA = {
    'certs/q28_open_free.jsonl': 'f6a4493a39ab9a4a229603d35947070a92e280d46d2d3563ec76ff3431ae9490',
    'certs/q28_open_cells_hard.jsonl': '7647aaa2b9108791e388c60285ef2e9525a96628b1d8266821df0994715f6827',
    'data/q28_open_residual_v2.json': '46c982efaf7a36b6db81853d13a1426680299c035749ea03b4f1fb25e634ec9e',
}
SHA_V2 = '24b9272b3a02f38238108e38a1a818a6bf8ef5b8bc8613552143c4596c345290'
SHA_BD = 'd38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776'
SHA_VERIFY_CERTS = '41206c38a907aacaac2ed827a96c295f09640038ee1cdd0fa4800ce91c547da8'


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


_G = {}


def init_worker():
    _G['free'] = [l for l in open(FREE_FN) if l.strip()]
    _G['cell'] = [l for l in open(CELL_FN) if l.strip()]


def work_own(task):
    kind, idx = task
    rec = json.loads(_G[kind][idx])
    p = tuple(rec['p'])
    if kind == 'free':
        lb = V.check_free(rec, Q)
        key = None
    else:
        lb = V.check_cell(rec, Q)
        key = (rec['lam'], rec['mu'], int(rec['op']))
    return kind, p, rec.get('mode'), key, lb


def init_v2():
    _G['v2'] = [l for l in open(V2_FN) if l.strip()]


def work_v2(idx):
    rec = json.loads(_G['v2'][idx])
    p = tuple(rec['p'])
    if rec['mode'] == 'free':
        lb = V.check_free(rec, Q)
        key = None
    else:
        lb = V.check_cell(rec, Q)
        key = (rec['lam'], rec['mu'], int(rec['op']))
    return p, rec['mode'], key, lb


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


def exp_residual(q):
    """Recompute J_min(q,n) from the exact diagonal-chain bound (chain_cap)."""
    out = set()
    for n in range(3, q - 1):
        J = chain_cap.Jmin(q, n, chain_cap.CH_closed)
        if not J or J <= 2:
            continue
        L = J - 1
        for c in comps_fixed(n, L, True):
            if c[0] == n:
                continue
            out.add(tuple(c) + (0,) * (q - 2 - L))
    return out


def fmt_lb(lb):
    return '%d/%d (%.6f)' % (lb.numerator, lb.denominator, float(lb))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--full-v2', action='store_true')
    ap.add_argument('--procs', type=int, default=2)
    a = ap.parse_args()
    t0 = time.time()
    print('== package SHA-256 ==')
    for rel, exp in EXPECT_SHA.items():
        got = sha(os.path.join(MDIR, rel))
        assert got == exp, (rel, got, exp)
        print(' OK', got, rel)
    assert sha(os.path.join(MDIR, 'lib/verify_certs.py')) == SHA_VERIFY_CERTS
    print(' OK', SHA_VERIFY_CERTS, 'lib/verify_certs.py (verbatim copy of accepted independent checker)')

    open_list = [tuple(p) for p in json.load(open(OPEN_FN))]
    open_set = set(open_list)
    assert len(open_list) == 395 and len(open_set) == 395
    n10 = sum(1 for p in open_set if sum(p) == 10)
    n14 = sum(1 for p in open_set if sum(p) == 14)
    assert (n10, n14) == (75, 320), (n10, n14)

    nfree = sum(1 for l in open(FREE_FN) if l.strip())
    ncell = sum(1 for l in open(CELL_FN) if l.strip())
    assert (nfree, ncell) == (394, 460), (nfree, ncell)
    tasks = [('free', i) for i in range(nfree)] + [('cell', i) for i in range(ncell)]
    free_profs = set(); cell_profs = {}
    minLB = None; minLBdesc = None; minfree = None; minfree_p = None
    mincell = None; mincell_desc = None
    with Pool(a.procs, initializer=init_worker) as pool:
        for kind, p, mode, key, lb in pool.imap_unordered(work_own, tasks, chunksize=4):
            if kind == 'free':
                assert mode == 'free'
                assert p not in free_profs, ('duplicate free profile', p)
                free_profs.add(p)
                if minfree is None or lb < minfree:
                    minfree = lb; minfree_p = p
            else:
                assert mode == 'cell' and p == tuple([1, 9] + [0] * 24), p
                cell_profs.setdefault(p, set()).add(key)
                if mincell is None or lb < mincell:
                    mincell = lb; mincell_desc = (p, key)
            if minLB is None or lb < minLB:
                minLB = lb; minLBdesc = (kind, p, key)
    assert len(free_profs) == 394 and set(cell_profs) == {tuple([1, 9] + [0] * 24)}
    cellkeys = set((str(la), str(mu), int(op)) for la, mu, op in V.cell_list(Q))
    assert len(cellkeys) == 460
    assert cell_profs[tuple([1, 9] + [0] * 24)] == cellkeys, 'incomplete cell bundle'
    assert free_profs.isdisjoint(cell_profs)
    assert free_profs | set(cell_profs) == open_set, 'coverage mismatch with open list'
    print('== new exact certificates ==')
    print(' free records=%d distinct profiles=%d' % (nfree, len(free_profs)))
    print(' cell records=%d profiles=1 complete 460-cell bundle' % ncell)
    print(' union profiles=%d == open_residual_v2 (%d at n=10, %d at n=14); disjoint=yes'
          % (len(free_profs | set(cell_profs)), n10, n14))
    print(' all 854 record lower bounds > -1: YES (exact Fraction checks in verify_certs)')
    print(' min exact LB over new records =', fmt_lb(minLB), 'at', minLBdesc)
    print(' min exact free LB =', fmt_lb(minfree), 'at', [(i+1, v) for i, v in enumerate(minfree_p) if v])
    print(' min exact cell LB =', fmt_lb(mincell), 'at', mincell_desc)
    print(' own verification elapsed %.1fs' % (time.time() - t0), flush=True)

    if not a.full_v2:
        print('PACKAGE VERIFICATION PASSED (own 854 records + open-list coverage)')
        return

    print('== full depth-28 residual assembly (v2 + package) ==')
    gotv2 = sha(V2_FN)
    assert gotv2 == SHA_V2, (gotv2, SHA_V2)
    print(' OK', gotv2, 'v2 residual certificate')
    gotbd = sha(BD_FN)
    assert gotbd == SHA_BD, (gotbd, SHA_BD)
    print(' OK', gotbd, 'q28 boundary certificate (unchanged; checked by SHA)')

    nv2 = sum(1 for l in open(V2_FN) if l.strip())
    assert nv2 == 4092, nv2
    v2byp = {}
    v2min = None; v2minp = None
    with Pool(a.procs, initializer=init_v2) as pool:
        for p, mode, key, lb in pool.imap_unordered(work_v2, range(nv2), chunksize=4):
            v2byp.setdefault(p, []).append((mode, key))
            if v2min is None or lb < v2min:
                v2min = lb; v2minp = p
    assert len(v2byp) == 2256, len(v2byp)
    modes = {'free': 0, 'cell': 0}
    for p, lst in v2byp.items():
        ms = [x[0] for x in lst]
        if ms == ['free']:
            modes['free'] += 1
        else:
            keys = [x[1] for x in lst]
            assert 'free' not in ms and len(keys) == len(set(keys)) == 460 and set(keys) == cellkeys, p
            modes['cell'] += 1
    print(' v2 records=%d profiles=%d modes=%s minLB=%s at %s'
          % (nv2, len(v2byp), modes, fmt_lb(v2min), [(i+1, v) for i, v in enumerate(v2minp) if v]))

    v2set = set(v2byp)
    assert v2set.isdisjoint(open_set), 'v2 profile overlaps new package'
    assert len(v2set) + len(open_set) == 2651

    exp = exp_residual(Q)
    assert len(exp) == 4984, len(exp)
    assert v2set <= exp and open_set <= exp
    assert (v2set | open_set) <= exp
    print(' recomputed residual universe via chain_cap = %d profiles' % len(exp))

    # margin coverage on all profiles not v2-certified
    rest = exp - v2set
    cache = {}
    coveredJ = []; coveredP = []; uncovered = []
    for p in rest:
        n = sum(p)
        Jp = max(j for j in range(1, len(p) + 1) if p[j - 1] > 0)
        key = (n, Jp)
        if key not in cache:
            cache[key] = margin.margin_J(Q, n, Jp)
        if cache[key] >= 0:
            coveredJ.append(p); continue
        if margin.margin_profile(Q, p) >= 0:
            coveredP.append(p); continue
        uncovered.append(p)
    uncovered = set(uncovered)
    print(' not-v2-certified=%d: margin_J=%d margin_profile=%d uncovered=%d'
          % (len(rest), len(coveredJ), len(coveredP), len(uncovered)))
    assert len(coveredJ) == 2282 and len(coveredP) == 51, (len(coveredJ), len(coveredP))
    assert uncovered == open_set, ('uncovered set != open list', len(uncovered), len(open_set))
    assert len(v2set) + len(open_set) + len(coveredJ) + len(coveredP) == len(exp)
    print(' certified: v2 %d + new 395 = %d; margin: %d; total residual universe %d; uncovered=0'
          % (len(v2set), len(v2set) + 395, len(coveredJ) + len(coveredP), len(exp)))
    print('FULL DEPTH-28 RESIDUAL EXACT VERIFICATION PASSED elapsed=%.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
