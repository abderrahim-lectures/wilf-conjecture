#!/usr/bin/env python3
"""Coordinator exact verifier for the 12 Farey-exception profiles closed by
m2's orbit-averaged active-multiset (orbit-indz) certificates.

Checks, in exact Fraction/int arithmetic only:
  * membership of every profile (q,n,p) and H in remaining_after_m1.json
    (SHA 90a00044...), and H == h_farey.H_cell(q,n) exactly;
  * complete coverage of the Farey cell list typewindow.cells(q);
  * for every cell record: exact dual feasibility y<=0, A^T y <= c on all
    coordinates of orbit_int.to_nonneg(orbit_int.build_orbit(...)), stored
    lb equals recomputed exact dual objective const + y^T b, and lb > H - 1;
  * disjoint profile set: 12 profiles; writes remaining 54-profile list.
"""
import os, sys, json, hashlib, time
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'code'))
import typewindow as tw
import h_farey
import orbit_int as oi

REM_FN = os.path.join(HERE, 'data', 'remaining_after_m1.json')
REM_SHA = '90a00044dfe8e875b23cf23c07d4f3b50a765785a226a3cec09210e207de819a'
CERT_DIR = os.path.join(HERE, 'certs', 'lp')

def sha(fn):
    return hashlib.sha256(open(fn, 'rb').read()).hexdigest()

def check_record(rec, model_nm):
    N = model_nm['N']
    acc = {}
    dobj = F(0)
    seen = set()
    for item in rec['dual_ineq']:
        assert len(item) == 3, item
        ri, num, den = item
        assert isinstance(ri, int) and isinstance(num, int) and isinstance(den, int)
        assert 0 <= ri < len(model_nm['rows']) and den > 0 and ri not in seen
        seen.add(ri)
        yi = F(num, den)
        assert yi <= 0, ('positive ineq dual', ri, yi)
        d, ub = model_nm['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    seen = set()
    for item in rec['dual_eq']:
        assert len(item) == 3, item
        ri, num, den = item
        assert isinstance(ri, int) and isinstance(num, int) and isinstance(den, int)
        assert 0 <= ri < len(model_nm['eqs']) and den > 0 and ri not in seen
        seen.add(ri)
        yi = F(num, den)
        d, ub = model_nm['eqs'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        v = acc.get(k, F(0))
        if v > model_nm['c'][k]:
            raise AssertionError(('infeasible dual', k, model_nm['vars'][k], v, model_nm['c'][k]))
    return model_nm['const'] + dobj

def main():
    t0 = time.time()
    assert sha(REM_FN) == REM_SHA
    rem = json.load(open(REM_FN))
    assert len(rem) == 66
    remmap = {(r['q'], r['n'], tuple(r['p'])): r for r in rem}
    files = sorted(f for f in os.listdir(CERT_DIR) if f.endswith('.json'))
    assert len(files) == 12, len(files)
    closed = set()
    minlb = None; mininfo = None; nrec = 0
    for fn in files:
        d = json.load(open(os.path.join(CERT_DIR, fn)))
        q, n, p = d['q'], d['n'], list(d['p'])
        pt = tuple(p)
        key = (q, n, pt)
        assert key in remmap, ('not in remaining list', key)
        assert key not in closed, ('duplicate profile', key)
        H = d['H']
        assert remmap[key]['H'] == H
        Hfull = h_farey.H_cell(q, n)[0]
        assert Hfull == H, ('H mismatch', key, H, Hfull)
        cells = tw.cells(q)
        assert d['cells'] == len(cells) == len(d['certs']), (key, d['cells'], len(cells))
        seen_cells = set()
        for rec in d['certs']:
            assert rec['q'] == q and rec['n'] == n and rec['p'] == p and rec['H'] == H
            lam = F(*rec['lam']); mu = F(*rec['mu_cell']); op = bool(rec['is_open'])
            ckey = (str(lam), str(mu), bool(op))
            assert ckey in set((str(a), str(b), bool(o)) for a, b, o in cells), ('bad cell', ckey)
            assert ckey not in seen_cells, ('duplicate cell', ckey)
            seen_cells.add(ckey)
            m = oi.build_orbit(p, q, lam=lam, mu=mu, cellfree=False)
            nm = oi.to_nonneg(m)
            lb = check_record(rec, nm)
            assert lb == F(*rec['lb']), ('stored lb mismatch', key, ckey, lb, rec['lb'])
            assert lb > H - 1, ('LB not > H-1', key, ckey, lb, H)
            if minlb is None or lb < minlb:
                minlb = lb; mininfo = (key, ckey)
            nrec += 1
        assert seen_cells == set((str(a), str(b), bool(o)) for a, b, o in cells)
        closed.add(key)
    assert len(closed) == 12
    remain = [r for r in rem if (r['q'], r['n'], tuple(r['p'])) not in closed]
    assert len(remain) == 54
    json.dump(remain, open(os.path.join(HERE, 'remaining_after_m2coord.json'), 'w'))
    print('profiles closed=12 cell records=%d minLB=%s (%.6f) at %s' % (
        nrec, minlb, float(minlb), mininfo))
    print('remaining after m2 coordinator package=%d (SHA %s)' % (
        len(remain), sha(os.path.join(HERE, 'remaining_after_m2coord.json'))))
    print('M2 ORBIT-INDZ FAREY CERTIFICATES EXACT VERIFICATION PASSED elapsed=%.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
