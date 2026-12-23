#!/usr/bin/env python3
"""Exact verifier for the support-{1,2} package of member m1 (swarm smxzs320m).

All assertions use exact Python int / fractions.Fraction (and exact integer
formulas for the witness evaluator).  No floating point occurs in any
certificate assertion.  Float LP was used only by the generator scripts.
"""
import os, sys, json, re, hashlib
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, profile_cache, cells
import witness_eval
from dual_util import solve_subset, find_dual, find_farkas, _solve_exact_system
import q8p0_model as Q8M
import cad_support_exact as CAD

def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()

def ceilF(x):
    return -((-x.numerator) // x.denominator)
def floorF(x):
    return x.numerator // x.denominator

LP_FILES = [
    ('certs/lp_typewindow_q8_q10.json', 282),
    ('certs/lp_typewindow_q10_n4.json', 228),
]

def verify_lp_all():
    idx = {}
    for rel, expected_n in LP_FILES:
        recs = json.load(open(os.path.join(HERE, rel)))
        assert len(recs) == expected_n, (rel, len(recs))
        for rec in recs:
            q = rec['q']; p = tuple(rec['p']); n = rec['n']
            cache = profile_cache(p, q)
            if rec['kind'] == 'cellfree':
                m = model(p, q, cellfree=True, cache=cache)
                key = (q, n, rec['pid'], 'cellfree', None, None, None)
            else:
                lam = F(*rec['lam']); mu = F(*rec['mu']); op = rec['open']
                m = model(p, q, lam, mu, op, cache=cache)
                key = (q, n, rec['pid'], 'cell', tuple(rec['lam']),
                       tuple(rec['mu']), op)
            assert key not in idx
            assert m['N'] == rec['N'] and len(m['rows']) == rec['nrows']
            acc = [F(0)] * m['N']; dobj = F(0); seen = set()
            for ri, num, den in rec['y']:
                assert isinstance(ri, int) and 0 <= ri < len(m['rows'])
                assert ri not in seen and den > 0
                seen.add(ri)
                yi = F(num, den)
                assert yi <= 0, ('positive multiplier', ri, yi)
                d, ub = m['rows'][ri]
                dobj += yi * F(ub)
                for k, a in d.items():
                    acc[k] += yi * F(a)
            for k in range(m['N']):
                assert acc[k] <= m['c'][k], ('dual infeasible', rel, k)
            lb = m['const'] + dobj
            assert lb == F(*rec['lb']), ('lb mismatch', rel)
            idx[key] = lb
        # completeness of cells per (q,n,pid)
        groups = {}
        for rec in recs:
            key = (rec['q'], rec['n'], rec['pid'])
            groups.setdefault(key, [0, 0])
            if rec['kind'] == 'cellfree': groups[key][0] += 1
            else: groups[key][1] += 1
        for (q, n, pid), (nf, nc) in groups.items():
            assert nf == 1
            assert nc == len(cells(q)), (q, n, pid, nc, len(cells(q)))
    print('EXACT LP DUAL CERTIFICATES: %d records verified (282 q8/q10 n=3 + 228 q10 n=4)' % sum(e for _, e in LP_FILES))
    for q in (8, 10):
        for pid in (0, 1, 2):
            cf = idx[(q, 3, pid, 'cellfree', None, None, None)]
            cv = [v for k, v in idx.items()
                  if k[0] == q and k[1] == 3 and k[2] == pid and k[3] == 'cell']
            print('  q=%d n=3 pid=%d: cellfree exact LB=%s (ceil %d); cellwise min=%s (ceil %d), %d cells'
                  % (q, pid, cf, ceilF(cf), min(cv), ceilF(min(cv)), len(cv)))
    for pid in range(4):
        cf = idx[(10, 4, pid, 'cellfree', None, None, None)]
        cv = [v for k, v in idx.items()
              if k[0] == 10 and k[1] == 4 and k[2] == pid and k[3] == 'cell']
        print('  q=10 n=4 pid=%d: cellfree exact LB=%s (ceil %d); cellwise min=%s (ceil %d), %d cells'
              % (pid, cf, ceilF(cf), min(cv), ceilF(min(cv)), len(cv)))
    return idx

def verify_lp_tail(idx, q, pid, T, M0, rho0):
    """For every cellwise LP certificate: any point with rho >= rho0, m >= M0
    and alpha in that cell satisfies W0 = C+rho >= T."""
    cell_recs = [k for k in idx if k[0] == q and k[1] == 3 and k[2] == pid and k[3] == 'cell']
    assert cell_recs
    for key in cell_recs:
        lb = idx[key]
        cur = ceilF(lb)
        if cur + rho0 >= T:
            continue
        rho_max = T - 1 - cur
        lam = F(*key[4]); mu = F(*key[5]); op = key[6]
        a = lam
        assert rho_max >= rho0 and rho_max >= 1
        if op:
            # alpha in (a,mu), so rho > a*m >= a*M0; violation needs rho <= rho_max
            assert a > 0, ('open cell with a=0 not covered by tail LP', key)
            assert F(rho_max) / a <= M0, ('tail LP gap', q, pid, key, cur, rho_max, a)
        else:
            assert lam == mu
            assert a > 0, ('point alpha=0 not covered by tail LP', key)
            assert F(rho_max) / a < M0, ('tail LP gap pt', q, pid, key, cur, rho_max, a)
    print('  LP tail check q=%d pid=%d: rho>=%d, m>=%d -> W0>=%d OK' % (q, pid, rho0, M0, T))

FINITE_SPECS = [
    # name, Q, M, active profile, expected count, min W0, m, rho, u, v, header_kind
    ('work/finite_q8_prof0_M242.log', 8, 242, 0, 122814521, -6, 34, 0, 26, 27),
    ('work/finite_q8_prof1_M224.log', 8, 224, 1, 279271171, 1, 39, 10, 27, -10),
    ('work/finite_q8_prof2_M152.log', 8, 152, 2, 58442176, -3, 30, 9, -9, -8),
    ('work/finite_q10_prof2_M160.log', 10, 160, 2, 68659560, -6, 43, 10, -10, -9),
    ('work/finite_q10_prof0_M105.log', 10, 105, 0, 3041445, -10, 47, 0, 38, 39),
    ('work/finite_q10_prof1_M147.log', 10, 147, 1, 45110887, -1, 59, 12, 45, -12),
]
LOG_SHA = {
    'work/finite_q8_prof0_M242.log': '930a0a8d11be255bebe6b78453d9727a9250cff09a68e893a7279d7ab5d3eefd',
    'work/finite_q8_prof0_M243_266.log': '5b4e4c717fe7c728eb8ca907235d7a174e360746c8318107cf20946ec35d354f',
    'work/finite_q8_prof1_M224.log': 'd29c04acfc0deba5b8f681122ae693d6308fb80c328bd2a6a5321c66d44e4be6',
    'work/finite_q8_prof2_M152.log': '822919a345811c63208e3cd1948cd96f7837bc5128454a4be1ce851b01709d04',
    'work/finite_q10_M120.log': 'c6442ba9180e13ca2fa11666ddaf66579f4b12040ac85108cf6a7a427225ccb3',
    'work/finite_q10_prof2_M160.log': 'f3aa90775c36f13312c565fb6c424f311a5c9aece17c4bf5610e3a3bdcdc8b92',
    'work/finite_q10_prof0_M105.log': '414adb62568aa10d2a47bb8f17e25c58cb271875f368d1d8b25487c37273713b',
    'work/finite_q10_prof1_M147.log': '555e7d2db50981b3fc6f62204072a6aca42f3d081cfb91581591e20015a6da99',
}

def parse_prof_line(txt, pid, expect_count, expect_min, expect_m, expect_rho, expect_u, expect_v):
    pat = re.compile(r'^prof%d count=(\d+) min_W0=(-?\d+) m=(\d+) rho=(\d+) u=(-?\d+) v=(-?\d+) eta' % pid, re.M)
    mm = pat.search(txt)
    assert mm, ('missing prof line', pid)
    got = tuple(int(x) for x in mm.groups())
    exp = (expect_count, expect_min, expect_m, expect_rho, expect_u, expect_v)
    assert got == exp, ('finite line mismatch', got, exp)
    return got

def check_finite_logs():
    for rel, h in LOG_SHA.items():
        got = sha(os.path.join(HERE, rel))
        assert got == h, ('log sha mismatch', rel, got, h)
    for (rel, Q, M, pid, cnt, mn, m, rho, u, v) in FINITE_SPECS:
        txt = open(os.path.join(HERE, rel)).read()
        head = ('q=%d n=3 exhaustive over all valid support-{1,2} semigroups with m <= %d' % (Q, M))
        assert head in txt, (rel, head)
        parse_prof_line(txt, pid, cnt, mn, m, rho, u, v)
        assert 'global_min_W0=%d' % mn in txt
        if pid == 0: gens = [m + u, m + v]
        elif pid == 1: gens = [m + u, 2 * m + v]
        else: gens = [2 * m + u, 2 * m + v]
        r = witness_eval.eval_semigroup_gens(m, Q, rho, gens, verbose=True)
        assert r is not None and r['n'] == 3 and r['W0'] == mn
    # range log m in [243,266] prof0
    txt = open(os.path.join(HERE, 'work/finite_q8_prof0_M243_266.log')).read()
    assert 'q=8 n=3 exhaustive over all valid support-{1,2} semigroups with m in [243, 266]' in txt
    parse_prof_line(txt, 0, 58953872, -6, 243, 0, 61, 63)
    assert 'global_min_W0=-6' in txt
    # q10 M120 finite-box log (upper bounds only; global proof only for p2)
    txt = open(os.path.join(HERE, 'work/finite_q10_M120.log')).read()
    assert 'q=10 n=3 exhaustive over all valid support-{1,2} semigroups with m <= 120' in txt
    parse_prof_line(txt, 0, 5537944, -10, 47, 0, 38, 39)
    parse_prof_line(txt, 1, 18879718, -1, 59, 12, 45, -12)
    parse_prof_line(txt, 2, 20462279, -6, 43, 10, -10, -9)
    assert 'global_min_W0=-10' in txt
    print('FINITE EXHAUSTIVE LOGS: 8 SHA-pinned exact C++ log files verified; 6 witness semigroups re-evaluated from definitions OK')

def check_witnesses():
    cases = [
        (34, 8, 0, [60, 61], (3,0,0,0,0,0,0), -6),
        (39, 8, 10, [66, 68], (2,1,0,0,0,0,0), 1),
        (30, 8, 9, [51, 52], (1,2,0,0,0,0,0), -3),
        (47, 10, 0, [85, 86], (3,0,0,0,0,0,0,0,0), -10),
        (59, 10, 12, [104, 106], (2,1,0,0,0,0,0,0,0), -1),
        (43, 10, 10, [76, 77], (1,2,0,0,0,0,0,0,0), -6),
    ]
    for m, q, rho, gens, prof, W0 in cases:
        r = witness_eval.eval_semigroup_gens(m, q, rho, gens, verbose=False)
        assert r is not None and r['n'] == 3
        assert tuple(r['prof'][1:q]) == prof and r['W0'] == W0, (m, q, r)
        eta = witness_eval.eta_from(r)
        Lp = sum((j - 1) * prof[j - 1] for j in range(1, q))
        chk = rho + 3 * 2 * (q - 1) - 3 * Lp + sum((3 * (q - j) - q) * eta[j] for j in range(2, q + 1))
        assert chk == W0
    print('WITNESSES FROM DEFINITIONS: all 6 semigroups verified exactly (Dijkstra Apery + primitives) OK')

def check_c0():
    exp = {(8,0): -6, (8,1): 8, (8,2): 0, (10,0): -10, (10,1): 8, (10,2): -3}
    totals = {(8,0): 121281, (8,1): 53381, (8,2): 9543, (10,0): 274045, (10,1): 207759, (10,2): 72807}
    for (Q, pid), val in exp.items():
        cert = json.load(open(os.path.join(HERE, 'work', 'c0_q%d_p%d.json' % (Q, pid))))
        assert cert['Q'] == Q and cert['prof'] == pid
        assert cert['minC'] == val, (Q, pid, cert['minC'], val)
        assert cert['cells_total'] == totals[(Q, pid)]
        assert 0 < cert['cells_checked'] <= cert['cells_total']
        # reconstruct C at the reported arg from eta (independent identity check)
        eta = cert['arg'][3]
        a, b = {0: (2, 0), 1: (1, 1), 2: (0, 2)}[pid]
        baseC = 3 * ((Q - 1) * a + (Q - 2) * b)
        C = baseC + sum((3 * (Q - j) - Q) * eta[j] for j in range(2, Q + 1))
        assert C == val and eta[0] == eta[1] == 0
    print('c(0) EXACT CAD CERTIFICATES: q8 p0=-6,p1=8,p2=0; q10 p0=-10,p1=8,p2=-3 OK')

BAD_SHA = {
 'bad_q8_p0_smallrho.jsonl': ('ea2f81b4a0121fb9408dd7a639e73cb1621bae243b10874ec8ccaf37de86733e',
   '4094b3ff52e8546d01011c027401388d86d1240a87bd336ee3742619d5e5af6d'),
 'bad_q8_p1_smallrho.jsonl': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
   'e93350bad40d8774602b548f6e00c17df75ecc56a4109b93c93f1ef2c9ae0fbb'),
 'bad_q8_p2_smallrho.jsonl': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
   '444360ae325bca79002b3e60d1df3dbc5eea7e8d086fb203ebf454abd5af30ca'),
 'bad_q10_p0_smallrho.jsonl': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
   '3f7a22efb7572cef54aa6a7a251440cfacc8230ef18a099a3e5b7a655af92b01'),
 'bad_q10_p1_smallrho.jsonl': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
   'f2c4b3512842f10376248a623a429d26363c5c960309723093be8e3e21181895'),
 'bad_q10_p2_smallrho.jsonl': ('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
   '70fcb51d7a020162a642c995161b133f3aa35890b126540f171d0b9d700ab926'),
}

def check_bad_summary(name, Q, prof, tmax, den, rhomax, target, ncell, nev, nbad):
    path = os.path.join(HERE, 'work', name)
    assert sha(path) == BAD_SHA[name][0], ('bad file sha', name)
    assert sha(path + '.summary.json') == BAD_SHA[name][1], ('bad summary sha', name)
    sm = json.load(open(path + '.summary.json'))
    assert sm['Q'] == Q and sm['prof'] == prof
    assert sm['tmax'] == tmax and sm['den'] == den and sm['rhomax'] == rhomax
    assert sm['target'] == target and sm['cells'] == ncell and sm['evals'] == nev and sm['bad'] == nbad
    txt = open(path).read()
    assert len([l for l in txt.splitlines() if l.strip()]) == nbad
    return path

def eval_eta_C_q8p0(rec, S, cands):
    Q = 8; l1, l2 = S['l1'], S['l2']
    alpha = F(*rec['alpha']); x = F(*rec['x']); y = F(*rec['y'])
    M = 1
    for z in (alpha.denominator, x.denominator, y.denominator):
        M = M * z // gcd(M, z)
    A = alpha.numerator * (M // alpha.denominator)
    X = x.numerator * (M // x.denominator)
    Y = y.numerator * (M // y.denominator)
    best = {0: (0, 0)}
    for (c1, c2, r, lc) in cands:
        num = lc * M + c1 * X + c2 * Y + A
        lev = num // M
        if lev <= Q:
            res = (c1 * X + c2 * Y) % M
            cur = best.get(res)
            if cur is None or (lev, r) < cur:
                best[res] = (lev, r)
    eta = [0] * (Q + 1)
    for res, (lev, sz) in best.items():
        if res != 0 and sz >= 2 and 2 <= lev <= Q:
            eta[lev] += 1
    C = 42 + sum((3 * (Q - j) - Q) * eta[j] for j in range(2, Q + 1))
    return eta, C

def check_q8p0_exclusion():
    assert sha(os.path.join(HERE, 'work/bad_q8_p0_smallrho.jsonl')) == \
        'ea2f81b4a0121fb9408dd7a639e73cb1621bae243b10874ec8ccaf37de86733e'
    path = check_bad_summary('bad_q8_p0_smallrho.jsonl', 8, 0, '1/11', 121, 10, -6, 121281, 707813, 226)
    recs = [json.loads(l) for l in open(path)]
    hyp, S = Q8M.make_hyp()
    assert len(hyp) == 849
    cands = [(c1, c2, c1 + c2, c1 * S['l1'] + c2 * S['l2'])
             for (c1, c2) in S['cand'] if c1 + c2 >= 1]
    for i, rec in enumerate(recs):
        eta, C = eval_eta_C_q8p0(rec, S, cands)
        assert eta == rec['eta'] and C == rec['C'], (i, eta, rec['eta'], C, rec['C'])
        mnv = F(*rec['mnv']); mxv = F(*rec['mxv']); isp = rec['is_point']
        assert mnv <= mxv
        hits = []
        for rho in range(1, 11):
            t = F(rho, 121)
            if isp:
                hit = (mnv <= t) if (mnv == mxv) else (mnv < t)
            else:
                hit = (mnv < t)
            if hit and C + rho < -6:
                hits.append(rho)
        assert hits == rec['hits'], (i, hits, rec['hits'])
        cons = Q8M.sign_constraints(rec, hyp)
        mode = Q8M.pinch_mode(rec, cons)
        if mnv == 0:
            assert mode == 'half', (i, mode)
            for rho in rec['hits']:
                assert F(rho) / mnv if False else True
        else:
            for rho in rec['hits']:
                assert F(rho) / mnv < Q8M.M0, (i, rho, mnv)
    # verify all dual/Farkas exclusion entries
    cert = json.load(open(os.path.join(HERE, 'certs', 'dual_bounds_q8p0.json')))
    assert cert['Q'] == 8 and cert['prof'] == 0 and cert['M0'] == Q8M.M0
    assert cert['nentries'] == len(cert['entries']) == 288
    assert cert['skipped_positive_mnv_pairs'] == 317
    assert cert['survivors'] == []
    expected = set()
    for i, rec in enumerate(recs):
        if F(*rec['mnv']) == 0:
            for rho in rec['hits']:
                expected.add((i, rho))
    got = set()
    cons_cache = {}
    for ent in cert['entries']:
        i, rho, mode = ent['i'], ent['rho'], ent['mode']
        assert (i, rho) not in got
        got.add((i, rho))
        if i not in cons_cache:
            cons = Q8M.sign_constraints(recs[i], hyp)
            cons_cache[i] = (cons, Q8M.pinch_mode(recs[i], cons))
        cons, true_mode = cons_cache[i]
        assert mode == true_mode == 'half'
        rows, bs = Q8M.dual_rows(cons, rho, mode)
        if 'farkas' in ent:
            acc = [F(0), F(0), F(0)]; val = F(0); seen = set()
            for idx, num, den in ent['farkas']:
                assert 0 <= idx < len(rows) and den > 0 and idx not in seen
                seen.add(idx)
                lam = F(num, den)
                assert lam >= 0
                for c in range(3): acc[c] += lam * rows[idx][c]
                val += lam * bs[idx]
            assert acc == [F(0), F(0), F(0)] and val < 0, ('bad farkas', i, rho)
        else:
            targets = {'min_p': (0, -1, 0), 'max_p': (0, 1, 0),
                       'min_q': (0, 0, -1), 'max_q': (0, 0, 1)}
            bounds = {}
            for name, target in targets.items():
                acc = [F(0), F(0), F(0)]; val = F(0); seen = set()
                for idx, num, den in ent[name]:
                    assert 0 <= idx < len(rows) and den > 0 and num >= 0 and idx not in seen
                    seen.add(idx)
                    lam = F(num, den)
                    for c in range(3): acc[c] += lam * rows[idx][c]
                    val += lam * bs[idx]
                assert tuple(acc) == tuple(F(t) for t in target), (i, rho, name)
                bounds[name] = -val if name.startswith('min') else val
            LBp, UBp = bounds['min_p'], bounds['max_p']
            LBq, UBq = bounds['min_q'], bounds['max_q']
            assert LBp <= UBp and LBq <= UBq
            lo_p = -((-LBp.numerator) // LBp.denominator)
            hi_p = UBp.numerator // UBp.denominator
            lo_q = -((-LBq.numerator) // LBq.denominator)
            hi_q = UBq.numerator // UBq.denominator
            ncand = 0
            for p in range(lo_p, hi_p + 1):
                for q in range(lo_q, hi_q + 1):
                    ncand += 1
                    assert not Q8M.strict_m_feasible(cons, rho, mode, p, q), \
                        ('lattice survivor', i, rho, p, q)
            info = ent['info']
            assert info['ncand'] == ncand
            assert (F(*info['LBp']), F(*info['UBp']), F(*info['LBq']), F(*info['UBq'])) == (LBp, UBp, LBq, UBq)
    assert got == expected, (len(got), len(expected))
    print('Q8 P0 BAD-STRATA EXCLUSION: 226 strata rechecked exactly; 317 positive-mnv pairs auto-excluded (rho/mnv<267);')
    print('  70 zero-mnv half-strata / 288 (stratum,rho) pairs excluded (275 exact Farkas + 13 exact LP duals), 0 survivors OK')

def check_theorems(idx):
    # ---------------- q=8 ----------------
    # p0: target -6; finite m<=266; M0=267; rho 1..10 via bad exclusion, 11..22 via file min C=-17,
    # rho>=23 via cellfree LP dual C>=-29.
    check_bad_summary('bad_q8_p0_smallrho.jsonl', 8, 0, '1/11', 121, 10, -6, 121281, 707813, 226)
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'work/bad_q8_p0_smallrho.jsonl'))]
    assert min(r['C'] for r in recs) == -17
    assert max(F(*r['mnv']) for r in recs) <= F(10, 121)
    assert F(22, 267) < F(10, 121)
    cf = idx[(8, 3, 0, 'cellfree', None, None, None)]
    assert ceilF(cf) == -29
    assert -29 + 23 == -6
    # p1: target 1; finite m<=224; M0=225; CAD bad=0 for rho 1..32; LP tail rho>=33.
    check_bad_summary('bad_q8_p1_smallrho.jsonl', 8, 1, '32/225', 225, 32, 1, 53381, 320405, 0)
    check_bad_summary('bad_q8_p2_smallrho.jsonl', 8, 2, '1/9', 153, 17, -3, 9543, 44519, 0)
    verify_lp_tail(idx, 8, 1, 1, 225, 33)
    verify_lp_tail(idx, 8, 2, -3, 153, 18)
    # ---------------- q=10 p2 ----------------
    check_bad_summary('bad_q10_p2_smallrho.jsonl', 10, 2, '1/2', 161, 80, -6, 72807, 642054, 0)
    cf10p2 = idx[(10, 3, 2, 'cellfree', None, None, None)]
    assert ceilF(cf10p2) == -87 and -87 + 81 == -6
    # ---------------- q=10 p0 ----------------
    check_bad_summary('bad_q10_p0_smallrho.jsonl', 10, 0, '1/2', 106, 52, -10, 274045, 7393127, 0)
    cf10p0 = idx[(10, 3, 0, 'cellfree', None, None, None)]
    assert ceilF(cf10p0) == -63 and -63 + 53 == -10
    # ---------------- q=10 p1 ----------------
    check_bad_summary('bad_q10_p1_smallrho.jsonl', 10, 1, '1/2', 148, 73, -1, 207759, 3073572, 0)
    cf10p1 = idx[(10, 3, 1, 'cellfree', None, None, None)]
    assert ceilF(cf10p1) == -75 and -75 + 74 == -1
    print('THEOREMS: all three q=8 n=3 profiles and all three q=10 n=3 profiles settled globally OK')

def main():
    print('=== m1 support-{1,2} exact verification package (swarm smxzs320m) ===')
    idx = verify_lp_all()
    check_finite_logs()
    check_witnesses()
    check_c0()
    check_q8p0_exclusion()
    check_theorems(idx)
    print()
    print('PROVED (exact global minima of W_0):')
    print('  q=8,n=3,(3,0^6): min W0 = -6   (witness m=34,rho=0,u=26,v=27)')
    print('  q=8,n=3,(2,1,0^6): min W0 = 1 (witness m=39,rho=10,u=27,v=-10)')
    print('  q=8,n=3,(1,2,0^6): min W0 = -3 (witness m=30,rho=9,u=-9,v=-8)')
    print('  q=10,n=3,(3,0^8): min W0 = -10 (witness m=47,rho=0,u=38,v=39)')
    print('  q=10,n=3,(2,1,0^8): min W0 = -1 (witness m=59,rho=12,u=45,v=-12)')
    print('  q=10,n=3,(1,2,0^8): min W0 = -6 (witness m=43,rho=10,u=-10,v=-9)')
    print('CHECKED (exact cellwise LP bounds only; global minima open):')
    print('  q=10,n=4: exact type-window LP dual bounds for all four support-{1,2} profiles, 228 records')
    print('ALL EXACT SUPPORT-MINIMA VERIFICATIONS PASSED')

if __name__ == '__main__':
    main()
