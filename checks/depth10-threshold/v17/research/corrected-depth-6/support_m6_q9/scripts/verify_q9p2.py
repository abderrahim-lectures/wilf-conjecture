#!/usr/bin/env python3
"""Exact verifier for the all-m theorem:

  Every support-{1,2} numerical semigroup S of depth q=9, n=|P cap L|=3,
  profile (1,2,0,0,0,0,0,0) satisfies W_0(S) >= -1, with equality attained
  at S = <19,45,46> U [166,inf).

Proof assembly (all certificate arithmetic exact int/Fraction):
  (1) finite exhaustive enumeration m<=182 (accepted log, SHA pinned):
      prof2 count=120292030, min_W0=-1;
  (2) exact cell-free type-window LP dual: C=W_0-rho >= -63 for all alpha
      (dual re-checked exactly here);
  (3) exact CAD on 0<=alpha<=1/3 (profile 2):
        global min C = -24            (fresh exact run, SHA pinned;
                                       cross-checked with accepted m8 log)
        c(0) = 3                      (fresh exact c0 certificate, SHA pinned)
        c(t) = -24 for 0<t<=22/183    (accepted exact m5 query cert, SHA
                                       pinned; corroboration only)
  (4) exact discrete exclusion: for m>=183 and 1<=rho<=22, no integer
      (m,u,v) lies in the relatively open CAD stratum of any of the 276
      strata with C+rho<=-2; each of the 1752 (stratum,rho) pairs carries
      four exact rational LP dual certificates bounding the integer
      coordinates (u,v) or (2u-m,2v-m), and every integer candidate
      (270 pairs in total) is refuted exactly by the strict stratum
      inequalities.
  Then for m>=183:
    rho=0: C>=3; 1<=rho<=22: C+rho>=-1; 23<=rho<=m/3: C>=-24 ->
    C+rho>=-1; rho>m/3 (=> rho>=62): C>=-63 -> C+rho>=-1.
"""
import os, sys, json, re, hashlib, ast
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import q9p2_model as M
from typewindow import model
from witness_eval import eval_semigroup_gens

KNOWN_SHA = {
    'scripts/cad_support_exact.py':
        '4e5b7f3542dcd8b931c4ea724c6807b711e0e9c7fb0c47e531896d53b7fec10c',
    'certs/lp_q9_certs.json':
        'd87e7b2ab12e7bca61c5b8ea76c9b2bdb47ee763669733f97b1a9ae4c75c0eb8',
    'logs/finite_q9_n3_M182.log':
        '6ee2e2d3a403cc291c4d4f8bcc4f838b1ceec2913c78b4c4b63faa776434c51d',
    'work/bad_q9_p2_smallrho.jsonl':
        'c9a0b4446a5475fee42477d664e7107346cc439576948f73c600972468da6650',
    'work/exact_q9_p2_smallt.json':
        'd62bd212c6701e43a996ea354c8f4612ebde84d558b90ee64f83eb16f37846bd',
    'logs/cad_q9_p2_global.out':
        'd6384bd03dd208e229556e7dc71c30f42e8a8e45f29191aeec539cf4cf2644e0',
    'work/c0_cert.json':
        '4bca779ea9b7941c2792bb6c1653d644c9175cacb75333994d8391951e50ce8b',
    'certs/dual_bounds_q9p2.json':
        '8d6272e22a47c2f67cb24fe417fc73f0f862aae06a9fa0ecacbae2c51b14107c',
    'scripts/cad_support_global.py':
        '0968c9fc812158dd9a1dd33da20fa41b02037ca5abff0e0c7ff03fc55e7e6e73',
    'work/cad_global_p2.json':
        '73c3c89c4bc577cd963cd44da12ac75fc3084434ac82541528023bf83d79669b',
}


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def check_hashes():
    for rel, h in KNOWN_SHA.items():
        got = sha(os.path.join(HERE, rel))
        assert got == h, ('sha mismatch', rel, got, h)
    print('SHA checks: %d/%d OK' % (len(KNOWN_SHA), len(KNOWN_SHA)))


def check_finite():
    path = os.path.join(HERE, 'logs', 'finite_q9_n3_M182.log')
    txt = open(path).read()
    assert 'q=9 n=3 exhaustive over all valid support-{1,2} semigroups with m <= 182' in txt
    line = ('prof2 count=120292030 min_W0=-1 m=19 rho=5 u=7 v=8 '
            'eta 0 0 0 0 0 3 0 4 0 5')
    assert line in txt, line
    assert 'global_min_W0=-9' in txt
    # from-definitions witness check
    m, q, rho, u, v = 19, 9, 5, 7, 8
    r = eval_semigroup_gens(m, q, rho, [2 * m + u, 2 * m + v])
    assert r is not None
    assert r['n'] == 3 and r['prof'][1:q] == [1, 2, 0, 0, 0, 0, 0, 0]
    assert r['W0'] == -1
    # eta and expansion identity via exact integer evaluator
    hyp, S = M.make_hyp()
    l1, l2 = S['l1'], S['l2']
    baseC = 42
    coef = {j: 3 * (q - j) - q for j in range(2, q + 1)}
    cands = [(c1, c2, c1 + c2, c1 * l1 + c2 * l2)
             for (c1, c2) in S['cand'] if c1 + c2 >= 1]
    Mden = m
    best = {0: (0, 0)}
    for (c1, c2, rr, lc) in cands:
        num = lc * Mden + c1 * u + c2 * v + rho
        lev = num // Mden
        if lev <= q:
            res = (c1 * u + c2 * v) % Mden
            cur = best.get(res)
            if cur is None or (lev, rr) < cur:
                best[res] = (lev, rr)
    eta = [0] * (q + 1)
    for res, (lev, sz) in best.items():
        if res != 0 and sz >= 2 and 2 <= lev <= q:
            eta[lev] += 1
    assert eta == [0, 0, 0, 0, 0, 3, 0, 4, 0, 5], eta
    C = baseC + sum(coef[j] * eta[j] for j in range(2, q + 1))
    assert C + rho == r['W0'] == -1
    print('Finite m<=182 log + witness S=<19,45,46>U[166,inf): '
          'prof=(1,2,0^6) W0=-1, expansion identity OK')


def check_lp():
    recs = json.load(open(os.path.join(HERE, 'certs', 'lp_q9_certs.json')))
    assert len(recs) == 3
    profs = {0: (3, 0, 0, 0, 0, 0, 0, 0), 1: (2, 1, 0, 0, 0, 0, 0, 0),
             2: (1, 2, 0, 0, 0, 0, 0, 0)}
    expect = {0: F(-45), 1: F(-55), 2: F(-63)}
    for rec in recs:
        q, n, pid, p = rec['q'], rec['n'], rec['pid'], tuple(rec['p'])
        assert (q, n, p) == (9, 3, profs[pid])
        mm = model(p, q, cellfree=True)
        assert mm['N'] == rec['N'] and len(mm['rows']) == rec['nrows']
        acc = [F(0)] * mm['N']
        dobj = F(0)
        seen = set()
        for ri, num, den in rec['y']:
            assert isinstance(ri, int) and 0 <= ri < len(mm['rows']) and ri not in seen
            seen.add(ri)
            yi = F(num, den)
            assert yi <= 0
            d, ub = mm['rows'][ri]
            dobj += yi * F(ub)
            for k, a in d.items():
                acc[k] += yi * F(a)
        for k in range(mm['N']):
            assert acc[k] <= mm['c'][k]
        lb = mm['const'] + dobj
        assert lb == F(*rec['lb']) and lb == expect[pid]
    print('Exact cell-free LP duals: C >= (-45,-55,-63) for profiles 0,1,2 OK')


def check_query():
    cert = json.load(open(os.path.join(HERE, 'work', 'exact_q9_p2_smallt.json')))
    assert cert['Q'] == 9 and cert['prof'] == 2 and cert['tmax'] == '1/3'
    assert cert['prune_above'] == '22/183'
    assert cert['cells'] == 33269 and cert['evalsamples'] == 91492
    assert cert['minC_over_pruned'] == -24
    qs = {F(t): v for t, v in cert['queries']}
    assert qs[F(0)] == 3
    for r in range(1, 23):
        assert qs[F(r, 183)] == -24, (r, qs.get(F(r, 183)))
    print('Exact CAD query cert (vertex-inf closure semantics): '
          'c(0)=3, c(r/183)=-24 for r=1..22 OK')


def check_c0():
    path = os.path.join(HERE, 'work', 'c0_cert.json')
    cert = json.load(open(path))
    assert cert['Q'] == 9 and cert['prof'] == 2
    assert cert['minC'] == 3, cert
    assert cert['cells_total'] == 33269
    assert cert['cells_checked'] > 0
    print('Exact alpha=0 evaluation certificate: c(0)=%d over %d cells OK'
          % (cert['minC'], cert['cells_checked']))


def check_global():
    # fresh exact global run (scripts/cad_global_p2.py, exact int/Fraction)
    cert = json.load(open(os.path.join(HERE, 'work', 'cad_global_p2.json')))
    assert cert['Q'] == 9 and cert['prof'] == 2 and cert['tmax'] == '1/3'
    assert cert['minC'] == -24, cert
    assert cert['cells'] == 33269 and cert['samples'] == 240403
    # cross-check against the accepted m8 exact log
    txt = open(os.path.join(HERE, 'logs', 'cad_q9_p2_global.out')).read()
    m = re.search(r'CADRES 9 3 2 (\d+) (\d+) (-?\d+) \[(.*?)\]', txt)
    assert m, 'CADRES line missing'
    assert (int(m.group(1)), int(m.group(2)), int(m.group(3))) == (33269, 240403, -24)
    assert 'global_minC=-24' in txt
    assert 'cells=33269 samples=240403' in txt
    print('Exact CAD global min over 0<=alpha<=1/3: min C = -24 '
          '(fresh run + accepted log: cells=33269, samples=240403) OK')


def eta_int(m, rho, u, v, cands, baseC, coef, q):
    Mden = m
    best = {0: (0, 0)}
    for (c1, c2, rr, lc) in cands:
        num = lc * Mden + c1 * u + c2 * v + rho
        lev = num // Mden
        if lev <= q:
            res = (c1 * u + c2 * v) % Mden
            cur = best.get(res)
            if cur is None or (lev, rr) < cur:
                best[res] = (lev, rr)
    eta = [0] * (q + 1)
    for res, (lev, sz) in best.items():
        if res != 0 and sz >= 2 and 2 <= lev <= q:
            eta[lev] += 1
    C = baseC + sum(coef[j] * eta[j] for j in range(2, q + 1))
    return C, eta


def check_bad_records(recs, hyp, S):
    q = 9
    l1, l2 = S['l1'], S['l2']
    baseC = 42
    coef = {j: 3 * (q - j) - q for j in range(2, q + 1)}
    cands = [(c1, c2, c1 + c2, c1 * l1 + c2 * l2)
             for (c1, c2) in S['cand'] if c1 + c2 >= 1]
    assert len(recs) == 276
    for i, rec in enumerate(recs):
        cons = M.sign_constraints(rec, hyp)
        mode = M.pinch_mode(rec, cons)
        assert mode in ('zero', 'half'), (i, mode)
        # sign-pattern sanity: number of zero vertical / alpha hyperplanes
        nz_v = sum(1 for (h, s) in cons if s == 0 and h[0] == 0)
        nz_a = sum(1 for (h, s) in cons if s == 0 and h[0] != 0)
        if rec['dim'] == 2:
            assert nz_v == 0 and nz_a == (1 if rec['is_point'] else 0), (i, nz_v, nz_a)
        elif rec['dim'] == 1:
            assert nz_v == 1 and (nz_a >= 1 if rec['is_point'] else nz_a == 0), (i, nz_v, nz_a)
        else:
            assert nz_v >= 2, (i, nz_v)
        # sample point reproduces recorded eta/C exactly
        al = F(*rec['alpha'])
        x = F(*rec['x'])
        y = F(*rec['y'])
        m = al.denominator
        for z in (x.denominator, y.denominator):
            m = m * z // gcd(m, z)
        rho = int(al * m)
        u = int(x * m)
        v = int(y * m)
        assert F(rho, m) == al and F(u, m) == x and F(v, m) == y
        C, eta = eta_int(m, rho, u, v, cands, baseC, coef, q)
        assert C == rec['C'] and eta == rec['eta'], (i, C, rec['C'], eta, rec['eta'])
        assert rec['mnv'] == [0, 1]
        exp_hits = list(range(1, -rec['C'] - 1))
        assert rec['hits'] == exp_hits, (i, rec['hits'], exp_hits)
    print('Bad strata file: 276 records, sample eta/C reproduced exactly, '
          'hits = 1..(-C-2) OK')


def check_dual_bounds(recs, hyp, S):
    cert = json.load(open(os.path.join(HERE, 'certs', 'dual_bounds_q9p2.json')))
    assert cert['Q'] == 9 and cert['prof'] == 2
    entries = cert['entries']
    assert cert['nentries'] == len(entries) == 1752, len(entries)
    assert cert['survivors'] == []
    # coverage: every (rec,rho in hits) exactly once
    expected = set()
    for i, rec in enumerate(recs):
        for rho in rec['hits']:
            expected.add((i, rho))
    got = set()
    cons_cache = {}
    for ent in entries:
        i, rho, mode = ent['i'], ent['rho'], ent['mode']
        assert (i, rho) not in got
        got.add((i, rho))
        if i not in cons_cache:
            cons = M.sign_constraints(recs[i], hyp)
            cons_cache[i] = (cons, M.pinch_mode(recs[i], cons))
        cons, true_mode = cons_cache[i]
        assert mode == true_mode
        rows, bs = M.dual_rows(cons, rho, mode)
        targets = {'min_p': (0, -1, 0), 'max_p': (0, 1, 0),
                   'min_q': (0, 0, -1), 'max_q': (0, 0, 1)}
        bounds = {}
        for name, target in targets.items():
            sol = ent[name]
            acc = [F(0), F(0), F(0)]
            val = F(0)
            for idx, num, den in sol:
                assert 0 <= idx < len(rows) and den > 0 and num >= 0
                lam = F(num, den)
                for c in range(3):
                    acc[c] += lam * rows[idx][c]
                val += lam * bs[idx]
            assert tuple(acc) == tuple(F(t) for t in target), (i, rho, name, acc, target)
            if name.startswith('min'):
                bounds[name] = -val
            else:
                bounds[name] = val
        LBp, UBp = bounds['min_p'], bounds['max_p']
        LBq, UBq = bounds['min_q'], bounds['max_q']
        assert LBp <= UBp and LBq <= UBq, (i, rho)
        lo_p = -((-LBp.numerator) // LBp.denominator)
        hi_p = UBp.numerator // UBp.denominator
        lo_q = -((-LBq.numerator) // LBq.denominator)
        hi_q = UBq.numerator // UBq.denominator
        for p in range(lo_p, hi_p + 1):
            for q in range(lo_q, hi_q + 1):
                assert not M.strict_m_feasible(cons, rho, mode, p, q), \
                    ('lattice point survives!', i, rho, mode, p, q)
    assert got == expected, (len(got), len(expected))
    print('Exact dual certificates: 1752 (stratum,rho) entries, all 4 duals '
          'verified exactly, no integer lattice point survives OK')


def main():
    args = sys.argv[1:]
    import subprocess
    if '--recollect' in args:
        print('--- re-running exact bad-strata collector ---')
        subprocess.check_call([sys.executable, os.path.join(HERE, 'scripts', 'recollect_bad.py'),
                               '--jobs', '4', '--out',
                               os.path.join(HERE, 'work', 'bad_recollected_check.jsonl')])
        got = sha(os.path.join(HERE, 'work', 'bad_recollected_check.jsonl'))
        assert got == KNOWN_SHA['work/bad_q9_p2_smallrho.jsonl'], ('recollect mismatch', got)
        print('recollected bad strata byte-identical OK')
    if '--c0' in args:
        print('--- re-running exact alpha=0 cell scan ---')
        subprocess.check_call([sys.executable, os.path.join(HERE, 'scripts', 'c0_check.py')])
        check_c0()
    if '--cadglobal' in args:
        print('--- re-running exact global CAD min ---')
        subprocess.check_call([sys.executable, os.path.join(HERE, 'scripts', 'cad_global_p2.py')])
        check_global()
    check_hashes()
    check_finite()
    check_lp()
    check_query()
    check_c0()
    check_global()
    recs = M.load_records(os.path.join(HERE, 'work', 'bad_q9_p2_smallrho.jsonl'))
    hyp, S = M.make_hyp()
    assert len(hyp) == 399
    check_bad_records(recs, hyp, S)
    check_dual_bounds(recs, hyp, S)
    print()
    print('THEOREM (q=9 profile (1,2,0^6)): every support-{1,2} numerical '
          'semigroup of depth 9, n=3,')
    print('profile (1,2,0,0,0,0,0,0) has W_0 >= -1; equality at '
          'S=<19,45,46> U [166,inf).')
    print('Q9 PROFILE 2 EXACT VERIFICATION PASSED')


if __name__ == '__main__':
    main()
