#!/usr/bin/env python3
"""Independent verifier for q=9 p_q=1 exact sweep certificates at a layer Delta.

Usage: python3 verify_q9_layer.py [Delta ...]   (default: 37 38)

Checks (exact integer arithmetic / exact CNF SAT only):
  A. Partition/hit/call totals recomputed from scan_pq1_hits for Delta=31..max.
  B. Certificate records certs/cert_delta{D}_*.jsonl: complete, unique, match
     recomputed hits, statuses in {B,U,E,S}, zero SAT models, and B-statuses
     agree with recomputed exact arc-aware pair bound; totals match expected.
  C. Bound soundness: exhaustive kappa case analysis for 5<=m<=60; optimized
     vs slow reference bound; direct check on all actual q=9 p_q=1 semigroups
     m<=6.
  D. Independent SAT re-check: stratified sample of U calls re-solved with the
     unstrengthened exact encoding and a second solver (kissat404); all E calls
     re-confirmed pre-SAT empty; slackk accepted by actual semigroups.
  E. Carry-form CNF positive controls (205 actual semigroups, both encodings).
"""
import os, sys, glob, json, random, itertools
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sat_realise as sr
import sat_exist as se
import sat_slackk as sk
import scan_pq1_hits as sph
import pairbound as pb
import pysat.solvers as solvers

BASE_TOTALS = {
    31: (2853, 124, 1058),
    32: (3315, 204, 2460),
    33: (3824, 287, 4302),
    34: (4413, 740, 8972),
    35: (5062, 974, 14654),
    36: (5808, 1416, 25985),
}
EXPECTED_CERTS = {
    37: dict(partitions=6626, hits=3057, calls=44523, B=27872, U=16577, E=74, S=0),
    38: dict(partitions=7560, hits=4186, calls=75734, B=47295, U=28314, E=125, S=0),
    39: dict(partitions=8584, hits=5622, calls=118655, B=72450, U=45935, E=270, S=0),
    40: dict(partitions=9745, hits=9594, calls=189814, B=116086, U=73328, E=400, S=0),
}


def load_bounds(D):
    cache = {}
    path = f'bounds_cache_delta{D}.jsonl'
    for line in open(path):
        r = json.loads(line)
        cache[(tuple(r['n']), r['m'])] = r['bounds']
    return cache


def check_A(deltas):
    for D in range(31, max(deltas) + 1):
        cnt, hits = sph.partition_hits(9, D)
        if D in BASE_TOTALS:
            ep, eh, ec = BASE_TOTALS[D]
            assert cnt == ep and len(hits) == eh, (D, cnt, len(hits))
            assert sum(h['rho'][1] - h['rho'][0] + 1 for h in hits) == ec
        if D in EXPECTED_CERTS:
            e = EXPECTED_CERTS[D]
            assert cnt == e['partitions'] and len(hits) == e['hits'], (D, cnt, len(hits))
            assert sum(h['rho'][1] - h['rho'][0] + 1 for h in hits) == e['calls'], D
    print(f"PASS A: partition/hit/call totals for Delta=31..{max(deltas)}")


def check_layer(D):
    cnt, hits = sph.partition_hits(9, D)
    files = sorted(glob.glob(f'certs/cert_delta{D}_*.jsonl'))
    assert files, f'no cert files for Delta={D}'
    recs = {}
    for f in files:
        for line in open(f):
            if line.strip():
                r = json.loads(line)
                assert r['Delta'] == D, (f, r['Delta'])
                key = r['idx']
                assert key not in recs, ('duplicate idx', key)
                recs[key] = r
    assert len(recs) == len(hits), (len(recs), len(hits))
    assert set(recs) == set(range(len(hits)))
    cache = load_bounds(D)
    tot = Counter()
    tot_elapsed = 0.0
    for idx, h in enumerate(hits):
        r = recs[idx]
        assert r['m'] == h['m'] and r['n'] == h['n'] and r['alpha_q'] == h['alpha_q']
        assert r['rho_lo'] == h['rho'][0] and r['rho_hi'] == h['rho'][1]
        assert {int(k): v for k, v in r['lam'].items()} == h['lam']
        calls = h['rho'][1] - h['rho'][0] + 1
        assert r['calls'] == calls and len(r['status']) == calls
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        b = cache[(nvec, h['m'])]
        assert r['bound'] == b
        assert set(r['status']) <= {'B', 'U', 'E', 'S'}
        assert r['empty'] == r['status'].count('E')
        assert r['sat'] == r['status'].count('S')
        assert r['sat'] == 0 and not r['witnesses']
        for i, rho in enumerate(range(h['rho'][0], h['rho'][1] + 1)):
            st = r['status'][i]
            if b[rho] < h['alpha_q']:
                assert st == 'B', (idx, rho, b[rho], h['alpha_q'], st)
            else:
                assert st in ('U', 'E'), (idx, rho, st)
        tot.update(r['status'])
        tot_elapsed += r['elapsed_seconds']
    e = EXPECTED_CERTS.get(D, {})
    if 'B' in e:
        assert tot['B'] == e['B'] and tot['U'] == e['U'] and tot['E'] == e['E'] and tot['S'] == e['S'], (D, tot)
    else:
        assert tot['S'] == 0, (D, tot)
    print(f"PASS B: Delta={D} certs complete: {len(recs)} records, "
          f"{sum(r['calls'] for r in recs.values())} calls, "
          f"B={tot['B']} U={tot['U']} E={tot['E']} S={tot['S']}, "
          f"sum_elapsed={tot_elapsed:.1f}s")
    return hits, recs, cache


def check_C():
    bad = 0
    for m in range(5, 61):
        for rho in range(0, m - 1):
            rstar, eps = sr.rho_params(m, rho)
            for r in range(1, m):
                for s in range(r, m):
                    t = (r + s) % m
                    if t == 0:
                        continue
                    kap = sr.kappa(r, s, eps)
                    inHr = r > rstar
                    inHs = s > rstar
                    if not inHr and not inHs:
                        my = 0 if r + s <= rstar else 1
                    elif inHr != inHs:
                        my = 0
                    else:
                        my = 0 if r + s >= 2 * m - rho else -1
                    if kap != my:
                        bad += 1
    assert bad == 0
    print("PASS C1: kappa case analysis exact for 5<=m<=60 (all rho,r,s,t!=0)")
    rng = random.Random(12345)
    seen = set()
    groups = []
    cnt, hits = sph.partition_hits(9, 37)
    for h in hits:
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        key = (nvec, h['m'])
        if key not in seen:
            seen.add(key)
            groups.append((key, n))
    for (nvec, m), n in rng.sample(groups, 60):
        a = pb.compute_bounds(n, m, capped=True)
        b = pb.compute_bounds_ref(n, m, capped=True)
        c = pb.compute_bounds(n, m, capped=False)
        assert a == b, (nvec, m)
        assert all(x <= y for x, y in zip(a, c)), (nvec, m)
    print("PASS C2: optimized bound == slow reference on 60 random groups; v2<=v1")
    checked = pq1 = 0
    for m in (4, 5, 6):
        for rho in range(0, m - 1):
            rstar, eps = sr.rho_params(m, rho)
            doms = []
            for r in range(1, m):
                vals = list(range(1 + eps[r], 10))
                if r == rstar:
                    vals = [9]
                doms.append(vals)
            lev = [0] * m

            def rec(r):
                nonlocal checked, pq1
                if r == m:
                    for i in range(1, m):
                        for j in range(i, m):
                            t = (i + j) % m
                            if t == 0:
                                continue
                            if lev[t] > lev[i] + lev[j] + sr.kappa(i, j, eps):
                                return
                    checked += 1
                    prim = Counter()
                    for t in range(1, m):
                        dec = any(lev[t] == lev[i] + lev[j] + sr.kappa(i, j, eps)
                                  for i in range(1, m) for j in range(i, m)
                                  if (i + j) % m == t)
                        if not dec:
                            prim[lev[t]] += 1
                    if prim.get(9, 0) == 1:
                        pq1 += 1
                        lm = Counter(lev[1:])
                        aq = lm[9] - 1
                        lam = {9 - lv: mu for lv, mu in lm.items() if lv < 9}
                        n = pb.level_counts(lam, aq)
                        b = pb.compute_bounds(n, m, capped=True)
                        assert b[rho] >= aq, ('bound violation', m, rho, lev[1:])
                    return
                for v in doms[r - 1]:
                    lev[r] = v
                    ok = True
                    for i in range(1, r + 1):
                        for j in range(i, r + 1):
                            t = (i + j) % m
                            if t == 0 or t > r:
                                continue
                            if lev[t] > lev[i] + lev[j] + sr.kappa(i, j, eps):
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        rec(r + 1)

            rec(1)
    print(f"PASS C3: bound holds on all {checked} actual q=9 Kunz vectors m<=6 "
          f"({pq1} p_q=1 cases)")


def check_D(D, hits, recs, cache):
    ecount = 0
    for idx, h in enumerate(hits):
        r = recs[idx]
        m, n = h['m'], h['n']
        lm = Counter({9 - d: mult for d, mult in h['lam'].items()})
        lm[9] += m - 1 - h['h']
        for i, rho in enumerate(range(h['rho'][0], h['rho'][1] + 1)):
            if r['status'][i] == 'E':
                b = se.build_cnf_exist(m, 9, rho, lm, n, pq=1)
                assert b is None, ('E but build not None', idx, rho)
                ecount += 1
    print(f"PASS D1: all {ecount} E (pre-SAT empty) calls re-confirmed empty")
    rng = random.Random(999 + D)
    strata = {}
    for idx, h in enumerate(hits):
        r = recs[idx]
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        b = cache[(nvec, h['m'])]
        for i, rho in enumerate(range(h['rho'][0], h['rho'][1] + 1)):
            if r['status'][i] == 'U':
                sl = min(b[rho] - h['alpha_q'], 6)
                strata.setdefault(sl, []).append((idx, rho))
    sample = []
    for sl in sorted(strata):
        lst = strata[sl]
        sample += rng.sample(lst, min(8, len(lst)))
    for idx, rho in sample:
        h = hits[idx]
        m, n = h['m'], h['n']
        lm = Counter({9 - d: mult for d, mult in h['lam'].items()})
        lm[9] += m - 1 - h['h']
        built = se.build_cnf_exist(m, 9, rho, lm, n, pq=1)
        assert built is not None
        with solvers.Solver(name='kissat404', bootstrap_with=built[0].clauses) as s:
            assert not s.solve(), ('independent SAT model!', idx, rho)
        nvec = tuple(pb.level_counts(h['lam'], h['alpha_q'])[u] for u in range(1, 10))
        sl = cache[(nvec, h['m'])][rho] - h['alpha_q']
        b2 = sk.build_cnf_slackk(m, 9, rho, lm, n, pq=1, slack=sl)
        assert b2 is not None
        with solvers.Solver(name='cadical195', bootstrap_with=b2[0].clauses) as s:
            assert not s.solve(), ('slackk SAT model', idx, rho)
    print(f"PASS D2: {len(sample)} stratified U calls re-solved UNSAT with "
          f"unstrengthened exact encoding + kissat404 and slackk + cadical195")


def check_D3():
    tested = 0
    for m in (4, 5, 6):
        for rho in range(0, m - 1):
            rstar, eps = sr.rho_params(m, rho)
            doms = []
            for r in range(1, m):
                vals = list(range(1 + eps[r], 10))
                if r == rstar:
                    vals = [9]
                doms.append(vals)
            for vals in itertools.product(*doms):
                lev = [0] + list(vals)
                ok = True
                for i in range(1, m):
                    for j in range(i, m):
                        t = (i + j) % m
                        if t == 0:
                            continue
                        if lev[t] > lev[i] + lev[j] + sr.kappa(i, j, eps):
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                chk = sr.check_semigroup(m, 9, rho, lev)
                prim = chk['prim_by_level']
                if prim.get(9, 0) != 1:
                    continue
                lm = Counter(lev[1:])
                aq = lm[9] - 1
                lam = {9 - lv: mu for lv, mu in lm.items() if lv < 9}
                n = 1 + sum(v for j, v in prim.items() if j < 9)
                nn = pb.level_counts(lam, aq)
                b = pb.compute_bounds(nn, m, capped=True)
                sl = b[rho] - aq
                assert sl >= 0, ('negative slack on actual semigroup', m, rho, lev)
                built = sk.build_cnf_slackk(m, 9, rho, lm, n, pq=1, slack=sl)
                assert built is not None
                with solvers.Solver(name='cadical195', bootstrap_with=built[0].clauses) as s:
                    assert s.solve(), ('slackk rejects actual semigroup', m, rho, lev)
                tested += 1
                if tested >= 80:
                    break
            if tested >= 80:
                break
        if tested >= 80:
            break
    print(f"PASS D3: slackk encoding accepts {tested} actual q=9 p_q=1 semigroup assignments")


def check_E():
    cnt = 0
    for m in range(3, 6):
        for vals in itertools.product(range(1, 5), repeat=m - 1):
            k = [0] + list(vals)
            ok = True
            for i in range(1, m):
                for j in range(1, m):
                    t = (i + j) % m
                    if t == 0:
                        continue
                    delta = 1 if i + j >= m else 0
                    if k[t] > k[i] + k[j] + delta:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            ws = [i + m * k[i] for i in range(m)]
            c = max(ws) - m + 1
            q = (c + m - 1) // m
            rho = q * m - c
            if q < 2:
                continue
            rstar, eps = sr.rho_params(m, rho)
            lev = [0] + [k[i] + eps[i] for i in range(1, m)]
            if lev[rstar] != q or max(lev) != q:
                continue
            chk = sr.check_semigroup(m, q, rho, lev)
            prim = chk['prim_by_level']
            lm = Counter(lev[1:])
            n = 1 + sum(v for j, v in prim.items() if j < q)
            pq = prim.get(q, 0)
            b1 = sr.build_cnf(m, q, rho, lm, prim, enforce_prim=True)
            assert b1 is not None
            sat1, _ = sr.solve_cnf(b1[0])
            assert sat1
            b2 = se.build_cnf_exist(m, q, rho, lm, n, pq=pq, enforce_prim=True)
            assert b2 is not None
            sat2, model2 = sr.solve_cnf(b2[0])
            assert sat2
            lev2 = sr.decode(model2, b2[1], b2[2], m)
            chk2 = sr.check_semigroup(m, q, rho, lev2)
            assert Counter(lev2[r] for r in range(1, m)) == lm
            p2 = chk2['prim_by_level']
            assert p2.get(q, 0) == pq
            assert 1 + sum(v for j, v in p2.items() if j < q) == n
            cnt += 1
    assert cnt == 205, cnt
    print("PASS E: 205 actual-semigroup controls recovered by both encodings")


def main():
    deltas = [int(x) for x in sys.argv[1:]] or [37, 38]
    check_A(deltas)
    for D in deltas:
        hits, recs, cache = check_layer(D)
        check_D(D, hits, recs, cache)
    check_C()
    check_D3()
    check_E()
    print(f"ALL VERIFIER CHECKS PASSED FOR DELTA={deltas}")


if __name__ == '__main__':
    main()
