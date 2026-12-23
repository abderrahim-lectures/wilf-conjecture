#!/usr/bin/env python3
"""Exact verifier for Delta=43 or Delta=44 full closure (CC7).
Usage: python3 verify_delta.py 43|44
Checks census, filter/survivor partition (including independent C++ rebuild),
complete per-call statuses, canonical full certificate, summary totals,
zero SAT, stratified plain-CNF re-solve sample, and SHA-256 inventory.
All arithmetic exact integers; no floating point in assertions.
"""
import os, sys, json, glob, time, random, subprocess, hashlib
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE))
CC6 = os.path.join(ROOT, 'research', 'counterexample-construction-6')
sys.path.insert(0, os.path.join(BASE, 'lib'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath', 'smxym6ggh', 'm2'))
import scan_pq1_hits as sph, pairbound as pb, kdc
sys.path.insert(0, os.path.join(BASE, 'scripts'))
from sweep_correct import reflection_affected, add_reflection_correct
import sat_realise as sr, sat_exist as se
import engine as eng_pt_build
from pysat.solvers import Solver

NCHECK = [0]
def check(cond, msg):
    NCHECK[0] += 1
    if not cond:
        raise AssertionError('CHECK FAILED: %s' % (msg,))

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def load_jsonl(p):
    out = []
    for line in open(p):
        if line.strip():
            out.append(json.loads(line))
    return out

def globp(base, pat):
    return sorted(glob.glob(os.path.join(base, pat)))

def main():
    delta = int(sys.argv[1])
    assert delta in (43, 44)
    t0 = time.time()
    if delta == 43:
        Ddir = os.path.join(CC6, 'certs')
        surv_file = os.path.join(CC6, 'certs', 'arith_surv_delta43.jsonl')
        kill_file = os.path.join(CC6, 'certs', 'arith_kill_delta43.jsonl')
        alive_file = os.path.join(CC6, 'certs', 'alive_input.tsv')
        alloc_file = os.path.join(CC6, 'certs', 'surv_allocs.jsonl')
        bounds_file = os.path.join(CC6, 'certs', 'bounds_cache_delta43.jsonl')
        expected_part, expected_hits, expected_calls = 14008, 26460, 625495
        expect = dict(B=368680, K=96519, A=8016, C=104927, R=455)
        dont_kill_allocs = None
        old_paths = (globp(os.path.join(CC6, 'work'), 'cert43_s[0-9].jsonl')
                     + globp(os.path.join(CC6, 'work'), 'cert43_sr[0-9].jsonl')
                     + globp(os.path.join(BASE, 'certs'), 'cert43_s[0-9].jsonl')
                     + globp(os.path.join(BASE, 'certs'), 'cert43_sub[0-9]*.jsonl'))
        new_paths = globp(os.path.join(BASE, 'certs_correct'), 'cert43_c[0-9]*.jsonl')
        n_aff_expect, n_valid_old_expect = 32400, 13058
    else:
        Ddir = os.path.join(CC6, 'delta44')
        surv_file = os.path.join(Ddir, 'arith_surv_delta44.jsonl')
        kill_file = os.path.join(Ddir, 'arith_kill_delta44.jsonl')
        alive_file = os.path.join(Ddir, 'alive_input.tsv')
        alloc_file = os.path.join(Ddir, 'surv_allocs_delta44.jsonl')
        bounds_file = os.path.join(Ddir, 'bounds_cache_delta44.jsonl')
        expected_part, expected_hits, expected_calls = 15761, 33947, 901722
        expect = dict(B=526835, K=139644, A=11713, C=148792, R=711)
        old_paths = (globp(os.path.join(CC6, 'work'), 'cert44_sr[0-9].jsonl')
                     + globp(os.path.join(BASE, 'certs'), 'cert44_s[0-9].jsonl')
                     + globp(os.path.join(BASE, 'certs'), 'cert44_sub[0-9]*.jsonl'))
        new_paths = globp(os.path.join(BASE, 'certs_correct'), 'cert44_c[0-9]*.jsonl')
        n_aff_expect, n_valid_old_expect = 51147, 6807

    # 1. census totals
    cnt, hits = sph.partition_hits(9, delta)
    check(cnt == expected_part and len(hits) == expected_hits, (cnt, len(hits)))
    check(sum(h['rho'][1] - h['rho'][0] + 1 for h in hits) == expected_calls,
          'call total')
    print(f'PASS A: Delta={delta} census {cnt} partitions / {len(hits)} hits / {expected_calls} calls')

    # 2. arith kill/survivor partition and bounds cache
    kill = {}
    for r in load_jsonl(kill_file):
        k = (int(r['idx']), int(r['rho']))
        check(k not in kill, ('dup kill', k))
        check(r['status'] in ('P', 'PR'), ('kill status', r))
        kill[k] = r['status']
    surv = set()
    for r in load_jsonl(surv_file):
        k = (int(r['idx']), int(r['rho']))
        check(k not in surv, ('dup surv', k))
        check(r.get('status') == 'R', ('surv status', r.get('status')))
        surv.add(k)
    check(len(surv) == expect['C'] + expect['R'], ('surv count', len(surv)))
    check(sum(1 for v in kill.values() if v == 'P') == (104927 if delta == 43 else 148792), 'P count')
    check(sum(1 for v in kill.values() if v == 'PR') == (455 if delta == 43 else 711), 'PR count')
    check(len(kill) == (105382 if delta == 43 else 149503), 'kill count')
    check(set(kill).isdisjoint(surv), 'kill/surv disjoint')
    alive = set(kill) | surv
    check(len(alive) == (152280 if delta == 43 else 223530), 'alive count')
    print(f'PASS C0: filter partition {len(alive)} rows = {len(kill)} kills + {len(surv)} survivors')

    cache = {}
    for r in load_jsonl(bounds_file):
        cache[(tuple(r['n']), r['m'])] = r['bounds']
    items = sorted(cache.items()); step = max(1, len(items) // 50)
    for (nvec, m), bounds in items[::step]:
        nd = {u: nvec[u - 1] for u in range(1, 10)}
        check(pb.compute_bounds(nd, m, capped=True) == bounds, ('bounds cache', nvec, m))
    print(f'PASS A0: bounds cache sample recomputed exactly ({len(items[::step])} groups)')

    # 3. independent C++ filter_allocs rebuild
    src = os.path.join(BASE, 'scripts', 'filter_allocs.cpp')
    binp = os.path.join(BASE, 'work', 'filter_allocs')
    os.makedirs(os.path.join(BASE, 'work'), exist_ok=True)
    if (not os.path.exists(binp)) or os.path.getmtime(binp) < os.path.getmtime(src):
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', binp, src], check=True)
    tmp = os.path.join(BASE, 'work', f'filter_allocs_delta{delta}_check.jsonl')
    out = subprocess.run([binp, alive_file, tmp], capture_output=True, text=True, check=True).stdout.strip()
    exp_rows = 152280 if delta == 43 else 223530
    exp_surv = 46898 if delta == 43 else 74027
    exp_K = 105382 if delta == 43 else 149503
    exp_P = 104927 if delta == 43 else 148792
    exp_PR = 455 if delta == 43 else 711
    check(out == f'ALLOC_SCAN rows={exp_rows} surv={exp_surv} killP={exp_P} killR={exp_PR}', out)
    tmpmap = {}
    for r in load_jsonl(tmp):
        tmpmap[(int(r['idx']), int(r['rho']))] = r['allocs']
    alloc_map = {}
    for r in load_jsonl(alloc_file):
        alloc_map[(int(r['idx']), int(r['rho']))] = r['allocs']
    check(set(tmpmap) == surv and set(alloc_map) == surv, 'allocs survivor set')
    check(tmpmap == alloc_map, 'allocs match independent C++ rebuild')
    print('PASS C1: independent C++ filter_allocs rebuild matches kills and all allocations:', out)

    # 4. complete per-call sweep records and corrected-reflection provenance
    calls = {}
    merged = load_jsonl(os.path.join(BASE, 'certs', f'calls_delta{delta}.jsonl'))
    check(len(merged) == len(surv), (len(merged), len(surv)))
    for r in merged:
        k = (int(r['idx']), int(r['rho']))
        check(k not in calls, ('duplicate call', k))
        calls[k] = r
    check(set(calls) == surv, 'merged calls cover survivors')
    # re-derive affected flags and verify provenance of every record
    aff = {k: reflection_affected(hits[k[0]], k[1], 9) for k in surv}
    n_aff = sum(1 for v in aff.values() if v)
    check(n_aff == n_aff_expect, ('affected count', n_aff, n_aff_expect))
    new_keys = set()
    for p in new_paths:
        for r in load_jsonl(p):
            k = (int(r['idx']), int(r['rho']))
            check(k in surv, ('new key not survivor', k))
            check(r.get('reflection') == 'correct', ('new reflection tag', k))
            check(k not in new_keys, ('dup new key', k))
            new_keys.add(k)
            check(calls[k] == r, ('new record mismatch', k))
    valid_old_keys = set()
    for p in old_paths:
        for r in load_jsonl(p):
            k = (int(r['idx']), int(r['rho']))
            check(k in surv, ('old key not survivor', k))
            if r['status'] == 'E' or not aff[k]:
                valid_old_keys.add(k)
    for k, r in calls.items():
        check(r['status'] in ('U', 'S', 'E'), (k, r['status']))
        if 'nallocs' in r:
            check(r['nallocs'] == len(alloc_map[k]) and r['nallocs'] >= 1, (k, r.get('nallocs')))
        else:
            check(r['status'] == 'E', ('missing nallocs on non-E', k))
        check(r['m'] == hits[k[0]]['m'], ('call m', k))
        if r['status'] == 'U':
            check(r.get('nvars', 0) > 0 and r.get('nclauses', 0) > 0, ('call U dims', k))
            if aff[k]:
                check(k in new_keys, ('affected call not corrected!', k))
        if aff[k] and r['status'] == 'U':
            check(r.get('reflection') == 'correct', ('affected reflection tag', k))
    check(len(valid_old_keys) == n_valid_old_expect, ('valid old count', len(valid_old_keys)))
    check(new_keys.isdisjoint(valid_old_keys), 'new / valid old disjoint')
    check(new_keys | valid_old_keys == surv, 'new union valid old covers survivors')
    nE = sum(1 for r in calls.values() if r['status'] == 'E')
    nS = sum(1 for r in calls.values() if r['status'] == 'S')
    check(nS == 0, 'zero SAT records')
    print(f'PASS D0: {len(calls)} complete statuses (U={len(calls)-nE}, E={nE}, S=0); '
          f'affected={n_aff}, corrected_new={len(new_keys)}, valid_old={len(valid_old_keys)}')
    # E calls: plain exact encoder must be None
    for k, r in calls.items():
        if r['status'] == 'E':
            h = hits[k[0]]; m = h['m']
            lm = Counter({9 - dd: mult for dd, mult in h['lam'].items()})
            lm[9] += m - 1 - h['h']
            check(se.build_cnf_exist(m, 9, k[1], lm, h['n'], pq=1) is None, ('E builds', k))
    if nE:
        print(f'PASS D1: all {nE} pre-SAT-empty calls rebuild None by plain exact encoder')

    # 5. canonical full certificate
    pres = None
    if delta == 44:
        pres = {}
        for r in load_jsonl(os.path.join(CC6, 'delta44', 'presat.jsonl')):
            pres[int(r['idx'])] = r
        check(len(pres) == len(hits), 'presat len')
    full = load_jsonl(os.path.join(BASE, 'certs', f'full_delta{delta}.jsonl'))
    check(len(full) == len(hits), (len(full), len(hits)))
    tot = Counter(); sat_total = 0
    for idx, h in enumerate(hits):
        r = full[idx]
        check(r['Delta'] == delta and r['m'] == h['m'] and r['n'] == h['n']
              and r['alpha_q'] == h['alpha_q'], ('full header', idx))
        check(r['rho_lo'] == h['rho'][0] and r['rho_hi'] == h['rho'][1], ('full rho', idx))
        check({int(k): v for k, v in r['lam'].items()} == h['lam'], ('full lam', idx))
        lo, hi = h['rho']
        check(r['calls'] == hi - lo + 1 and len(r['status']) == hi - lo + 1, ('full len', idx))
        m = h['m']; aq = h['alpha_q']
        if delta == 43:
            nd = pb.level_counts(h['lam'], aq)
            nvec = tuple(nd[u] for u in range(1, 10))
            b = cache[(nvec, m)]
            S = kdc.level_sizes_from_lam(h['lam'], 9)
        else:
            p = pres[idx]
            check({int(k): v for k, v in p['lam'].items()} == h['lam'], ('presat lam', idx))
            check(p['bound'] == r['bound'], ('presat bound', idx))
            b = r['bound']
        check(set(r['status']) <= set('BKACRUES'), ('full chars', idx))
        check(r['sat'] == r['status'].count('S'), ('full sat', idx))
        by = Counter(r['status'])
        check(dict(sorted(by.items())) == r['by_status'], ('full by', idx))
        for j, rho in enumerate(range(lo, hi + 1)):
            st = r['status'][j]; key = (idx, rho)
            if delta == 43:
                if b[rho] < aq: exp = 'B'
                elif kdc.kdc_kill(S, 9, m, rho): exp = 'K'
                elif key not in alive: exp = 'A'
                elif key in kill: exp = 'C' if kill[key] == 'P' else 'R'
                else: exp = calls[key]['status']
            else:
                exp = None
            if exp is not None:
                check(st == exp, ('full status', idx, rho, st, exp))
            else:
                base = pres[idx]['status'][j]
                if base in 'BKA':
                    check(st == base, ('d44 base', idx, rho, st, base))
                elif key in kill:
                    check(st == ('C' if kill[key] == 'P' else 'R'), ('d44 CR', idx, rho, st))
                elif key in calls:
                    check(st == calls[key]['status'], ('d44 call status', idx, rho, st))
                else:
                    raise AssertionError(('d44 unclassified', idx, rho))
        tot.update(r['status'])
        sat_total += r['sat']
    check(sat_total == 0, 'full zero SAT')
    for ch, v in expect.items():
        check(tot[ch] == v, ('total', ch, tot[ch], v))
    check(tot['U'] + tot['E'] == len(surv), ('U+E=surv', tot['U'], tot['E'], len(surv)))
    check(sum(tot[c] for c in 'BKACRUES') == expected_calls, 'total calls')
    summary = json.load(open(os.path.join(BASE, 'certs', f'delta{delta}_summary.json')))
    for ch in 'BKACRUES':
        check(summary[ch] == tot[ch], ('summary', ch, summary[ch], tot[ch]))
    print(f'PASS B: full Delta={delta} certificate: {len(hits)} hits, {expected_calls} calls, totals '
          + ' '.join(f'{c}={tot[c]}' for c in 'BKACRUES') + '; SAT=0')

    # 5b. soundness control: all 9 actual Delta=41 semigroups satisfy the
    # corrected reflection clauses (and buggy clauses may reject them)
    ex = json.load(open(os.path.join(ROOT, '.ultramath', 'smxym6ggh', 'm5', 'certs', 'q9_delta41_examples.json')))
    check(len(ex) == 9, 'delta41 examples count')
    for e in ex:
        m = int(e['m']); rho = int(e['rho']); lv0 = e['lev']
        lv = {int(k): v for k, v in lv0.items()} if isinstance(lv0, dict) else {r: lv0[r] for r in range(m)}
        chk = sr.check_semigroup(m, 9, rho, lv)
        prim = chk['prim_by_level']
        lm = Counter(lv[r] for r in range(1, m))
        n_hit = 1 + sum(v for j, v in prim.items() if j < 9)
        built = eng_pt_build(m, 9, rho, lm, n_hit, pq=1)
        check(built is not None, 'delta41 base build')
        cnf, X, dom, rstar, eps = built
        clauses = []
        add_reflection_correct(clauses, X, dom, rstar, m, q=9)
        truevars = set(X[(r, lv[r])] for r in range(1, m))
        for cl in clauses:
            check(any((lit > 0 and lit in truevars) or (lit < 0 and -lit not in truevars) for lit in cl),
                  ('corrected reflection rejects actual semigroup', m, rho, cl))
    print('PASS D1b: all 9 actual Delta=41 semigroups satisfy corrected reflection clauses')

    # 6. stratified plain exact CNF re-solve sample (independent encoding + kissat404)
    ucalls = sorted(k for k in calls if calls[k]['status'] == 'U')
    aff_calls = [k for k in ucalls if reflection_affected(hits[k[0]], k[1], 9)]
    picks = []
    for i in range(4):
        picks.append(ucalls[(i * (len(ucalls) - 1)) // 3])
        picks.append(aff_calls[(i * (len(aff_calls) - 1)) // 3])
    rnd = random.Random(20261223 + delta)
    picks += rnd.sample(ucalls, min(4, len(ucalls)))
    picks = list(dict.fromkeys(picks))
    t1 = time.time()
    for idx, rho in picks:
        h = hits[idx]; m = h['m']
        lm = Counter({9 - dd: mult for dd, mult in h['lam'].items()})
        lm[9] += m - 1 - h['h']
        built = se.build_cnf_exist(m, 9, rho, lm, h['n'], pq=1)
        check(built is not None, ('sample rebuild empty', idx, rho))
        with Solver(name='kissat404', bootstrap_with=built[0].clauses) as s:
            check(not s.solve(), ('SAMPLE SAT!', idx, rho))
    print(f'PASS D2: {len(picks)} stratified calls re-solved UNSAT with plain exact CNF + kissat404 ({time.time()-t1:.1f}s)')

    # 7. SHA inventory
    files = ['scripts/verify_delta.py', 'scripts/build_full.py', 'scripts/filter_allocs.cpp',
             f'certs/calls_delta{delta}.jsonl', f'certs/full_delta{delta}.jsonl',
             f'certs/delta{delta}_summary.json'] + [os.path.relpath(p, BASE) for p in (old_paths + new_paths) if p.startswith(BASE)]
    inv = {f: sha256_file(os.path.join(BASE, f)) for f in files if os.path.exists(os.path.join(BASE, f))}
    json.dump(inv, open(os.path.join(BASE, 'certs', f'inventory_delta{delta}.json'), 'w'),
              indent=1, sort_keys=True)
    print(f'ALL DELTA={delta} VERIFIER CHECKS PASSED ({time.time()-t0:.1f}s, {NCHECK[0]} exact checks)')

if __name__ == '__main__':
    main()
