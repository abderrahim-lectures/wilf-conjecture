#!/usr/bin/env python3
"""Independent exact verifier for the completed Delta=41 sweep.

Checks:
  A. Formal scan totals recomputed from scan_pq1_hits (11014 partitions,
     13572 hits, 286875 (hit,rho) calls).
  B. Full canonical certificates certs/full_delta41.jsonl: complete, unique,
     every record matches its hit; every call status in {B,K,A,U}; zero SAT
     models and empty witnesses; exact totals
       B=172686, K=44810, A=3482, U=65897, S=0.
     Every B/K/A/U status is re-derived:
       B <=> N(rho) < alpha_q;
       K => KDC violation;  non-B non-K => KDC must pass;
       A => no H-level allocation passes (region_bound and Pcaps>=alpha);
       U => at least one allocation passes, and the B/K/A priorities fail.
  C. Exact filter validations (verify_filters.py): region-cap geometry,
     target-region classification, kappa case split, exhaustive actual m<=6
     semigroups (6938 level vectors / 2911 p_q=1), and 30 positive controls
     of the allocation-refined CNF.
  D. Independent UNSAT sample: deterministic stratified sample of U calls
     from both the full-CNF generations and the allocation-refined k3
     generation is re-solved with the *unstrengthened plain* exact CNF
     sat_exist and the independent solver kissat404; all must be UNSAT.
     For sampled k3 calls, verify all returned allocations satisfy sound
     allocation conditions.
  E. Provenance: source cert files listed in every record exist; prior
     package certificate copies are present and their SHA256SUMS matches.
All arithmetic is exact Python integer arithmetic; SAT via pysat/cadical195
and kissat404.  No floating point is used in any assertion.
"""
import os, sys, json, glob, itertools, hashlib, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import scan_pq1_hits as sph
import pairbound as pb
import kdc
import regionbound as rb
import sat_alloc as sa
import sat_exist as se
import sat_realise as sr
from pysat.solvers import Solver
import verify_filters

EXPECT = dict(partitions=11014, hits=13572, calls=286875,
              B=172686, K=44810, A=3482, U=65897, S=0)


def load_cache():
    cache = {}
    for line in open(os.path.join(HERE, 'bounds_cache_delta41.jsonl')):
        if line.strip():
            r = json.loads(line)
            cache[(tuple(r['n']), r['m'])] = r['bounds']
    return cache


def has_alloc(n, m, rho, aq, caps):
    """Exact existence of an admissible H-level allocation (same conditions
    as sat_alloc.get_allocations)."""
    n9 = n[9]
    rstar = m - 1 - rho
    A_lo, A_hi, B_lo, B_hi = pb.region_caps(rstar, rho)
    for hs in itertools.product(*[range(n[u] + 1) for u in range(2, 9)]):
        s = sum(hs); h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        hd = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
              6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        if not rb.allocation_ok(n, hd, caps, n9):
            continue
        l, LL8, LL9, LH9, HH9, HH10 = rb.raw_components(n, hd)
        P = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
             + min(HH9, B_hi) + min(HH10, B_lo))
        if P >= aq:
            return True
    return False


def check_structure():
    cnt, hits = sph.partition_hits(9, 41)
    assert cnt == EXPECT['partitions'] and len(hits) == EXPECT['hits']
    tot_calls = sum(h['rho'][1] - h['rho'][0] + 1 for h in hits)
    assert tot_calls == EXPECT['calls']
    full = {}
    for line in open(os.path.join(HERE, 'certs/full_delta41.jsonl')):
        if line.strip():
            r = json.loads(line)
            assert r['Delta'] == 41
            assert r['idx'] not in full
            full[r['idx']] = r
    assert len(full) == len(hits) and set(full) == set(range(len(hits)))
    cache = load_cache()
    tot = Counter()
    capcache = {}
    t0 = time.time()
    for idx, h in enumerate(hits):
        r = full[idx]
        assert r['m'] == h['m'] and r['n'] == h['n'] and r['alpha_q'] == h['alpha_q']
        assert r['rho_lo'] == h['rho'][0] and r['rho_hi'] == h['rho'][1]
        assert {int(k): v for k, v in r['lam'].items()} == h['lam']
        calls = h['rho'][1] - h['rho'][0] + 1
        assert r['calls'] == calls and len(r['status']) == calls
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        b = cache[(nvec, h['m'])]
        assert r['bound'] == b
        assert os.path.exists(os.path.join(HERE, r['source']))
        assert len(r['original_status']) == calls
        assert set(r['status']) <= {'B', 'K', 'A', 'U'}
        assert r['sat'] == 0 and r['witnesses'] == []
        assert r['sat'] == r['status'].count('S')
        S = kdc.level_sizes_from_lam(h['lam'], 9)
        m = h['m']; aq = h['alpha_q']
        for j, rho in enumerate(range(h['rho'][0], h['rho'][1] + 1)):
            st = r['status'][j]
            below = b[rho] < aq
            kval = False if below else kdc.kdc_kill(S, 9, m, rho)
            if st == 'B':
                assert below, ('B invalid', idx, rho)
            elif st == 'K':
                assert (not below) and kval, ('K invalid', idx, rho)
            else:
                assert (not below) and (not kval), ('priority B/K violated', idx, rho, st)
                key = (m, rho)
                caps = rb.region_caps_split(m, rho)
                al = has_alloc({u: n[u] for u in range(1, 10)}, m, rho, aq, caps)
                if st == 'A':
                    assert not al, ('A invalid', idx, rho)
                else:
                    assert st == 'U' and al, ('U priority allocation violated', idx, rho, st, al)
        tot.update(r['status'])
    assert tot['B'] == EXPECT['B'] and tot['K'] == EXPECT['K']
    assert tot['A'] == EXPECT['A'] and tot['U'] == EXPECT['U']
    assert tot['S'] == 0
    print(f"PASS B: full Delta=41 certificates complete: {len(full)} hits, "
          f"{sum(r['calls'] for r in full.values())} calls; B={tot['B']} "
          f"K={tot['K']} A={tot['A']} U={tot['U']} S={tot['S']} "
          f"({time.time()-t0:.1f}s)")
    return hits, full, cache


def check_provenance(full):
    # Verify copied prior cert hashes against its manifest
    manifest = os.path.join(HERE, 'prior_certs/SHA256SUMS')
    for line in open(manifest):
        if line.strip():
            h, name = line.split()
            data = open(os.path.join(HERE, 'prior_certs', name), 'rb').read()
            assert hashlib.sha256(data).hexdigest() == h
    kinds = Counter(r['source'].split('/')[0] for r in full.values())
    print(f"PASS E: provenance sources present {dict(kinds)}; prior cert SHA256SUMS pass")


def pick_u_sample(hits, full):
    bycat = {'full': [], 'k3': []}
    for idx, r in full.items():
        for j, ch in enumerate(r['status']):
            if ch == 'U':
                rho = r['rho_lo'] + j
                cat = 'k3' if 'k3_' in r['source'] else 'full'
                bycat[cat].append((idx, rho))
    samples = []
    for cat in ('full', 'k3'):
        arr = bycat[cat]
        assert arr
        k = min(20, len(arr))
        # deterministic evenly spaced sample across sorted list
        picks = [arr[(i * (len(arr) - 1)) // max(1, k - 1)] for i in range(k)]
        samples.extend((cat, idx, rho) for idx, rho in picks)
    return samples


def check_u_sample(hits, full):
    samples = pick_u_sample(hits, full)
    t0 = time.time()
    for cat, idx, rho in samples:
        h = hits[idx]
        m, q, n, aq = h['m'], 9, h['n'], h['alpha_q']
        lm = Counter({q - d: mult for d, mult in h['lam'].items()})
        lm[q] += m - 1 - h['h']
        built = se.build_cnf_exist(m, q, rho, lm, n, pq=1)
        assert built is not None, ('empty in U sample', cat, idx, rho)
        with Solver(name='kissat404', bootstrap_with=built[0].clauses) as s:
            assert not s.solve(), ('SAT model in U sample!', cat, idx, rho)
        if cat == 'k3':
            nfull = pb.level_counts(h['lam'], aq)
            n_dict = {u: nfull[u] for u in range(1, 10)}
            allocs = sa.get_allocations(n_dict, m, rho, aq)
            assert allocs, ('k3 U with no allocations', idx, rho)
            caps = rb.region_caps_split(m, rho)
            for hd in allocs:
                assert rb.allocation_ok(n_dict, hd, caps, nfull[9])
    print(f"PASS D: {len(samples)} stratified U calls re-solved UNSAT with unstrengthened "
          f"exact CNF + kissat404 ({time.time()-t0:.1f}s)")


def main():
    t0 = time.time()
    cnt, hits = sph.partition_hits(9, 41)
    assert cnt == EXPECT['partitions'] and len(hits) == EXPECT['hits']
    assert sum(h['rho'][1] - h['rho'][0] + 1 for h in hits) == EXPECT['calls']
    print(f"PASS A: Delta=41 scan totals: {cnt} partitions, {len(hits)} hits, "
          f"{EXPECT['calls']} calls")
    hits, full, cache = check_structure()
    check_provenance(full)
    # exact filter validations
    verify_filters.check_caps()
    verify_filters.check_target_regions()
    verify_filters.check_kappa()
    verify_filters.check_actual()
    check_u_sample(hits, full)
    print(f"ALL DELTA=41 VERIFIER CHECKS PASSED ({time.time()-t0:.1f}s)")


if __name__ == '__main__':
    main()
