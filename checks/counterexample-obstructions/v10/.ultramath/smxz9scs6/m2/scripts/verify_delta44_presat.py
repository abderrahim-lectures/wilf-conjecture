#!/usr/bin/env python3
"""Independent exact verifier for the Delta=44 (q=9,p_q=1,|L|=53) pre-SAT
classification certs/delta44_presat.jsonl.

Checks:
  A. Recompute formal scan partition_hits(9,44): partitions=15761,
     hits=33947, calls=901722.
  B. Recompute all 27739 pair-bound cache entries with compute_bounds and
     compare exactly with certs/bounds_cache_delta44.jsonl; additionally
     compare compute_bounds_ref on a deterministic sample of cache groups.
  C. Run verify_filters soundness validations on region geometry, kappa,
     all actual m=4..6 q=9 semigroups, and single-selector positive controls.
  D. Check certificate completeness/uniqueness (all 33947 hits), every
     B/K/A/R status re-derived from scratch:
       B <=> bound[rho] < alpha_q;
       K <=> not B and kdc_kill(S,9,m,rho);
       A/R <=> not B, not K and exact existence/non-existence of an
               admissible H-level allocation satisfying allocation_ok and
               the old capped pair bound Pcaps >= alpha_q.
     Exact totals B=526835 K=139644 A=11713 R=223530, S=0 (no SAT claimed).
All arithmetic is exact Python integer arithmetic.  No floating point occurs
in any assertion.
"""
import os, sys, json, time, itertools, hashlib, argparse
from collections import Counter

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import scan_pq1_hits as sph
import pairbound as pb
import kdc
import regionbound as rb
import verify_filters

EXPECT = dict(partitions=15761, hits=33947, calls=901722,
              B=526835, K=139644, A=11713, R=223530)


def has_alloc_fast(n, m, rho, aq, caps):
    """Exact decision for existence of an admissible H-level allocation;
    returns (bool, witness_h_or_None).  Merged computation of region bounds
    and Pcaps to avoid recomputing raw_components."""
    n9 = n[9]
    rstar = m - 1 - rho
    A_lo, A_hi, B_lo, B_hi = pb.region_caps(rstar, rho)
    ranges = [range(n[u] + 1) for u in (2, 3, 4, 5, 6, 7, 8)]
    for hs in itertools.product(*ranges):
        s = hs[0] + hs[1] + hs[2] + hs[3] + hs[4] + hs[5] + hs[6]
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        hd = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
              6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        l, LL8, LL9, LH9, HH9, HH10 = rb.raw_components(n, hd)
        l9 = n9 - h9
        c = caps
        PL = (min(LL8, c['LL_hi_wrap']) + min(LL9, c['LL_lo'])
              + min(LH9, c['LH_wrap']) + min(HH10, c['HH10_L']))
        PH = (min(LL8, c['LL_hi_mid'])
              + min(LH9, c['LH_mid'])
              + min(HH9, c['HH_high'])
              + min(HH10, c['HH10_H']))
        ok = ((PL >= l9 - 1 and PH >= h9)
              or (h9 >= 1 and PL >= l9 and PH >= h9 - 1))
        if not ok:
            continue
        Pcaps = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                 + min(HH9, B_hi) + min(HH10, B_lo))
        if Pcaps >= aq:
            return True, hd
    return False, None


def check_bounds():
    t0 = time.time()
    cnt, hits = sph.partition_hits(9, 44)
    assert cnt == EXPECT['partitions'] and len(hits) == EXPECT['hits']
    tot_calls = sum(h['rho'][1] - h['rho'][0] + 1 for h in hits)
    assert tot_calls == EXPECT['calls']
    print(f"PASS A: Delta=44 scan totals: {cnt} partitions, {len(hits)} hits, "
          f"{tot_calls} calls", flush=True)
    # recompute all bounds
    cache_file = os.path.join(HERE, 'certs/bounds_cache_delta44.jsonl')
    loaded = {}
    with open(cache_file) as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                loaded[(tuple(r['n']), r['m'])] = r['bounds']
    groups = {}
    for h in hits:
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        groups[(nvec, h['m'])] = n
    assert len(groups) == len(loaded) == 27739
    keys = sorted(groups)
    for key in keys:
        n = groups[key]
        b = pb.compute_bounds(n, key[1], capped=True)
        assert loaded[key] == b, ('bounds cache mismatch', key)
    print(f"PASS B1: {len(keys)} bound cache entries recomputed exactly "
          f"({time.time()-t0:.1f}s)", flush=True)
    # slow reference implementation on deterministic sample including extremes
    sample_idx = sorted(set([0, 1, 2, len(keys) // 2, len(keys) - 1]
                            + [i * (len(keys) - 1) // 24 for i in range(25)]))
    for i in sample_idx:
        key = keys[i]
        n = groups[key]
        bref = pb.compute_bounds_ref(n, key[1], capped=True)
        assert bref == loaded[key], ('ref bounds mismatch', key)
    print(f"PASS B2: compute_bounds_ref matches cache on {len(sample_idx)} sample groups",
          flush=True)
    return hits, loaded


def check_cert(hits, cache):
    t0 = time.time()
    cert_path = os.path.join(HERE, 'certs/delta44_presat.jsonl')
    recs = {}
    with open(cert_path) as f:
        for line in f:
            if line.strip():
                r = json.loads(line)
                assert r['Delta'] == 44
                assert r['idx'] not in recs
                recs[r['idx']] = r
    assert len(recs) == len(hits) and set(recs) == set(range(len(hits)))
    tot = Counter()
    capcache = {}
    n_checked = 0
    for idx, h in enumerate(hits):
        r = recs[idx]
        assert r['m'] == h['m'] and r['n'] == h['n'] and r['alpha_q'] == h['alpha_q']
        assert r['h'] == h['h']
        assert r['rho_lo'] == h['rho'][0] and r['rho_hi'] == h['rho'][1]
        assert {int(k): v for k, v in r['lam'].items()} == h['lam']
        calls = h['rho'][1] - h['rho'][0] + 1
        assert r['calls'] == calls and len(r['status']) == calls
        n = pb.level_counts(h['lam'], h['alpha_q'])
        nvec = tuple(n[u] for u in range(1, 10))
        b = cache[(nvec, h['m'])]
        assert r['bound'] == b
        assert r['source'] == 'certs/delta44_presat.jsonl'
        assert set(r['status']) <= {'B', 'K', 'A', 'R'}
        S = kdc.level_sizes_from_lam(h['lam'], 9)
        m = h['m']; aq = h['alpha_q']
        nd = {u: n[u] for u in range(1, 10)}
        for j, rho in enumerate(range(h['rho'][0], h['rho'][1] + 1)):
            st = r['status'][j]
            below = b[rho] < aq
            if st == 'B':
                assert below, ('B invalid', idx, rho)
                tot['B'] += 1
                continue
            assert not below, ('B priority violated', idx, rho, st)
            kval = kdc.kdc_kill(S, 9, m, rho)
            if st == 'K':
                assert kval, ('K invalid', idx, rho)
                tot['K'] += 1
                continue
            assert not kval, ('K priority violated', idx, rho, st)
            key = (m, rho)
            caps = capcache.get(key)
            if caps is None:
                caps = rb.region_caps_split(m, rho)
                capcache[key] = caps
            ok, hd = has_alloc_fast(nd, m, rho, aq, caps)
            if st == 'A':
                assert not ok, ('A invalid (allocation exists)', idx, rho, hd)
                tot['A'] += 1
            else:
                assert st == 'R' and ok, ('R invalid (no allocation)', idx, rho)
                tot['R'] += 1
            n_checked += 1
    assert tot['B'] == EXPECT['B'] and tot['K'] == EXPECT['K']
    assert tot['A'] == EXPECT['A'] and tot['R'] == EXPECT['R']
    assert tot['B'] + tot['K'] + tot['A'] + tot['R'] == EXPECT['calls']
    sha = hashlib.sha256(open(cert_path, 'rb').read()).hexdigest()
    print(f"PASS D: Delta=44 certificates complete/unique: {len(hits)} hits, "
          f"{EXPECT['calls']} calls; B={tot['B']} K={tot['K']} A={tot['A']} "
          f"R={tot['R']} S=0; checked={n_checked} ({time.time()-t0:.1f}s)", flush=True)
    print(f"cert_sha256 {sha}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--skip-filters', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    hits, cache = check_bounds()
    if not args.skip_filters:
        verify_filters.main()
    check_cert(hits, cache)
    print(f"ALL DELTA=44 PRE-SAT VERIFIER CHECKS PASSED ({time.time()-t0:.1f}s)")


if __name__ == '__main__':
    main()
