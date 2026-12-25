#!/usr/bin/env python3
"""Exact verification of RIT / RIT_m for all 3-variable downsets of size <= 20.

For every nonempty 3-variable downset X of size m <= 20:
  * if |X1| < 3, RIT is covered analytically (verify_small checks only counts);
  * if |X1| = 3, D = m-4.  A directly verified matching certificate proves
    vm >= D/2 whenever possible; otherwise exact subset DP computes vm.
    Shapes with 2*vm < D are 'wild'; every wild shape is tested for residue
    injection mod m (exact bitmask search) and must have none.
  * for every wild shape the minimal injective modulus m0 >= m is found and
    RIT_m margin (|X1|+1+(m0-m))*vm - 2D is asserted >= 0.
All counts, wild-shape records and SHA-256 hashes are asserted against the
stored canonical data file.
"""
import sys, os, json, hashlib, itertools, random, time
from collections import Counter, defaultdict
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritlib as R

MAXM = 20
EXPECTED_WILD_SHA = "82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63"

def netx_exact_vm(X):
    import networkx as nx
    V, loops, edges = R.graph_data(X)
    G = nx.Graph(); G.add_nodes_from(V)
    for u, v in edges:
        wt = (0 if u in loops else 1) + (0 if v in loops else 1)
        if wt:
            G.add_edge(u, v, weight=wt)
    mw = 0
    if G.number_of_edges():
        M = nx.max_weight_matching(G, maxcardinality=False)
        mw = sum(G[a][b]['weight'] for a, b in M)
    return len(loops) + mw

def main():
    t0 = time.time()
    mac = R.macmahon_coeffs(MAXM)
    total = Counter(); n1_3 = Counter(); other_n1 = Counter()
    seen_shapes = set()
    wild_records = []
    tame_cert = 0; tame_dp = 0; wild_count = 0
    for seq in R.gen_3d_downsets_max_size(MAXM):
        X = R.shape_from_seq(seq)
        assert R.is_divset(X)
        m = len(X)
        # uniqueness of slice representation
        assert X not in seen_shapes
        seen_shapes.add(X)
        total[m] += 1
        n1 = R.n1_of(X)
        if n1 != 3:
            other_n1[(m, n1)] += 1
            continue
        n1_3[m] += 1
        D = m - 4
        # Try a directly verified matching certificate from networkx proposal.
        covered, matching, loops_used = R.vm_net_certificate(X)
        if 2 * covered >= D:
            tame_cert += 1
            continue
        # Borderline: compute exact vm by subset DP.
        vm = R.vm_subset_dp(X)
        assert covered <= vm, ('certificate exceeds DP vm', m, covered, vm)
        if 2 * vm >= D:
            tame_dp += 1
            continue
        # Wild shape.
        wild_count += 1
        margin = 4 * vm - 2 * D
        assert margin < 0
        diffs = R.diffs_of(X)
        assert not R.has_inj3(X, m, diffs), ('wild injective!', m, seq, vm, D)
        # minimal injective modulus m0 >= m
        m0 = None
        for mod in range(m, m + 60):
            if R.has_inj3(X, mod, diffs):
                m0 = mod; break
        assert m0 is not None
        delta = m0 - m
        ritm_margin = (n1 + 1 + delta) * vm - 2 * D
        assert ritm_margin >= 0, ('RIT_m violation', m, seq, vm, D, m0)
        corners = R.corners_of(X)
        V, loops, edges = R.graph_data(X)
        wild_records.append(dict(
            m=m, n1=n1, D=D, vm=vm, margin=margin,
            corners=len(corners), V=len(V), loops=len(loops),
            edges=len(edges), seq=[list(s) for s in seq],
            m0=m0, delta=delta, ritm_margin=ritm_margin))
    # ---- completeness / uniqueness controls ----
    # all nonempty downsets size<=20; adding the empty downset gives MacMahon
    assert all(total[m] == mac[m] for m in range(1, MAXM + 1)), 'MacMahon count mismatch'
    assert sum(total.values()) == sum(mac[1:MAXM + 1]) == 198832
    assert sum(n1_3.values()) == 190752
    assert n1_3 == Counter({4:1,5:6,6:18,7:44,8:97,9:195,10:377,11:694,
        12:1251,13:2185,14:3765,15:6354,16:10607,17:17446,18:28449,
        19:45863,20:73400})
    assert wild_count == 320
    assert tame_cert + tame_dp + wild_count == 190752
    assert tame_dp == 0  # every non-wild shape is certified by a matching
    wc = Counter(r['m'] for r in wild_records)
    assert wc == Counter({13:3,17:126,18:45,19:118,20:28})
    # ---- canonical wild-data hash ----
    records_sorted = sorted(wild_records, key=lambda r: (r['m'], r['seq']))
    blob = json.dumps(records_sorted, sort_keys=True, separators=(',', ':')).encode()
    sha = hashlib.sha256(blob).hexdigest()
    assert sha == EXPECTED_WILD_SHA, ('wild hash changed', sha)
    # compare with saved data file if present
    data_path = Path(__file__).resolve().parent / 'data' / 'wild_m20.json'
    if data_path.exists():
        assert data_path.read_bytes() == blob, 'stored wild_m20.json differs'
    # ---- matching-number control: subset DP vs exact weighted matching, m<=12 ----
    dp_checks = 0
    for seq in R.gen_3d_downsets_max_size(12):
        X = R.shape_from_seq(seq)
        if len(X) < 4 or R.n1_of(X) != 3:
            continue
        assert R.vm_subset_dp(X) == netx_exact_vm(X)
        dp_checks += 1
    # ---- residue-injection controls: bitmask vs brute force ----
    # positive control: box {0,1}^3 and sign/permutation; negative: abstract n=2 deg<=3
    box = frozenset((i,j,k) for i in (0,1) for j in (0,1) for k in (0,1))
    assert R.has_inj3(box, 8) and R.brute_has_inj3(box, 8)
    assert R.verify_map3(box, 8, 1, 2, 4)
    Y2 = {(i,j) for i in range(4) for j in range(4) if i+j <= 3}
    assert not R.has_inj2(Y2, 10)
    # brute-force cross-check of bitmask injectivity on 40 small/mid shapes
    rng = random.Random(20261224)
    sample = []
    for seq in R.gen_3d_downsets_max_size(8):
        X = R.shape_from_seq(seq)
        if R.n1_of(X) == 3:
            sample.append(X)
    for X in rng.sample(sample, min(40, len(sample))):
        m = len(X)
        assert bool(R.has_inj3(X, m)) == bool(R.brute_has_inj3(X, m))
    # brute force the minimal wild m=13 orbit and find first injective maps
    w13 = [r for r in records_sorted if r['m'] == 13]
    assert len(w13) == 3
    Xs = [R.shape_from_slices([tuple(s) for s in r['seq']]) for r in w13]
    # one S3 orbit
    canon = {R.canonical_perm(X) for X in Xs}
    assert len(canon) == 1
    for X in Xs:
        assert R.n1_of(X) == 3 and len(X) == 13
        assert not R.brute_has_inj3(X, 13)
        assert R.brute_has_inj3(X, 15)
        mp = R.brute_has_inj3(X, 15, want_map=True)
        assert R.verify_map3(X, 15, *mp)
        V, loops, edges = R.graph_data(X)
        vm = R.vm_subset_dp(X)
        assert len(V) == 6 and len(loops) == 2 and len(edges) == 9 and vm == 4
        assert len(R.corners_of(X)) == 6
        assert 4*vm - 2*(13-4) == -2
        assert (3 + 1 + 2)*vm - 18 == 6
    # unique margin -8 shape at m=20 is the degree<=3 simplex
    simplex = frozenset((i,j,k) for i in range(4) for j in range(4)
                        for k in range(4) if i+j+k <= 3)
    deep = [r for r in records_sorted if r['margin'] == -8]
    assert len(deep) == 1
    assert R.shape_from_slices([tuple(s) for s in deep[0]['seq']]) == simplex
    # subsets of the degree<=3 simplex account for the m=18 wild shapes
    sub18 = [r for r in records_sorted if r['m'] == 18
             and R.shape_from_slices([tuple(s) for s in r['seq']]) <= simplex]
    assert len(sub18) == 45
    sub17 = [r for r in records_sorted if r['m'] == 17
             and R.shape_from_slices([tuple(s) for s in r['seq']]) <= simplex]
    assert len(sub17) == 120
    # ---- RIT_m summary ----
    delta_hist = defaultdict(Counter)
    for r in records_sorted:
        delta_hist[r['m']][r['delta']] += 1
    min_ritm = min(r['ritm_margin'] for r in records_sorted)
    print(f'total nonempty 3-var downsets size<={MAXM}: {sum(total.values())} (MacMahon match)')
    print(f'n1=3 shapes: {sum(n1_3.values())}; tame certified by matching: {tame_cert}; wild: {wild_count}')
    print('wild by size:', dict(sorted(wc.items())))
    print('wild canonical SHA-256:', sha)
    print('subset-DP vs exact matching controls (m<=12):', dp_checks)
    print('all wild fail injection mod |X|; all wild satisfy RIT_m at minimal m0; min RIT_m margin', min_ritm)
    print('minimal injective modulus gaps delta=m0-|X| by wild size:')
    for m in sorted(delta_hist):
        print(' ', m, dict(sorted(delta_hist[m].items())))
    print('minimal wild m=13: 3 shapes, one S3 orbit, invariants m13 n1=3 D9 V6 loops2 edges9 corners6 vm4 margin-2; no inj mod13; first inj mod15; RIT_m margin 6')
    print('unique margin -8 wild at m=20 is the degree<=3 simplex; 45/45 m=18 wild and 120/126 m=17 wild are simplex-minus-top')
    print('SMALL RIT n=3 CHECKS PASSED (elapsed %.2fs)' % (time.time()-t0))

if __name__ == '__main__':
    main()
