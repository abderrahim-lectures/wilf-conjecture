#!/usr/bin/env python3
"""Independent audit of the n=3 RIT finite base:
 - all downsets size <= 20 (counts, |X1|=3, wild set, exact vm, injection, RIT_m)
 - corner bound up to m=17 and intermediate refutations
 - m=19 -> m=20 completion wall
 - comparison with saved canonical wild_m20.json
Exact integer arithmetic only.
"""
import sys, os, json, hashlib, math, time
from collections import Counter, defaultdict
import audit_core as A

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..', '..'))
DATA = os.path.join(ROOT, 'research', 'etame-rit-n3', 'data', 'wild_m20.json')
EXPECTED_WILD_SHA = "82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63"

def macmahon(N):
    c = [0]*(N+1); c[0] = 1
    for k in range(1, N+1):
        for _ in range(k):
            for n in range(k, N+1):
                c[n] += c[n-k]
    return c

def canon_perm(X):
    import itertools
    reps = []
    for p in itertools.permutations(range(3)):
        Y = tuple(sorted(tuple(u[p[i]] for i in range(3)) for u in X))
        reps.append(Y)
    return min(reps)

def main():
    t0 = time.time()
    MAXM = 20
    mac = macmahon(MAXM)
    total = Counter(); n1cnt = Counter(); n13 = Counter()
    # corner bound inputs up to 17
    inj_cnt = Counter(); max_c = {}; max_shape = {}
    wild_records = []
    dp_used = 0; greed_ok = 0
    seen = set()
    for X in A.enumerate_downsets(MAXM):
        assert A.is_downset(X)
        assert X not in seen
        seen.add(X)
        m = len(X)
        total[m] += 1
        n1 = A.n_units(X)
        n1cnt[n1] += 1
        if n1 != 3:
            continue
        n13[m] += 1
        D = m - 4
        # corner bound injective classification for m <= 17
        if m <= 17:
            abc = A.inj_bitset(X, m)
            if abc is not None:
                assert A.verify_inj(X, m, abc)
                inj_cnt[m] += 1
                c = len(A.corners(X))
                if m not in max_c or c > max_c[m]:
                    max_c[m] = c; max_shape[m] = tuple(X)
        # vm lower bound / exact
        covered, matching, loops_used = A.vm_greedy_certificate(X)
        if 2 * covered >= D:
            greed_ok += 1
            continue
        vm = A.vm_dp_exact(X)
        dp_used += 1
        assert covered <= vm
        if 2 * vm >= D:
            continue
        # wild
        assert not A.inj_bitset(X, m)   # independent bitset check
        m0 = None
        for mod in range(m, m + 60):
            if A.inj_bitset(X, mod) is not None:
                m0 = mod; break
        assert m0 is not None
        ritm = (4 + (m0 - m)) * vm - 2 * D
        assert ritm >= 0
        cs = A.corners(X)
        V, loops, edges = A.graph(X)
        wild_records.append(dict(
            m=m, n1=n1, D=D, vm=vm, margin=4*vm-2*D,
            corners=len(cs), V=len(V), loops=len(loops), edges=len(edges),
            seq=[list(s) for s in A.seq_of_shape(X)],
            m0=m0, delta=m0-m, ritm_margin=ritm,
            shape=tuple(sorted(X))))
    # ---- counts ----
    exp_total = [1,3,6,13,24,48,86,160,282,500,859,1479,2485,4167,6879,11297,18334,29601,47330,75278]
    for m in range(1, MAXM+1):
        assert total[m] == mac[m] == exp_total[m-1], (m, total[m], mac[m], exp_total[m-1])
    assert sum(total.values()) == 198832
    exp_n13 = {4:1,5:6,6:18,7:44,8:97,9:195,10:377,11:694,12:1251,13:2185,
               14:3765,15:6354,16:10607,17:17446,18:28449,19:45863,20:73400}
    assert dict(n13) == exp_n13
    assert sum(n13.values()) == 190752
    assert len(wild_records) == 320
    assert greed_ok + dp_used == 190752
    print('CENSUS counts OK; greedy-certified', greed_ok, 'DP-checked', dp_used)
    wc = Counter(r['m'] for r in wild_records)
    assert dict(sorted(wc.items())) == {13:3,17:126,18:45,19:118,20:28}
    # ---- compare with saved canonical JSON ----
    blob = open(DATA, 'rb').read()
    assert hashlib.sha256(blob).hexdigest() == EXPECTED_WILD_SHA
    saved = json.loads(blob.decode())
    assert len(saved) == 320
    my_by_key = {r['shape']: r for r in wild_records}
    assert len(my_by_key) == 320
    for r in saved:
        seq = tuple(tuple(s) for s in r['seq'])
        X = A.shape_of_seq(seq)
        key = tuple(sorted(X))
        assert key in my_by_key, 'saved wild shape missing from recomputation'
        mine = my_by_key[key]
        for f in ('m','n1','D','vm','margin','corners','V','loops','edges','m0','delta','ritm_margin'):
            assert mine[f] == r[f], (f, mine[f], r[f], key)
    print('SAVED wild_m20.json: SHA-256 and all 320 records match independent recomputation')
    # ---- wild invariants / RIT_m histograms ----
    delta_hist = defaultdict(Counter)
    for r in wild_records:
        delta_hist[r['m']][r['delta']] += 1
    exp_delta = {
        13:{2:3},
        17:{2:24,3:54,4:18,5:27,7:3},
        18:{2:6,4:18,6:21},
        19:{1:18,3:24,4:12,5:33,6:12,7:15,9:3,11:1},
        20:{4:6,5:6,6:6,8:6,10:4}}
    assert {m:dict(c) for m,c in delta_hist.items()} == exp_delta
    assert min(r['ritm_margin'] for r in wild_records) == 5
    # wild margin histograms
    mh = Counter(r['margin'] for r in wild_records)
    print('wild count', len(wild_records), 'sizes', dict(sorted(wc.items())), 'margin hist', dict(sorted(mh.items())), 'min RIT_m margin', min(r['ritm_margin'] for r in wild_records))
    # ---- canonical orbits of m=13 and simplex statements ----
    w13 = [r for r in wild_records if r['m'] == 13]
    assert len(w13) == 3 and len({canon_perm(r['shape']) for r in w13}) == 1
    for r in w13:
        X = set(r['shape'])
        assert (len(X), A.n_units(X), r['D'], r['vm'], r['margin'], r['corners'], r['V'], r['loops'], r['edges']) == (13,3,9,4,-2,6,6,2,9)
        assert A.inj_bruteforce(X, 13) is None
        abc = A.inj_bruteforce(X, 15)
        assert abc is not None and A.verify_inj(X, 15, abc)
        # no injection at 14 too (delta=2 minimal)
        assert A.inj_bruteforce(X, 14) is None
    simplex = frozenset((i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k <= 3)
    assert len(simplex) == 20
    deep = [r for r in wild_records if r['margin'] == -8]
    assert len(deep) == 1 and frozenset(deep[0]['shape']) == simplex
    sub18 = [r for r in wild_records if r['m'] == 18 and frozenset(r['shape']) <= simplex]
    sub17 = [r for r in wild_records if r['m'] == 17 and frozenset(r['shape']) <= simplex]
    sub19_m6 = [r for r in wild_records if r['m'] == 19 and r['margin'] == -6 and frozenset(r['shape']) <= simplex]
    assert len(sub18) == 45 and len(sub17) == 120 and len(sub19_m6) == 10
    # all 45 deletions of two top degree-3 monomials are wild; etc.
    top3 = [u for u in simplex if A.deg(u) == 3]
    assert len(top3) == 10
    import itertools
    for pair in itertools.combinations(top3, 2):
        Y = simplex - set(pair)
        assert tuple(sorted(Y)) in my_by_key, ('missing top-del wild', pair)
    print('minimal wild m=13 orbit, simplex top-deletion counts, unique margin -8: OK')
    # ---- corner bound table up to 17 ----
    exp_inj = {4:1,5:6,6:18,7:43,8:91,9:165,10:273,11:426,12:630,13:890,14:1269,15:1584,16:2142,17:2643}
    exp_maxc = {4:3,5:3,6:3,7:4,8:4,9:5,10:5,11:5,12:5,13:6,14:6,15:6,16:7,17:7}
    assert dict(inj_cnt) == exp_inj, (dict(inj_cnt), exp_inj)
    assert max_c == exp_maxc, (max_c, exp_maxc)
    for m in range(4, 18):
        assert max_c[m] <= math.isqrt(4*m) - 1
    print('COORNER BOUND table m<=17 matches and bound holds')
    # two-corner slicing counterexample m=14
    seq14 = ((4,2,1),(3,2),(1,),(1,))
    X14 = A.shape_of_seq(seq14)
    assert len(X14) == 14 and A.n_units(X14) == 3
    abc = A.inj_bitset(X14, 14)
    assert abc is not None
    # check explicit (1,11,9)
    assert A.verify_inj(X14, 14, (1,11,9))
    def slice_corners(part):
        return sum(1 for i,h in enumerate(part) if h > (part[i+1] if i+1 < len(part) else 0))
    def max_slice_corners(X, axis):
        slices = {}
        for u in X:
            c = u[axis]
            rem = tuple(u[t] for t in range(3) if t != axis)
            slices.setdefault(c, set()).add(rem)
        best = 0
        for c, pts in slices.items():
            maxa = max(a for a,b in pts)
            part = []
            for a in range(maxa+1):
                hs = [b for aa,b in pts if aa == a]
                part.append(max(hs)+1 if hs else 0)
            while part and part[-1] == 0: part.pop()
            best = max(best, slice_corners(tuple(part)))
        return best
    assert [max_slice_corners(X14, ax) for ax in range(3)] == [3,3,3]
    print('two-corner slicing refutation m=14: injection (1,11,9), max slice corners [3,3,3]')
    # ---- m=19 -> m=20 wall, fully recomputed ----
    m19 = [r for r in wild_records if r['m'] == 19]
    assert len(m19) == 118
    inj20 = 0; total_maps = 0; ext = Counter(); add_counts = set()
    for r in m19:
        X = set(r['shape'])
        if A.inj_bitset(X, 20) is None:
            continue
        inj20 += 1
        assert r['margin'] == -2
        # all injection maps by brute force (20^3 only)
        maps = []
        for a in range(20):
            for b in range(20):
                for c in range(20):
                    if A.verify_inj(X, 20, (a,b,c)):
                        maps.append((a,b,c))
        assert maps
        for abc in maps:
            total_maps += 1
            a,b,c = abc
            used = {(a*i+b*j+c*k) % 20 for (i,j,k) in X}
            free = set(range(20)) - used
            assert len(free) == 1
            fr = next(iter(free))
            # immediate downset extensions = v outside X with all lower neighbours in X
            adds = set()
            for u in X:
                for t in range(3):
                    v = list(u); v[t] += 1; v = tuple(v)
                    if v in X: continue
                    if all((v[0]-(s==0), v[1]-(s==1), v[2]-(s==2)) in X for s in range(3) if v[s] > 0):
                        adds.add(v)
            adds_free = sorted(v for v in adds if (a*v[0]+b*v[1]+c*v[2]) % 20 == fr)
            add_counts.add(len(adds_free))
            assert len(adds_free) == 1, (len(adds), len(adds_free))
            v = adds_free[0]
            Y = set(X); Y.add(v)
            assert len(Y) == 20
            vm = A.vm_dp_exact(Y)
            marg = 4*vm - 2*16
            assert marg in (8,12), marg
            ext[marg] += 1
    assert inj20 == 18 and total_maps == 336 and add_counts == {1}
    assert dict(ext) == {8:48, 12:288}, dict(ext)
    print('m=19->20 wall: 18/118 injective mod 20; 336 maps; unique free addable; margins', dict(ext))
    print('ALL AUDIT CENSUS CHECKS PASSED elapsed %.2fs' % (time.time()-t0))

if __name__ == '__main__':
    main()
