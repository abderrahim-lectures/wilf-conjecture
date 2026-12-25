#!/usr/bin/env python3
"""Exact RIT_m and minimal-modulus wall checks from the canonical wild data.

Checks:
  * all 320 wild 3-var shapes of size <=20 (canonical data/wild_m20.json)
    satisfy RIT_m at their minimal injective modulus m0; minimum margin 5;
  * delta=m0-|X| histogram by size;
  * the m=19 -> m=20 completion wall: exactly 18 of the 118 wild size-19
    shapes are injective mod 20; for each injection map the free residue has
    exactly one immediately addable monomial, and every such one-element
    completion has RIT margin 8 or 12 (never negative).
"""
import sys, json, hashlib, time
from collections import Counter, defaultdict
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritlib as R

DATA_SHA = "82d93c703763584b73eecd3d1ac8e268acf68e94da2441d5ec1c7f709c24ff63"

def main():
    t0 = time.time()
    data_path = Path(__file__).resolve().parent / 'data' / 'wild_m20.json'
    blob = data_path.read_bytes()
    assert hashlib.sha256(blob).hexdigest() == DATA_SHA
    recs = json.loads(blob.decode())
    assert len(recs) == 320
    assert min(r['ritm_margin'] for r in recs) == 5
    delta_by_m = defaultdict(Counter)
    for r in recs:
        delta_by_m[r['m']][r['delta']] += 1
    expected_delta = {
        13: {2: 3},
        17: {2: 24, 3: 54, 4: 18, 5: 27, 7: 3},
        18: {2: 6, 4: 18, 6: 21},
        19: {1: 18, 3: 24, 4: 12, 5: 33, 6: 12, 7: 15, 9: 3, 11: 1},
        20: {4: 6, 5: 6, 6: 6, 8: 6, 10: 4},
    }
    assert {m: dict(c) for m, c in delta_by_m.items()} == expected_delta
    print('RIT_m: all 320 wild shapes satisfy generalized RIT_m; min margin 5; delta histogram asserted')
    # m=19 -> m=20 completion wall
    m19 = [r for r in recs if r['m'] == 19]
    assert len(m19) == 118
    inj20 = 0; map_checks = 0; ext_counts = Counter(); add_count_set = set()
    for r in m19:
        X = R.shape_from_slices([tuple(s) for s in r['seq']])
        diffs = R.diffs_of(X)
        if not R.has_inj3(X, 20, diffs):
            continue
        inj20 += 1
        assert r['margin'] == -2
        # all injection maps mod 20
        maps = []
        for a in range(20):
            for b in range(20):
                for c in range(20):
                    if R.verify_map3(X, 20, a, b, c):
                        maps.append((a, b, c))
        assert len(maps) >= 1
        for (a, b, c) in maps:
            map_checks += 1
            used = {(i*a + j*b + k*c) % 20 for (i, j, k) in X}
            free = set(range(20)) - used
            assert len(free) == 1
            fr = next(iter(free))
            adds = set()
            for u in X:
                for t in range(3):
                    v = list(u); v[t] += 1; v = tuple(v)
                    if v in X:
                        continue
                    ok = True
                    for s in range(3):
                        if v[s] > 0:
                            w = list(v); w[s] -= 1; w = tuple(w)
                            if w not in X:
                                ok = False; break
                    if ok and (v[0]*a + v[1]*b + v[2]*c) % 20 == fr:
                        adds.add(v)
            add_count_set.add(len(adds))
            assert len(adds) == 1
            for v in adds:
                Y = set(X); Y.add(v)
                assert len(Y) == 20
                vm = R.vm_subset_dp(Y)
                marg = 4 * vm - 2 * (20 - 4)
                assert marg in (8, 12), marg
                ext_counts[(r['margin'], marg)] += 1
    assert inj20 == 18
    assert add_count_set == {1}
    print(f'm=19 wall: {inj20}/118 wild size-19 shapes injective mod 20; {map_checks} injection maps checked;')
    print('  each map has exactly one addable free-residue monomial; completion margins:',
          dict(ext_counts))
    print('WALL CHECKS PASSED (elapsed %.2fs)' % (time.time()-t0))

if __name__ == '__main__':
    main()
