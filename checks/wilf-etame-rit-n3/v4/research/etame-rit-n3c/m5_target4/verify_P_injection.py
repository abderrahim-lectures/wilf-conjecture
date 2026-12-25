#!/usr/bin/env python3
"""Exact verifier for P_p injection results (Target 4).

No floating point is used.  The C++ helper search_P3 is an exact exhaustive
search over all (a,b,c) mod m: by unit scaling, a may be normalized to
gcd(a,m), so only proper divisors of m need be tested.
"""
import itertools, math, subprocess, sys, json, hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEARCH = HERE / "search_P3"

def P_points(p):
    d = [x - 1 for x in p]
    X = set()
    for k in range(3):
        w = [(2*d[i] + 1 if i == k else d[i]) for i in range(3)]
        for u in itertools.product(*(range(c + 1) for c in w)):
            X.add(u)
    D = math.prod(p)
    assert len(X) == 4 * D, (p, len(X), 4*D)
    return X

def verify_map(p, abc):
    X = P_points(p)
    m = len(X)
    vals = {(abc[0]*u[0] + abc[1]*u[1] + abc[2]*u[2]) % m for u in X}
    return len(vals) == m

def coprime_pair(p):
    for i in range(3):
        for j in range(i+1, 3):
            if math.gcd(p[i], p[j]) == 1:
                return i, j
    return None

def construct_map(p):
    """Explicit injection when some two coordinates are coprime."""
    pair = coprime_pair(p)
    if pair is None:
        return None
    ia, ic = pair
    k = 3 - ia - ic
    x, y, R = p[ia], p[ic], p[k]
    assert math.gcd(x, y) == 1
    g = x * y
    t_found = None
    for t in range(y):
        B = 2*R + 1 + 4*R*t
        if math.gcd(B, y) == 1:
            t_found = t
            break
    assert t_found is not None, ("no lift t", p, x, y, R)
    t = t_found
    B = 2*R + 1 + 4*R*t
    abc = [0, 0, 0]
    abc[ia] = y                  # shift g = x*y
    abc[k]  = 2*g                # shift m/2 = 2*g*R
    abc[ic] = x * B              # shift m/2 + g mod m
    return tuple(abc), t, g

def run_search(p, expected_found=None):
    r = subprocess.run([str(SEARCH), str(p[0]), str(p[1]), str(p[2])],
                       capture_output=True, text=True)
    out = r.stdout.strip()
    first = out.split()[0] if out else ''
    if first == 'FOUND':
        vals = list(map(int, out.split()[1:4]))
        assert r.returncode == 0
        assert verify_map(p, tuple(vals)), ('invalid found map', p, vals)
        res = ('FOUND', tuple(vals))
    else:
        assert first == 'NONE', (p, r.returncode, out, r.stderr)
        assert r.returncode == 1
        res = ('NONE', None)
    if expected_found is not None:
        assert (res[0] == 'FOUND') == expected_found, ('unexpected result', p, res)
    return res

def main():
    t0 = __import__('time').time()
    # 1. Direct verification of the explicit coprime-pair construction.
    pos_count = 0
    for p in itertools.product(range(1, 8), repeat=3):
        cm = construct_map(p)
        has_pair = coprime_pair(p) is not None
        assert (cm is not None) == has_pair
        if cm is not None:
            abc, t, g = cm
            assert verify_map(p, abc), ('construction failed', p, abc, t)
            pos_count += 1
    print('constructive coprime-pair verifier: product(1..7)^3, positive shapes =', pos_count)

    # 1b. All min(p)=1 shapes with k,L <= 15 (subsumed by construction).
    cnt_min1 = 0
    for k in range(1, 16):
        for L in range(1, 16):
            for p in set(itertools.permutations((1, k, L))):
                cm = construct_map(p)
                assert cm is not None and verify_map(p, cm[0]), ('min1 failed', p, cm)
                cnt_min1 += 1
    print('min(p_i)=1 controls verified:', cnt_min1)

    # 1c. The (10,14,15) witness, where the naive lift t=0 fails but t=1 works.
    p_w = (10, 14, 15)
    cm = construct_map(p_w)
    assert cm is not None and cm[0] == (420, 15, 854), cm
    assert verify_map(p_w, cm[0])
    print('witness (10,14,15):', cm[0], 't=', cm[1], 'g=', cm[2], 'verified bijective')

    # 2. Exact exhaustive grid controls on sorted triples 2<=p_i<=6.
    grid_count = 0
    for p in itertools.combinations_with_replacement(range(2, 7), 3):
        expected_pos = coprime_pair(p) is not None
        run_search(p, expected_pos)
        grid_count += 1
    print('exact exhaustive grid 2<=p_i<=6 verified:', grid_count, 'sorted triples')

    # 3. Exact non-injection certificates (including the refutation of the
    #    m4 parity/constant conjecture at (3,3,6), and gcd=1 but no coprime pair).
    negatives = [(3,3,6),(3,6,6),(3,3,9),(3,6,9),(5,5,10),(6,10,15),(6,14,21)]
    for p in negatives:
        assert coprime_pair(p) is None
        res = run_search(p, False)
        assert res[0] == 'NONE'
        print('exact NONE p=', p, 'm=', 4*math.prod(p))
    # (3,3,6) is not all-even and not constant: direct refutation of old conjecture.
    assert not all(x % 2 == 0 for x in (3,3,6)) and len(set((3,3,6))) > 1

    cert = {
        'theorem': 'P_p admits a linear residue injection mod 4D whenever some pair p_i,p_j is coprime (explicit lifted construction).',
        'refutation_m4_conjecture': {'witness': [3,3,6], 'm': 216, 'all_even': False, 'constant': False, 'result': 'NONE'},
        'exact_negatives': [{'p': list(p), 'm': 4*math.prod(p)} for p in negatives],
        'exact_grid_sorted_2_to_6': {'count': grid_count, 'predicate': 'injective iff some pair coprime'},
        'construction_controls': {'cube_1_to_7_positive': pos_count, 'min_p_1_labeled': cnt_min1},
        'witness_10_14_15': {'map': [420,15,854], 'lift_t': 1, 'g': 210},
    }
    (HERE/'certificate_P.json').write_text(json.dumps(cert, indent=2, sort_keys=True)+'\n')
    print('ALL P-INJECTION CHECKS PASSED elapsed %.2fs' % (__import__('time').time()-t0))

if __name__ == '__main__':
    main()
