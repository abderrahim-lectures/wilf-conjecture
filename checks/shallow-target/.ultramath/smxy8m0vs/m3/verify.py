#!/usr/bin/env python3
"""Exact verifier for m3 (swarm smxy8m0vs), direction d7:
Apery-poset / type-certified checks of W0 >= -p_q.

All arithmetic is Python integer (and exact Fraction where indicated);
C++ box_scan uses long long / __int128-free exact integer arithmetic only.
Run from this directory or from anywhere:
    python3 .ultramath/smxy8m0vs/m3/verify.py
It re-compiles and re-runs the two exhaustive Kunz scans and compares
them with certificate.json, then checks all analytic type/poset claims
on an independent small box and on named families.
"""
import os, sys, json, subprocess, math
from fractions import Fraction
from semigroup_utils import (
    enumerate_kunz, apery_from_kunz, invariants_from_apery,
    apery_from_gens, invariants_union
)

HERE = os.path.dirname(os.path.abspath(__file__))

def max_apery_data(w):
    m = len(w)
    def inS(x):
        return x >= 0 and w[x % m] <= x
    maxap = []
    iso = 0
    mincnt = 0
    for i in range(1, m):
        hasup = False; hasdown = False
        x = w[i]
        for j in range(1, m):
            if i == j: continue
            y = w[j]
            if y > x and inS(y - x): hasup = True
            if x > y and inS(x - y): hasdown = True
            if hasup and hasdown: break
        if not hasup: maxap.append(x)
        if not hasdown: mincnt += 1
        if not hasup and not hasdown: iso += 1
    return maxap, mincnt, iso

def full_stats_from_w(w):
    inv = invariants_from_apery(w)
    maxap, mincnt, iso = max_apery_data(w)
    m = inv['m']; c = inv['c']; L = inv['L']; p = inv['p_q']; n = inv['n']
    t = len(maxap)
    PF = sorted(x - m for x in maxap)
    def inS(x):
        return x >= 0 and w[x % m] <= x
    lam = [sum(1 for x in range(f + 1) if inS(x)) for f in PF]
    Lam = sum(lam)
    g = c - L
    sigma = t * L - Lam
    Theta = Lam - g
    # max L and top-run K
    maxL = max(x for x in range(c) if inS(x))
    K = (c - 1) - maxL
    inv2 = dict(inv)
    inv2.update(dict(t=t, PF=tuple(PF), lam=tuple(lam), Lam=Lam, g=g,
                     sigma=sigma, Theta=Theta, iso=iso,
                     mincnt=mincnt, K=K, maxL=maxL,
                     slack=inv['W0'] + p,
                     F=inv['W0'] + p,
                     Delta_Wilf=None))
    return inv2

def check_core_stats(inv, w):
    m, c, q, rho = inv['m'], inv['c'], inv['q'], inv['rho']
    L, n, e, p, dq = inv['L'], inv['n'], inv['e'], inv['p_q'], inv['d_q']
    alpha = inv['alpha']
    assert L == sum((q - i) * alpha[i] for i in range(q))
    assert dq == sum(alpha) == m - p
    assert inv['W0'] == n * L - q * dq + rho
    assert inv['W'] == e * L - c
    assert inv['W'] == inv['W0'] + p * (L - q)
    assert inv['mincnt'] == e - 1
    assert inv['t'] == len(inv['PF'])
    assert inv['t'] >= p + alpha[q]
    assert inv['iso'] >= p
    # type/PF identities
    assert inv['sigma'] == inv['t'] * L - inv['Lam']
    assert inv['Theta'] == inv['Lam'] - inv['g']
    assert inv['sigma'] >= 0 and inv['Theta'] >= 0
    assert inv['W0'] == (n - 1 - inv['t']) * L + q * p + inv['sigma'] + inv['Theta']
    assert inv['W0'] == (n - 1) * L - inv['g'] + q * p
    if inv['W0'] < 0:
        assert inv['t'] >= n
    if inv['t'] <= n - 1:
        assert inv['W0'] >= 0
    # target holds in every checked object
    assert inv['slack'] >= 0
    # simple type sufficient criterion
    if (inv['t'] - n + 1) * L <= (q + 1) * p + inv['t'] - inv['K']:
        assert inv['slack'] >= 0

def run_box_scan(name, mmin, mmax, K, expected_boxes, write_mode):
    binpath = os.path.join(HERE, 'box_scan')
    src = os.path.join(HERE, 'box_scan.cpp')
    subprocess.run(['g++', '-O3', '-std=c++17', src, '-o', binpath], check=True)
    out = subprocess.run([binpath, str(mmin), str(mmax), str(K)],
                         capture_output=True, text=True, check=True).stdout
    data = json.loads(out)
    if write_mode:
        expected_boxes[name] = data
    else:
        assert expected_boxes[name] == data, f'box output changed: {name}'
    return data

def fast_union_stats(gens, cond, need_full=True):
    """Invariants and type of <gens> union [cond,infty), exact."""
    m = gens[0]
    w0 = apery_from_gens(gens)
    w = [0] * m
    for r in range(1, m):
        tail = cond + ((r - cond) % m)
        w[r] = min(w0[r], tail)
    w = tuple(w)
    inv = invariants_from_apery(w)
    # PF = gaps f in [1,c-1] with f+g in S for every given generator g (and m).
    # The tail [cond,infty) is automatic for f>=1.
    def inS(x):
        return x >= 0 and w[x % m] <= x
    PF = []
    for f in range(1, inv['c']):
        if not inS(f) and all(inS(f + g) for g in gens):
            PF.append(f)
    inv2 = dict(inv)
    inv2['t'] = len(PF)
    inv2['PF'] = tuple(PF)
    inv2['slack'] = inv['W0'] + inv['p_q']
    # verify arithmetic identities without expensive sigma/Theta
    q, rho, L, n, e, p, dq = (inv['q'], inv['rho'], inv['L'], inv['n'],
                              inv['e'], inv['p_q'], inv['d_q'])
    assert L == sum((q - i) * inv['alpha'][i] for i in range(q))
    assert dq == sum(inv['alpha']) == m - p
    assert inv['W0'] == n * L - q * dq + rho
    assert inv['W'] == e * L - inv['c']
    assert inv['W'] == inv['W0'] + p * (L - q)
    assert inv['W0'] >= -p
    if need_full:
        assert inv2['t'] >= p + inv['alpha'][q]
    return inv2

def known_families():
    fams = [
        ([14,22,23], 56),
        ([16,25,26], 64),
        ([17,26,28], 68),
        ([17,27,28], 68),
        ([19,26,27], 90),
        ([60,91,94,98], 240),
        ([55,82,85,90,91], 219),
        ([58,84,91,95,96], 232),
        ([89,134,137,139,147,148], 356),
        ([86,159,161], 1203),
        ([183,265,266], 3275),
        ([903,1686,1741,1757], 18588),
        ([4677,5681,5682,5737,5747], 52794),
    ]
    out = {}
    for gens, cond in fams:
        inv = fast_union_stats(gens, cond, need_full=True)
        key = 'gens=' + ','.join(map(str, gens)) + f';c={cond}'
        out[key] = {k: inv[k] for k in ['m','c','q','rho','n','e','L','p_q','d_q','W0','W','t','slack']}
        assert inv['W0'] >= -inv['p_q']
    # Delgado even-depth families (p=4,6,...,20)
    for p in range(4, 21, 2):
        r = p // 2
        mu = p*p//4 + 2*p + 2
        gamma = p*(p+7)//2
        fs = fast_union_stats([mu, gamma, gamma+1], p*mu, need_full=True)
        key = f'Delgado_p={p}'
        out[key] = {k: fs[k] for k in ['m','c','q','rho','n','e','L','p_q','d_q','W0','W','t','slack']}
        assert fs['W0'] >= -fs['p_q']
    return out

def small_box_type_audit():
    cnt = dict(total=0, sym=0, pseudo=0, AS=0, eqtarget=0, eq_non2=0,
               sym_bad=0, pseudo_bad=0, AS_bad=0, negW0=0, type_criterion=0,
               iso_gt_pq=0)
    for m in range(2, 8):
        for ks in enumerate_kunz(m, 7):
            w = apery_from_kunz(ks)
            inv = full_stats_from_w(w)
            if inv['q'] < 2: continue
            check_core_stats(inv, w)
            cnt['total'] += 1
            t, c, F, g, L, p, n, e, W0 = (inv['t'], inv['c'], inv['c']-1,
                inv['g'], inv['L'], inv['p_q'], inv['n'], inv['e'], inv['W0'])
            if inv['iso'] > p: cnt['iso_gt_pq'] += 1
            if W0 < 0: cnt['negW0'] += 1
            if inv['slack'] == 0:
                cnt['eqtarget'] += 1
                if not (e == 2 and t == 1 and p == 0 and W0 == 0):
                    cnt['eq_non2'] += 1
            if (t - n + 1) * L <= (inv['q'] + 1) * p + t - inv['K']:
                cnt['type_criterion'] += 1
            if t == 1:
                cnt['sym'] += 1
                ok = (Fraction(W0) == Fraction((n-2)*c, 2) + inv['q']*p
                      and W0 >= 0 and (W0 == 0) == (e == 2))
                if not ok: cnt['sym_bad'] += 1
            if F % 2 == 0 and 2*g == F + 2:
                cnt['pseudo'] += 1
                ok = (t == 2 and Fraction(W0) == (n-2)*L - 1 + inv['q']*p and W0 > 0)
                if not ok: cnt['pseudo_bad'] += 1
            if 2*g == F + t:
                cnt['AS'] += 1
                ok = (Fraction(W0) == (n-2)*L + inv['q']*p - (t-1)
                      and W0 >= 0 and ((W0 == 0) == (e == 2)))
                if not ok: cnt['AS_bad'] += 1
    return cnt

def two_gen_family_check():
    cnt = 0
    for m in range(3, 21):
        for b in range(m+1, m+15):
            if math.gcd(m, b) != 1: continue
            w = apery_from_gens([m, b])
            inv = full_stats_from_w(w)
            if inv['q'] < 2: continue
            check_core_stats(inv, w)
            assert inv['e'] == 2 and inv['t'] == 1 and inv['p_q'] == 0
            assert inv['W0'] == 0 and inv['slack'] == 0
            cnt += 1
    return cnt

def main():
    write_mode = '--write' in sys.argv
    cert_path = os.path.join(HERE, 'certificate.json')
    if write_mode:
        cert = {'arithmetic': 'exact Python/C++ integers only',
                'boxes': {}, 'small_box_type_audit': {}, 'known_families': {},
                'two_gen_count': 0}
    else:
        cert = json.load(open(cert_path))

    boxes = {}
    d1 = run_box_scan('box_m12_k6', 2, 12, 6, cert['boxes'], write_mode)
    d2 = run_box_scan('box_m14_k4', 11, 14, 4, cert['boxes'], write_mode)
    boxes['box_m12_k6'] = d1; boxes['box_m14_k4'] = d2
    for d in (d1, d2):
        assert d['identity_failures'] == 0
        assert d['violations'] == 0
        assert d['min_slack'] >= 0
        # all equality witnesses in these boxes are two-generated
        for r in d['equality_witnesses']:
            assert r['slack'] == 0 and r['e'] == 2 and r['t'] == 1 and r['p_q'] == 0 and r['W0'] == 0
        assert len(d['equality_witnesses']) == d['equality_total']
    assert d1['valid_vectors'] == 23126155 and d1['q_ge_2'] == 23126144
    assert d1['min_slack'] == 0 and d1['equality_total'] == 13
    assert d1['min_slack_e_ge_3'] == 1 and d1['min_slack_pq_positive'] == 1
    assert d2['valid_vectors'] == 8231863 and d2['q_ge_2'] == 8231859
    assert d2['min_slack'] == 3 and d2['equality_total'] == 0

    sb = small_box_type_audit()
    if write_mode: cert['small_box_type_audit'] = sb
    else: assert cert['small_box_type_audit'] == sb
    assert sb['sym_bad'] == 0 and sb['pseudo_bad'] == 0 and sb['AS_bad'] == 0
    assert sb['eq_non2'] == 0 and sb['negW0'] == 0

    kf = known_families()
    if write_mode: cert['known_families'] = kf
    else: assert cert['known_families'] == kf

    tg = two_gen_family_check()
    if write_mode: cert['two_gen_count'] = tg
    else: assert cert['two_gen_count'] == tg

    if write_mode:
        json.dump(cert, open(cert_path, 'w'), indent=1, sort_keys=True)
    print('ALL EXACT CHECKS PASSED')
    print(f"  box m<=12, k_i<=6: valid={d1['valid_vectors']}, q>=2={d1['q_ge_2']}, min_slack={d1['min_slack']}, equalities={d1['equality_total']} (all two-generated)")
    print(f"  box m=11..14, k_i<=4: valid={d2['valid_vectors']}, q>=2={d2['q_ge_2']}, min_slack={d2['min_slack']}, equalities={d2['equality_total']}")
    print(f"  small type/poset box m<=7,k<=7: {sb}")
    print(f"  known negative-W0 and Delgado families: {len(kf)} checked; two-generated equality cases: {tg}")

if __name__ == '__main__':
    main()
