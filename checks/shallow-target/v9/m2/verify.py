#!/usr/bin/env python3
"""
Exact verifier for diagonal direction d4 (swarm smxyums1w, member m2).

Checks, with exact Python integers only (no floating point):
  * the high-residue kappa=-1 interval lemma |R_-| <= rho for all 2<=m<=40, 0<=rho<=m-2;
  * the global T=0 theorem (W0>=0 whenever T=0) on all valid Kunz semigroups of genus<=20;
  * the refined witness-degree identity and x_min<=rho on the same enumeration;
  * the diagonal normal form, delta=1 theorem, delta<=n/3 corollary and all
    target-(T) checks in the open diagonal region q>=4,u>=4,q<=2u+1,n<s;
  * identities and cross-checks on all rows.
Writes certificate.json and prints ALL CHECKS PASSED.
"""
import json, hashlib, sys, time
from collections import Counter

GENUS_BOUND = 22

def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest

def valid_kunz(k, m):
    # k[0] unused; k[1..m-1] >= 1
    for r in range(1, m):
        kr = k[r]
        for i in range(1, r + 1):
            j = r - i
            if j == 0:
                continue
            carry = 1 if i + j >= m else 0
            if kr > k[i] + k[j] + carry:
                return False
    # repeated pairs r=i+j-(m?); the loop above covers only i,j twice? safer full check below for small m in audit
    return True

def valid_kunz_full(k, m):
    for r in range(1, m):
        kr = k[r]
        for i in range(1, m):
            j = r - i
            if j < 0:
                j += m
            if j == 0:
                continue
            carry = 1 if i + j >= m else 0
            if kr > k[i] + k[j] + carry:
                return False
    return True

def analyze_kunz(m, k):
    """Exact invariants from a valid Kunz vector k[0..m-1]."""
    kf = list(k)
    assert len(kf) == m and kf[0] == 0
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * kf[r]
    maxw = max(w)
    c = maxw - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho <= m - 2
    # deficits
    d = [0] * m
    r0 = m - 1 - rho
    for r in range(1, m):
        b = q if r <= r0 else q - 1
        d[r] = b - kf[r]
        assert d[r] >= 0
        assert d[r] == q - ((w[r] + rho) // m)
    Delta = sum(d[1:])
    # decomposability and witness kappa values
    dec = [False] * m
    any_minus = [False] * m
    all_minus = [True] * m
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            if s > maxw:
                continue
            r = s % m
            if r == 0 or w[r] != s:
                continue
            dec[r] = True
            sigma = 1 if i + j >= m else 0
            si = 1 if i > r0 else 0
            sj = 1 if j > r0 else 0
            sr = 1 if r > r0 else 0
            kap = sigma - si - sj + sr
            # exact equivalence with d-relation
            assert d[r] == d[i] + d[j] - q - kap
            assert kap in (-1, 0, 1)
            if kap == -1:
                any_minus[r] = True
            else:
                all_minus[r] = False
    # for targets with no witness, all_minus stays True; fix
    x_min = 0
    s = 0
    T = 0
    alpha = 0
    for r in range(1, m):
        if dec[r]:
            s += 1
            if d[r] > 0:
                T += 1
            else:
                alpha += 1
            if all_minus[r] and any_minus[r]:
                x_min += 1
    h = sum(1 for r in range(1, m) if d[r] > 0)
    n = 1 + h - T
    pq = sum(1 for r in range(1, m) if d[r] == 0 and not dec[r])
    e = 1 + sum(1 for r in range(1, m) if not dec[r])
    ell = q + Delta
    W0 = n * Delta - q * s + rho
    W = e * ell - c
    # exact identities
    assert e == n + pq
    assert s == T + alpha
    assert m == 1 + h + pq + alpha
    assert s == m - e
    assert W == e * Delta - q * s + rho
    assert W == W0 + pq * Delta
    assert W0 == n * ell - q * (m - pq) + rho
    assert W0 == n * Delta - q * s + rho
    # refined witness-degree identity with x=x_min:
    # sum deg_i y_i = s(q-2)+V_T+K >= s(q-2)+V_T - x_min and <=(h+1)D
    D = Delta - h
    V_T = sum(d[r] for r in range(1, m) if dec[r] and d[r] > 0)
    assert s * (q - 2) + V_T - x_min <= (h + 1) * D
    assert x_min <= rho
    return dict(m=m, k=tuple(kf[1:]), q=q, rho=rho, c=c, ell=ell, e=e, s=s,
                n=n, pq=pq, T=T, alpha=alpha, h=h, D=D, Delta=Delta,
                W0=W0, W=W, x_min=x_min, V_T=V_T)

def interval_lemma_check(mmax=40):
    rows = 0
    worst = 0
    for m in range(2, mmax + 1):
        for rho in range(0, m - 1):
            r0 = m - 1 - rho
            Rminus = set()
            for i in range(r0 + 1, m):
                for j in range(i, m):
                    sigma = 1 if i + j >= m else 0
                    r = (i + j) % m
                    if r == 0:
                        continue
                    sr = 1 if r > r0 else 0
                    kap = sigma - 1 - 1 + sr
                    if kap == -1:
                        Rminus.add(r)
            assert len(Rminus) <= rho, (m, rho, sorted(Rminus))
            rows += 1
            worst = max(worst, len(Rminus))
    return dict(m_max=mmax, rows=rows, max_Rminus=worst)

def memory_audit_small():
    """Cross-check invariants against membership/minimal generators on genus<=10."""
    cnt = 0
    for g in range(2, 11):
        for m in range(2, g + 2):
            for comp in compositions(g, m - 1):
                k = [0] + list(comp)
                if not valid_kunz_full(k, m):
                    continue
                rec = analyze_kunz(m, k)
                # membership from Apery
                w = [0] + [r + m * k[r] for r in range(1, m)]
                maxw = max(w)
                def inS(x):
                    if x < 0: return False
                    if x == 0: return True
                    r = x % m
                    if r == 0: return x >= m
                    return x >= w[r]
                S = [x for x in range(maxw + 1) if inS(x)]
                Sset = set(S)
                P = [x for x in S if x > 0 and not any((x - y) in Sset for y in S if 0 < y < x)]
                e = len(P)
                c = rec['c']
                ell = sum(1 for x in range(c) if inS(x))
                n = sum(1 for x in P if x < c)
                pq = sum(1 for x in P if x >= c)
                W = e * ell - c
                W0 = n * ell - rec['q'] * (m - pq) + rec['rho']
                if rec['q'] >= 2:
                    assert (e, ell, n, pq, W, W0) == (rec['e'], rec['ell'], rec['n'], rec['pq'], rec['W'], rec['W0'])
                cnt += 1
    return dict(genus_max=10, rows=cnt)


def profile_obstruction_check():
    """Exact check of the (m,q,d-multiset)=(9,4,(3,2,2)) obstruction profile."""
    from itertools import combinations
    m, q = 9, 4
    cnt = 0
    max_alpha = -1
    max_T = -1
    min_sigma = None
    found_pair = False
    for a in range(1, m):
        for b, c in combinations([r for r in range(1, m) if r != a], 2):
            for rho_assumed in range(0, m - 1):
                r0 = m - 1 - rho_assumed
                k = [0] * m
                ok = True
                for r in range(1, m):
                    b_r = q if r <= r0 else q - 1
                    d_r = 3 if r == a else (2 if r in (b, c) else 0)
                    k[r] = b_r - d_r
                    if k[r] < 1:
                        ok = False
                        break
                if not ok or not valid_kunz_full(k, m):
                    continue
                rec = analyze_kunz(m, k)
                if rec['q'] != q or rec['rho'] != rho_assumed:
                    continue
                cnt += 1
                max_alpha = max(max_alpha, rec['alpha'])
                max_T = max(max_T, rec['T'])
                sigma = rec['W0'] + rec['pq']
                if min_sigma is None or sigma < min_sigma:
                    min_sigma = sigma
                if rec['T'] == 1 and rec['alpha'] == 5:
                    found_pair = True
    assert cnt == 19 and max_alpha <= 3 and max_T <= 1 and min_sigma >= 17 and not found_pair, (
        cnt, max_alpha, max_T, min_sigma, found_pair)
    return dict(m=m, q=q, d_multiset=[3, 2, 2], valid_vectors=cnt,
                max_alpha=max_alpha, max_T=max_T, min_sigma=min_sigma,
                realizes_profile_pair=found_pair)

def main():
    t0 = time.time()
    cert = {}
    print("[0/3] (9,4,(3,2,2)) profile obstruction ...", flush=True)
    cert["profile_obstruction"] = profile_obstruction_check()
    print("     ", cert["profile_obstruction"], flush=True)

    print("[1/3] high-residue kappa=-1 interval lemma ...", flush=True)
    cert['interval_lemma'] = interval_lemma_check(40)
    print("     ", cert['interval_lemma'], flush=True)

    print("[2/3] membership cross-check genus<=10 ...", flush=True)
    cert['membership_cross_check'] = memory_audit_small()
    print("     ", cert['membership_cross_check'], flush=True)

    print("[3/3] exhaustive valid Kunz vectors genus<=%d ..." % GENUS_BOUND, flush=True)
    total = 0
    T0_rows = 0
    T0_min_W0 = None
    T0_eq = 0
    max_xmin = 0
    diag_rows = []
    diag_viol = 0
    qdist = Counter()
    udist = Counter()
    delta_dist = Counter()
    min_sigma_diag = None
    min_W0_diag = None
    for g in range(2, GENUS_BOUND + 1):
        for m in range(2, g + 2):
            for comp in compositions(g, m - 1):
                k = [0] + list(comp)
                if not valid_kunz_full(k, m):
                    continue
                rec = analyze_kunz(m, k)
                total += 1
                if rec['q'] < 2:
                    continue
                max_xmin = max(max_xmin, rec['x_min'])
                if rec['T'] == 0:
                    T0_rows += 1
                    if T0_min_W0 is None or rec['W0'] < T0_min_W0:
                        T0_min_W0 = rec['W0']
                    if rec['W0'] == 0:
                        T0_eq += 1
                    assert rec['W0'] >= 0, rec
                # general lower bound W0+pq >= pq - T(Delta-1)
                assert rec['W0'] + rec['pq'] >= rec['pq'] - rec['T'] * (rec['Delta'] - 1), rec
                # open diagonal region q>=4,u>=4,q<=2u+1, n>=3,s>=2,n<s
                if rec['q'] < 4 or rec['n'] < 3 or rec['s'] < 2 or rec['n'] >= rec['s']:
                    continue
                u = rec['Delta'] - rec['q'] + 1
                if u < 4 or rec['q'] > 2 * u + 1:
                    continue
                sigma = rec['W0'] + rec['pq']
                if sigma < 0:
                    diag_viol += 1
                delta = rec['s'] - rec['n']
                # diagonal normal form
                assert sigma == rec['n'] * (u - 1) - rec['q'] * delta + rec['rho'] + rec['pq']
                # delta=1 theorem
                if delta == 1:
                    assert rec['n'] * (u - 1) >= rec['q']
                    if sigma == 0:
                        assert (rec['n'], u, rec['q'], rec['rho'], rec['pq']) == (3, 4, 9, 0, 0)
                # general threshold q*delta <= n(u-1) corollary
                if rec['q'] * delta <= rec['n'] * (u - 1):
                    assert sigma >= 0
                # delta <= n/3 corollary
                if 3 * delta <= rec['n']:
                    assert sigma >= 0
                # pq >= T(Delta-1) corollary
                if rec['pq'] >= rec['T'] * (rec['Delta'] - 1):
                    assert sigma >= 0
                diag_rows.append((sigma, rec['q'], u, m := rec['m'], rec['rho'], rec['n'], rec['s'], rec['pq'], rec['T'], rec['alpha'], rec['h'], delta))
                qdist[rec['q']] += 1
                udist[u] += 1
                delta_dist[delta] += 1
                if min_sigma_diag is None or sigma < min_sigma_diag:
                    min_sigma_diag = sigma
                if min_W0_diag is None or rec['W0'] < min_W0_diag:
                    min_W0_diag = rec['W0']
    cert['exact_enumeration'] = dict(
        genus_bound=GENUS_BOUND,
        semigroups_total=total,
        T0_rows=T0_rows,
        T0_min_W0=T0_min_W0,
        T0_W0_eq_rows=T0_eq,
        max_x_min=max_xmin,
        diagonal_open_rows=len(diag_rows),
        diagonal_open_target_violations=diag_viol,
        diagonal_min_sigma=min_sigma_diag,
        diagonal_min_W0=min_W0_diag,
        diagonal_delta_dist={str(k): v for k, v in sorted(delta_dist.items())},
        diagonal_q_dist={str(k): v for k, v in sorted(qdist.items())},
        diagonal_u_dist={str(k): v for k, v in sorted(udist.items())},
    )
    print("     ", cert['exact_enumeration'], flush=True)
    assert diag_viol == 0
    assert T0_min_W0 >= 0

    # hash canonical certificate
    payload = json.dumps(cert, sort_keys=True, separators=(',', ':')).encode()
    cert['sha256'] = hashlib.sha256(payload).hexdigest()
    with open('certificate.json', 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("elapsed_seconds", int(time.time() - t0))
    print("ALL CHECKS PASSED")
    return 0

if __name__ == '__main__':
    sys.exit(main())
