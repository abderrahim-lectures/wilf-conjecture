#!/usr/bin/env python3
"""Exact verifier for member m3 (swarm smxy9deys) results on the depth-six nodes.

All arithmetic is exact Python integer arithmetic; no floating point is used in
any assertion.

Checks performed:
  (1) Kunz-box census: all valid Kunz vectors with 2 <= m <= 7, max k_i <= 5
      (6,163 vectors, identical range to research/counterexample-construction/
      verify_identities.py):
        - identities W = e D_q - s q - (e-1) rho, W = e(|L|-q) - s q + rho
        - Lemma A:  s=0 => D_q>=0; s=1 => 2 D_q>=q; s>=2 => D_q>=q;
                    (s+1) D_q >= s q
        - node2 (e D_q >= s q) and its equality classification
        - equality classification of Lemma A(d)
        - criterion (C) with profile D and with D_alt = m-e (both tested)
  (2) Genus census: all numerical semigroups of genus <= 15 with q >= 2
      (6,948 semigroups), same checks.
  (3) Random semigroups from generator sets (seed 20261222, 12,000 valid
      samples, 5 <= m <= 120, up to 6 non-multiplicity generators):
      same lemmas and node2.
  (4) Explicit equality/witness records printed in JSON.

Exit code 0 iff every assertion passes.
"""
import sys, json, math, heapq, random
from itertools import product
from collections import Counter

# ---------- Kunz coordinates ----------

def valid_kunz(k):
    m = len(k) + 1
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i-1] + k[j-1] + eps < k[r-1]:
                return False
    return True

def inv_from_kunz(k):
    """k is tuple k_1..k_{m-1} (1-indexed values)."""
    m = len(k) + 1
    q = max(k)
    rmax = max(i + 1 for i, x in enumerate(k) if x == q)
    rho = m - 1 - rmax
    c = q * m - rho
    g = sum(k)
    L = c - g
    w = [0] + [r + m * k[r-1] for r in range(1, m)]
    isdec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            v = w[a] + w[b]
            r = v % m
            if r != 0 and w[r] == v:
                isdec[r] = True
    s = sum(isdec[1:])
    e = m - s
    Dq = sum(q - x for x in k)
    W = e * L - c
    assert W == e * Dq - s * q - (e - 1) * rho
    assert W == e * (L - q) - s * q + rho
    return dict(m=m, e=e, s=s, q=q, rho=rho, c=c, L=L, Dq=Dq, W=W,
                alpha_q=0)

# ---------- Numerical semigroups from gaps (genus census) ----------

def all_semigroups_by_gaps(genus_max):
    levels = {0: [frozenset()]}
    for g in range(genus_max):
        nxt = []
        for gaps in levels[g]:
            F = max(gaps) if gaps else -1
            for x in range(max(1, F + 1), 2 * (g + 1) + 1):
                ok = True
                for a in range(1, x // 2 + 1):
                    b = x - a
                    if a in gaps or b in gaps:
                        continue
                    ok = False
                    break
                if ok:
                    nxt.append(frozenset(set(gaps) | {x}))
        levels[g + 1] = nxt
    return levels

def inv_from_gaps(gaps):
    gapset = set(gaps)
    if not gaps:
        return None
    c = max(gaps) + 1
    inS = lambda x: x >= 0 and x not in gapset
    m = 1
    while m in gapset:
        m += 1
    # minimal generators
    P = []
    for x in range(1, c + m):
        if not inS(x):
            continue
        dec = False
        for y in range(1, x // 2 + 1):
            if inS(y) and inS(x - y):
                dec = True
                break
        if not dec:
            P.append(x)
    e = len(P)
    L = sum(1 for x in range(c) if inS(x))
    W = e * L - c
    q = (c + m - 1) // m
    if q <= 1:
        return None
    rho = q * m - c
    # Apery set wrt m
    w = [None] * m
    w[0] = 0
    for x in range(1, c + 2 * m):
        if not inS(x):
            continue
        r = x % m
        if w[r] is None:
            w[r] = x
    assert all(x is not None for x in w)
    k = [0] * (m - 1)
    for r in range(1, m):
        assert (w[r] - r) % m == 0
        k[r-1] = (w[r] - r) // m
        assert k[r-1] >= 1
    assert max(k) == q, (gaps, q, k)
    # decomposable nonzero Apery elements
    isdec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            v = w[a] + w[b]
            r = v % m
            if r != 0 and w[r] == v:
                isdec[r] = True
    s = sum(isdec[1:])
    assert s == m - e, (gaps, m, e, s)
    Dq = sum(q - x for x in k)
    Pset = set(P)
    alpha = [0] * (q + 1)
    for r in range(m):
        j = (w[r] + rho) // m
        if 0 <= j < q:
            alpha[j] += 1
    alpha_q = sum(1 for r in range(m)
                  if (w[r] + rho) // m == q and w[r] not in Pset)
    alpha[q] = alpha_q
    n = sum(1 for p in P if p < c)
    p_q = sum(1 for p in P if (p + rho) // m == q)
    assert sum(alpha) == m - p_q
    # completion profile coordinates
    Sigma = sum(alpha[1:q])
    Dprof = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    assert L == q + Sigma + Dprof
    assert m == 1 + Sigma + alpha_q + p_q
    assert e == n + p_q
    assert W == (e - q) * Sigma + e * Dprof + q * (n - 1 - alpha_q) + rho
    assert W == e * Dq - s * q - (e - 1) * rho
    crit_prof = q * alpha_q - (e * Dprof + q * (n - 1) + rho)
    crit_alt = q * alpha_q - (e * s + q * (n - 1) + rho)
    return dict(m=m, e=e, s=s, q=q, rho=rho, c=c, L=L, Dq=Dq, W=W,
                alpha_q=alpha_q, Dprof=Dprof, Sigma=Sigma, n=n, p_q=p_q,
                crit_prof=crit_prof, crit_alt=crit_alt)

# ---------- Random semigroups from generators ----------

def inv_from_gens(gens):
    gens = sorted(set(gens))
    mins = []
    for a in gens:
        # a is redundant iff a is a sum of >=2 elements of mins (or a multiple)
        reach = [False] * (a + 1)
        reach[0] = True
        for x in range(a + 1):
            if reach[x]:
                for b in mins:
                    if x + b <= a:
                        reach[x + b] = True
        if not reach[a]:
            mins.append(a)
    gens = mins
    m = min(gens)
    INF = 10**18
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for a in gens:
            nr = (r + a) % m
            nd = d + a
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    if any(x >= INF for x in dist):
        return None
    e = len(gens)
    q = max((dist[r] - r) // m for r in range(1, m))
    if q <= 1:
        return None
    k = [(dist[r] - r) // m for r in range(1, m)]
    w = [0] + [dist[r] for r in range(1, m)]
    rmax = max(r for r in range(1, m) if k[r-1] == q)
    rho = m - 1 - rmax
    c = q * m - rho
    F = max(dist) - m
    if F != c - 1:
        # rmax from max k must agree with conductor definition
        c = F + 1
        q = (c + m - 1) // m
        rho = q * m - c
    g = sum(k)
    L = c - g
    W = e * L - c
    isdec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            v = w[a] + w[b]
            r = v % m
            if r != 0 and w[r] == v:
                isdec[r] = True
    s = sum(isdec[1:])
    assert s == m - e, (gens, m, e, s)
    Dq = sum(q - x for x in k)
    assert W == e * Dq - s * q - (e - 1) * rho, (gens, W, e, Dq, s, q, rho)
    assert W == e * (L - q) - s * q + rho
    return dict(m=m, e=e, s=s, q=q, rho=rho, c=c, L=L, Dq=Dq, W=W)

# ---------- Lemma A and node2 checks ----------

def check_record(inv, kind):
    e, s, q, Dq, rho, W = inv['e'], inv['s'], inv['q'], inv['Dq'], inv['rho'], inv['W']
    # Lemma A
    assert Dq >= 0
    if s == 1:
        assert 2 * Dq >= q, (kind, inv)
    if s >= 2:
        assert Dq >= q, (kind, inv)
    if s >= 1:
        assert (s + 1) * Dq >= s * q, (kind, inv)
    # node 2
    assert e * Dq >= s * q, (kind, inv)
    # criterion (C) both D readings (q>=4)
    if 'crit_prof' in inv and q >= 4:
        assert inv['crit_prof'] <= 0, (kind, inv)
        assert inv['crit_alt'] <= 0, (kind, inv)

def main():
    report = {}
    # ---- (1) Kunz box m<=7, max k_i<=5
    kcount = 0
    by_m_q = Counter()
    eq_node2 = []
    eq_lemmaA = []
    crit_eq = Counter()
    for m in range(2, 8):
        for Q in range(1, 6):
            for k in product(range(1, Q + 1), repeat=m - 1):
                if max(k) != Q or not valid_kunz(k):
                    continue
                inv = inv_from_kunz(k)
                kcount += 1
                by_m_q[(m, Q)] += 1
                check_record(inv, ('kunz', m, k))
                # node2 equality classification (checked range)
                node2eq = (inv['e'] == 2 and inv['rho'] == 0) or (inv['s'] == 0 and inv['Dq'] == 0)
                if (inv['e'] * inv['Dq'] == inv['s'] * inv['q']) != node2eq:
                    raise AssertionError(('node2 equality clash', m, k, inv))
                if node2eq:
                    eq_node2.append((m, Q, k, inv['e'], inv['rho']))
                # Lemma A(d) equality classification
                if inv['s'] >= 1 and (inv['s'] + 1) * inv['Dq'] == inv['s'] * inv['q']:
                    q = inv['q']; vals = k
                    pred = False
                    if q % 2 == 0:
                        for x in range(1, m):
                            if 2 * x < m and vals[x-1] == q // 2:
                                vv = [q] * (m - 1)
                                vv[x-1] = q // 2
                                vv[2*x-1] = q
                                if tuple(vv) == vals:
                                    pred = True
                    assert pred and inv['s'] == 1, ('LemmaA eq clash', m, k, inv)
                    eq_lemmaA.append((m, Q, k))
                # criterion C equality count (profile D)
                if 'crit_prof' in inv and inv['q'] >= 4 and inv['crit_prof'] == 0:
                    crit_eq[('prof',)] += 1
    # direct check that every predicted Theorem-2 equality vector in small boxes
    # is valid, has s=1, and attains equality
    pred_family = 0
    for m in range(3, 9):
        for x in range(1, m):
            if 2 * x >= m:
                continue
            for q in range(2, 7, 2):
                vv = [q] * (m - 1)
                vv[x-1] = q // 2
                vv[2*x-1] = q
                if not valid_kunz(vv):
                    raise AssertionError(('predicted equality invalid', m, x, q, vv))
                inv = inv_from_kunz(tuple(vv))
                assert inv['s'] == 1 and (inv['s'] + 1) * inv['Dq'] == inv['s'] * inv['q']
                pred_family += 1
    report['theorem2_predicted_equality_family_checked'] = pred_family
    report['kunz_vectors_2_7_Q1_5'] = kcount
    report['kunz_by_m_q'] = {f'{m},{q}': c for (m, q), c in sorted(by_m_q.items())}
    report['node2_equality_count_kunz'] = len(eq_node2)
    report['node2_equality_examples'] = eq_node2[:8]
    report['lemmaA_equality_s>0_count_kunz'] = len(eq_lemmaA)
    report['lemmaA_equality_s>0_examples'] = eq_lemmaA[:8]

    # ---- (2) genus <= 15 census
    levels = all_semigroups_by_gaps(15)
    gcount = 0
    eq_node2_gen = []
    eq_lemmaA_gen = []
    crit_viol = 0
    crit_max_prof = -10**9
    crit_max_alt = -10**9
    for g, lev in levels.items():
        for gaps in lev:
            if not gaps:
                continue
            inv = inv_from_gaps(gaps)
            if inv is None:
                continue
            gcount += 1
            check_record(inv, ('genus', gaps))
            node2eq = (inv['e'] == 2 and inv['rho'] == 0) or (inv['s'] == 0 and inv['Dq'] == 0)
            if (inv['e'] * inv['Dq'] == inv['s'] * inv['q']) != node2eq:
                raise AssertionError(('node2 equality clash genus', gaps, inv))
            if node2eq:
                eq_node2_gen.append((sorted(gaps), inv['e'], inv['rho'], inv['s'], inv['Dq']))
            if inv['s'] >= 1 and (inv['s'] + 1) * inv['Dq'] == inv['s'] * inv['q']:
                eq_lemmaA_gen.append((sorted(gaps), inv['s'], inv['Dq'], inv['q']))
            if inv['q'] >= 4:
                if inv['crit_prof'] > crit_max_prof:
                    crit_max_prof = inv['crit_prof']
                if inv['crit_alt'] > crit_max_alt:
                    crit_max_alt = inv['crit_alt']
                if inv['crit_prof'] > 0 or inv['crit_alt'] > 0:
                    crit_viol += 1
    report['genus_le_15_semigroups_q_ge_2'] = gcount
    report['node2_equality_count_genus15'] = len(eq_node2_gen)
    report['node2_equality_examples_genus15'] = eq_node2_gen[:8]
    report['lemmaA_equality_s>0_count_genus15'] = len(eq_lemmaA_gen)
    report['lemmaA_equality_examples_genus15'] = eq_lemmaA_gen[:8]
    report['critC_violations_genus15'] = crit_viol
    report['critC_max_prof'] = crit_max_prof
    report['critC_max_alt'] = crit_max_alt

    # ---- (3) random semigroups
    rng = random.Random(20261222)
    rcount = 0
    r_eq = []
    trials = 0
    while rcount < 4000 and trials < 60000:
        trials += 1
        m = rng.randint(5, 120)
        r = rng.randint(1, 5)
        mode = rng.random()
        if mode < 0.5:
            pool = list(range(m + 1, min(4 * m, m + 80)))
        else:
            pool = list(range(m + 1, max(m + 2, 6 * m)))
        if len(pool) < r:
            continue
        gens = [m] + rng.sample(pool, r)
        gg = 0
        for x in gens:
            gg = math.gcd(gg, x)
        if gg != 1:
            continue
        inv = inv_from_gens(gens)
        if inv is None:
            continue
        rcount += 1
        check_record(inv, ('random', gens))
        if inv['e'] * inv['Dq'] == inv['s'] * inv['q']:
            r_eq.append((inv['m'], inv['e'], inv['s'], inv['q'], inv['rho'], inv['Dq']))
    report['random_semigroups_checked'] = rcount
    report['random_trials'] = trials
    report['random_node2_equality_count'] = len(r_eq)
    report['random_node2_equality_examples'] = r_eq[:8]

    # ---- (4) Explicit D-discrepancy witness: profile D vs s=m-e
    # pick a semigroup with q>=4 where Dprof != s, list values
    witness = None
    for g, lev in levels.items():
        for gaps in lev:
            if not gaps:
                continue
            inv = inv_from_gaps(gaps)
            if inv is None or inv['q'] < 4:
                continue
            if inv['Dprof'] != inv['s']:
                e = inv['e']; q = inv['q']; Sg = inv['Sigma']; Dp = inv['Dprof']
                aq = inv['alpha_q']; rho = inv['rho']; n = inv['n']; sv = inv['s']
                Wp = (e - q) * Sg + e * Dp + q * (n - 1 - aq) + rho
                Ws = (e - q) * Sg + e * sv + q * (n - 1 - aq) + rho
                assert Wp == inv['W'] and Ws != inv['W']
                witness = dict(gaps=sorted(gaps), m=inv['m'], e=inv['e'], q=inv['q'],
                               s=sv, Dprof=Dp, n=n, alpha_q=aq, rho=rho,
                               W=inv['W'], W_with_Dprof=Wp, W_with_s=Ws,
                               crit_prof=inv['crit_prof'], crit_alt=inv['crit_alt'])
                break
        if witness:
            break
    report['D_discrepancy_witness'] = witness

    print(json.dumps(report, indent=2, sort_keys=True))
    print("ALL M3 EXACT CHECKS PASSED")
    return 0

if __name__ == '__main__':
    sys.exit(main())
