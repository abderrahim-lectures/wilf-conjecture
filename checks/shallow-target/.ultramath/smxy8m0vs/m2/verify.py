#!/usr/bin/env python3
"""Exact verifier for structural transformations of the target W0(S) >= -p_q(S).

All arithmetic is Python integer arithmetic.  Run from the repository root:
    python3 .ultramath/smxy8m0vs/m2/verify.py
The script recomputes all data and compares with certificate.json next to it.
Pass --write to regenerate certificate.json.
"""
import sys
import json
import heapq
from pathlib import Path

INF = 10**100


def apery_from_gens(gens):
    """Apéry set Ap(<gens>, m), where m=min(gens); gcd(gens)=1."""
    gens = sorted(set(int(g) for g in gens))
    m = gens[0]
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nd = d + g
            nr = (r + g) % m
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(x < INF for x in dist)
    return m, dist


def apery_from_gens_floor(gens, floor):
    """Apéry set of <gens> union [floor, infinity), assuming floor is the conductor."""
    gens = sorted(set(int(g) for g in gens))
    m = gens[0]
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r] or d >= floor:
            continue
        for g in gens:
            nd = d + g
            nr = (r + g) % m
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    A = []
    for r in range(m):
        fl = floor + ((r - floor) % m)
        A.append(dist[r] if dist[r] < floor else fl)
    assert max(A) - m + 1 == floor, (max(A) - m + 1, floor)
    return m, A


def minimal_gens(A):
    """Minimal generators from an Apéry list A[0..m-1]."""
    m = len(A)
    P = [m]
    X = sorted(x for x in A if x > 0)
    Xset = set(X)
    for x in X:
        # x is decomposable iff x = y + z with y,z in Ap(S,m)\{0}.
        decomposable = False
        for y in X:
            if y >= x:
                break
            if (x - y) in Xset:
                decomposable = True
                break
        if not decomposable:
            P.append(x)
    return sorted(set(P))


def inv(A):
    """Exact project invariants from A=Ap(S,m).  Valid for q>=2 (and q=1 where noted)."""
    m = len(A)
    assert m >= 2 and A[0] == 0
    for r, x in enumerate(A):
        assert x % m == r, (r, x, m)
    P = minimal_gens(A)
    Pset = set(P)
    e = len(P)
    c = max(A) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    # |L| = |S cap [0,c)|
    l = 0
    for w in A:
        if w < c:
            l += 1 + (c - 1 - w) // m
    n = sum(1 for p in P if p < c)
    ptop = e - n
    # level counts of primitive generators and Apéry elements
    plev = [0] * (q + 2)
    for p in P:
        j = (p + rho) // m
        if 0 <= j < len(plev):
            plev[j] += 1
    X = sorted(x for x in A if x > 0)
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for x in X:
        j = (x + rho) // m
        if 1 <= j <= q - 1:
            alpha[j] += 1
        elif j == q and x not in Pset:
            alpha[q] += 1
    dq = sum(alpha)
    if q >= 2:
        assert dq == m - ptop, (A, dq, m - ptop)
        assert ptop == plev[q]
        assert l == sum((q - j) * alpha[j] for j in range(q))
    W = e * l - c
    W0 = n * l - q * dq + rho
    if q >= 2:
        assert W == W0 + ptop * (l - q)
    F = W0 + ptop
    Delta = c - n * l
    if q >= 2:
        assert F == (q + 1) * ptop - Delta
    return dict(m=m, c=c, q=q, rho=rho, P=P, e=e, l=l, n=n, ptop=ptop,
                plev=plev, alpha=alpha, dq=dq, W=W, W0=W0, F=F,
                Delta=Delta, A=A)


def child_apery(A, x):
    m = len(A)
    B = list(A)
    r = x % m
    assert B[r] == x
    B[r] = x + m
    return B


def children_A(A):
    if len(A) == 1:
        return [[0, 3]]
    m = len(A)
    c = max(A) - m + 1
    P = minimal_gens(A)
    out = []
    for x in P:
        if x >= c:
            if x == m:
                # multiplicity-increasing spine: T_{m+1,1}
                out.append([0] + [m + 1 + r for r in range(1, m + 1)])
            else:
                out.append(child_apery(A, x))
    return out


def tree_edges(max_genus):
    """All semigroup-tree edges (parent A, child B, removed generator x, parent genus)."""
    res = []
    stack = [([0], 0)]
    seen = {tuple([0])}
    while stack:
        A, g = stack.pop()
        if g >= max_genus:
            continue
        if len(A) == 1:
            B = [0, 3]
            res.append((A, B, 1, g))
            if tuple(B) not in seen:
                seen.add(tuple(B))
                stack.append((B, g + 1))
            continue
        m = len(A)
        c = max(A) - m + 1
        P = minimal_gens(A)
        for x in P:
            if x >= c:
                if x == m:
                    B = [0] + [m + 1 + r for r in range(1, m + 1)]
                else:
                    B = child_apery(A, x)
                res.append((A, B, x, g))
                if tuple(B) not in seen:
                    seen.add(tuple(B))
                    stack.append((B, g + 1))
    return res


def truncate_at(A, Q):
    """U_Q = (S cap [0, Qm-rho)) union [Qm-rho, infinity); returns Apéry list."""
    m = len(A)
    c = max(A) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    cQ = Q * m - rho
    return [A[r] if A[r] < cQ else cQ + ((r - cQ) % m) for r in range(m)]


def shifted_apery(q, B, K=None, m=None):
    D = max(B)
    if K is None:
        K = max((q - 2) * D, D + 1) + 1
    if m is None:
        m = (q - 1) * (K + D) + 1
    rho = m - 2 * K
    c = (q - 1) * m + 2 * K
    assert rho >= 0 and c % m == (q * m - rho) % m
    gens = [m] + [m + K + b for b in B]
    mm, A = apery_from_gens_floor(gens, c)
    assert mm == m
    return A


def main():
    write = '--write' in sys.argv
    cert_path = Path(__file__).with_name('certificate.json')

    out = {}

    # --------------------------------------------------------------
    # 1. All semigroups up to genus 20; exact target check + edge law
    # --------------------------------------------------------------
    MAX_GENUS = 20
    edges = tree_edges(MAX_GENUS)
    cache = {}

    def get_info(A):
        key = tuple(A)
        if key not in cache:
            cache[key] = inv(A)
        return cache[key]

    nodes = {}
    for A, B, x, g in edges:
        nodes[tuple(A)] = g
        nodes[tuple(B)] = g + 1
    # add root
    nodes[tuple([0])] = 0

    min_F = None
    neg_F = []
    eq_F = []
    eq_F_pq_pos = []
    n_nodes_q2 = 0
    for key, g in nodes.items():
        A = list(key)
        if len(A) <= 1:
            continue
        z = get_info(A)
        if z['q'] < 2:
            continue
        n_nodes_q2 += 1
        Fv = z['F']
        if min_F is None or Fv < min_F:
            min_F = Fv
        if Fv < 0:
            neg_F.append((g, z['m'], z['c'], z['q'], z['ptop'], Fv))
        if Fv == 0:
            eq_F.append((g, z['m'], z['c'], z['q'], z['ptop'], z['W0']))
            if z['ptop'] > 0:
                eq_F_pq_pos.append((g, z['m'], z['c'], z['q'], z['ptop']))

    assert neg_F == [], neg_F

    edge_count = 0
    edge_q2 = 0
    min_dF = None
    max_dF = None
    edge_formula_fail = 0
    nonneg_term_fail = 0
    typeI_possible = 0
    typeII_possible = 0
    for A, B, x, g in edges:
        if len(A) <= 1 or len(B) <= 1:
            continue
        P = get_info(A)
        S = get_info(B)
        if x == P['m']:
            continue
        edge_count += 1
        q = P['q']
        if q < 2:
            continue
        edge_q2 += 1
        delta = x - P['c']
        kappa = sum(1 for y in P['P'] if P['c'] <= y < x)
        r = S['e'] - P['e'] + 1
        eps = S['q'] - q
        assert r in (0, 1) and eps in (0, 1)
        n = P['n']
        ell = P['l']
        pred = (delta * (n - 1) + kappa * (ell + delta - q - 1)
                + (q + 1) * (r - 1) - 1 + eps * S['ptop'])
        actual = S['F'] - P['F']
        if actual != pred:
            edge_formula_fail += 1
        assert actual == pred, (A, B, x, actual, pred)
        if min_dF is None or actual < min_dF:
            min_dF = actual
        if max_dF is None or actual > max_dF:
            max_dF = actual
        # every displayed term except (q+1)(r-1)-1 is nonnegative
        if not (delta * (n - 1) >= 0 and kappa * (ell + delta - q - 1) >= 0
                and eps * S['ptop'] >= 0):
            nonneg_term_fail += 1
        assert actual >= (q + 1) * (r - 1) - 1
        # Count implications for a minimal-genus counterexample S (F(S)<0<=F(P)).
        if S['F'] < 0 <= P['F']:
            if r == 1:
                typeI_possible += 1
            else:
                typeII_possible += 1

    assert edge_formula_fail == 0 and nonneg_term_fail == 0
    out['tree_box'] = {
        'max_genus': MAX_GENUS,
        'nodes_total': len(nodes),
        'nodes_q_ge_2': n_nodes_q2,
        'min_F_target': min_F,
        'negative_F_count': len(neg_F),
        'equality_F_count': len(eq_F),
        'equality_with_pq_positive_count': len(eq_F_pq_pos),
        'fixed_multiplicity_edges': edge_count,
        'fixed_multiplicity_edges_q_ge_2': edge_q2,
        'min_edge_delta_F': min_dF,
        'max_edge_delta_F': max_dF,
        'edge_formula_failures': edge_formula_fail,
        'edge_nonnegative_term_failures': nonneg_term_fail,
        'minimal_genus_counterexample_typeI_edges': typeI_possible,
        'minimal_genus_counterexample_typeII_edges': typeII_possible,
    }

    # --------------------------------------------------------------
    # 2. Conductor truncation law and multi-step U_Q formula
    # --------------------------------------------------------------
    trunc_count = 0
    trunc_fail = 0
    uQ_count = 0
    uQ_fail = 0
    for key, g in nodes.items():
        A = list(key)
        if len(A) <= 1:
            continue
        z = get_info(A)
        q = z['q']
        if q < 3:
            continue
        m = z['m']
        # one-step truncation T = U_{q-1}
        AT = truncate_at(A, q - 1)
        zT = inv(AT)
        assert zT['q'] == q - 1 and zT['m'] == m and zT['rho'] == z['rho']
        pprev = z['plev'][q - 1]
        aq = z['alpha'][q]
        H = m - z['ptop'] - aq
        pred = q * pprev + (q + 1) * aq + (1 - z['n']) * H - pprev * zT['l']
        if zT['F'] - z['F'] != pred:
            trunc_fail += 1
        assert zT['F'] - z['F'] == pred
        trunc_count += 1
        # multi-step U_Q for Q=2..q-1
        for Q in range(2, q):
            AU = truncate_at(A, Q)
            zU = inv(AU)
            assert zU['q'] == Q and zU['m'] == m and zU['rho'] == z['rho']
            nQ = sum(z['plev'][1:Q])
            BQ = sum((Q - i) * z['alpha'][i] for i in range(1, Q))
            LQ = Q + BQ
            Pstar = z['plev'][Q] + z['ptop'] + sum(z['alpha'][j] for j in range(Q + 1, q + 1))
            predF = (Q + 1) * Pstar - (Q * m - z['rho']) + nQ * LQ
            if zU['F'] != predF:
                uQ_fail += 1
            assert zU['F'] == predF, (Q, A, zU['F'], predF)
            uQ_count += 1
    assert trunc_fail == 0 and uQ_fail == 0
    out['truncation'] = {
        'one_step_checks': trunc_count,
        'one_step_failures': trunc_fail,
        'multi_step_UQ_checks': uQ_count,
        'multi_step_failures': uQ_fail,
    }

    # --------------------------------------------------------------
    # 3. Known negative-W0 and Bacher-type witnesses
    # --------------------------------------------------------------
    known = [
        ([14, 22, 23], 56),
        ([60, 91, 94, 98], 240),
        ([19, 26, 27], 90),
    ]
    known_rows = []
    for gens, floor in known:
        m, A = apery_from_gens_floor(gens, floor)
        z = inv(A)
        assert z['F'] >= 0
        known_rows.append({
            'gens': gens, 'conductor': floor, 'm': z['m'], 'c': z['c'],
            'q': z['q'], 'n': z['n'], 'p_q': z['ptop'], 'l': z['l'],
            'W0': z['W0'], 'W': z['W'], 'F': z['F'],
        })
    out['known_witnesses'] = known_rows

    # --------------------------------------------------------------
    # 4. |L|=q family: S = <m> union [c, infinity), c=qm-rho
    # --------------------------------------------------------------
    ord_count = 0
    for q in range(2, 11):
        for m in range(2, 21):
            for rho in range(0, m - 1):  # rho=m-1 impossible for a conductor q>=2
                c = q * m - rho
                gens = [m] + list(range(c, c + m))
                mm, A = apery_from_gens(gens)
                assert mm == m
                z = inv(A)
                assert z['q'] == q and z['c'] == c and z['l'] == q
                assert z['n'] == 1 and z['ptop'] == m - 1 and z['dq'] == 1
                assert z['W0'] == rho and z['W'] == rho
                assert z['F'] == m + rho - 1
                ord_count += 1
    out['ordinary_L_eq_q'] = {
        'cases': ord_count,
        'formula': 'W0=rho, p_q=m-1, F=m+rho-1 > 0, W=rho >= 0',
    }

    # --------------------------------------------------------------
    # 5. Shifted family: examples and exact proven-algebra checks
    # --------------------------------------------------------------
    shifted_count = 0
    shifted_minF = None
    shifted_rows = []
    for q in range(4, 9):
        for B in ([0], [0, 1], [0, 1, 3], [0, 1, 3, 9]):
            if max(B) == 0 and q != 4:
                pass
            A = shifted_apery(q, B)
            z = inv(A)
            assert z['F'] >= 0
            assert z['n'] == len(B) + 1
            if shifted_minF is None or z['F'] < shifted_minF:
                shifted_minF = z['F']
            shifted_rows.append([q, len(B) + 1, z['m'], z['l'], z['ptop'], z['F']])
            shifted_count += 1

    # Algebra for n=3 (|B|=2): exact polynomial identity for q=4..200
    n3_checks = 0
    for q in range(4, 201):
        dq = 1 + sum(r + 1 for r in range(1, q))  # 1 + sum_{r=1}^{q-1} (r+1)
        L = q + 2 * (q - 1) + sum((q - r - 1) * (r + 1) for r in range(2, q - 1))
        assert dq == q * (q + 1) // 2
        assert L == (q ** 3 - q + 18) // 6
        R = (q + 1) * dq - 3 * L
        assert R == q * q + q - 9
        # lower bound 2(m-K) >= 2(q^2-3q+3)D + 2(q-1), D>=1
        lb_D1 = 2 * (q * q - 3 * q + 3) + 2 * (q - 1)
        assert lb_D1 - R == q * q - 5 * q + 13
        assert q * q - 5 * q + 13 > 0
        n3_checks += 1

    # Algebra for n>=q+1, q>=5: coefficient dominance
    n_ge_q1_checks = 0
    for q in range(5, 201):
        assert q * q - 6 * q + 7 > 0
        assert q - 3 > 0
        n_ge_q1_checks += 1

    out['shifted_family'] = {
        'constructed_examples': shifted_count,
        'min_F_constructed_examples': shifted_minF,
        'n_eq_3_polynomial_checks_q4_to_200': n3_checks,
        'n_ge_q_plus_1_coefficient_checks_q5_to_200': n_ge_q1_checks,
        'sample_rows': shifted_rows,
    }

    # --------------------------------------------------------------
    # 6. Proper gluing sample check (p_q=0 and W0=W)
    # --------------------------------------------------------------
    # Small semigroups
    small = []
    for gens in ([3, 4, 5], [4, 5, 6, 7], [5, 6, 7, 8, 9], [4, 6, 7, 9]):
        mm, A = apery_from_gens(gens)
        small.append((gens, mm, A, inv(A)))
    gluing_count = 0
    gluing_bad = 0
    for i in range(len(small)):
        for j in range(len(small)):
            g1 = small[i][0]
            g2 = small[j][0]
            z1 = small[i][3]
            z2 = small[j][3]
            # choose k1 in S2, k2 in S1, coprime, >=2
            for k1 in g2[:4]:
                for k2 in g1[:4]:
                    import math
                    if k1 < 2 or k2 < 2 or math.gcd(k1, k2) != 1:
                        continue
                    if k1 not in g2 or k2 not in g1:
                        continue
                    gens = sorted(set([k1 * p for p in g1] + [k2 * p for p in g2]))
                    mm, A = apery_from_gens(gens)
                    z = inv(A)
                    gluing_count += 1
                    if not (z['ptop'] == 0 and z['W0'] == z['W']):
                        gluing_bad += 1
                    assert z['ptop'] == 0 and z['W0'] == z['W']
    assert gluing_bad == 0

    out['gluing_samples'] = {
        'count': gluing_count,
        'failures': gluing_bad,
        'checked': 'p_q=0 and W0=W for small proper gluings',
    }

    if write:
        cert_path.write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
        print('WROTE', cert_path.name)
    else:
        saved = json.loads(cert_path.read_text())
        if saved != out:
            print('CERTIFICATE MISMATCH')
            # show top-level differing keys
            for k in sorted(set(saved) | set(out)):
                if saved.get(k) != out.get(k):
                    print(' DIFF', k)
            sys.exit(1)

    print('ALL EXACT CHECKS PASSED')
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
