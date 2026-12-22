#!/usr/bin/env python3
"""
Independent exact audit (member m6, swarm smxym6ggh) of the two non-k5
small-q survivors at sparse layer t=27, q=41, and of the five-subset lemma
used to kill the four k=5 families.

All arithmetic is Python int / fractions.Fraction; no floating point.
No code is imported from the m7 package: the admissibility predicate is
re-derived from the Kunz equality condition and cross-checked against a
direct delta-bit existential definition and against actual Kunz vectors of
small numerical semigroups.
"""
from fractions import Fraction
from itertools import combinations
from collections import Counter
import json, sys, os

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# Deficit / Kunz arithmetic from scratch
# ---------------------------------------------------------------------------
def admissible_from_kunz(q, a, b, c):
    """Existence of delta bits (with delta_i=1 => d_i < q-1) and eps in {0,1}
    and a target residue r != 0 such that
        c = a + b - q + delta_a + delta_b - delta_c - eps.
    This is the value-level necessary condition for w_i+w_j=w_r with
    d_i=a, d_j=b, d_r=c, i,j,r in [1,m-1], r=(i+j) mod m."""
    if c < 0 or c > q - 1:
        return False
    for da in (0, 1):
        if a == q - 1 and da != 0:
            continue
        for db in (0, 1):
            if b == q - 1 and db != 0:
                continue
            for dc in (0, 1):
                if c == q - 1 and dc != 0:
                    continue
                for eps in (0, 1):
                    if a + b - c - q != eps + dc - da - db:
                        continue
                    # region feasibility of the delta bits:
                    # eps=0 and some source in H => target in H
                    if eps == 0 and da + db >= 1 and dc != 1:
                        continue
                    # eps=1 and not both sources in H => target in L
                    if eps == 1 and not (da == 1 and db == 1) and dc != 0:
                        continue
                    return True
    return False

def admissible_closed(q, a, b, c):
    """Closed form c in {s0-1,s0,s0+1}, with c=s0+1 excluded if a or b=q-1."""
    if c < 0 or c > q - 1:
        return False
    s0 = a + b - q
    if c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a == q - 1 or b == q - 1):
        return False
    return True

def kunz_equality_deficit(q, r_star, m, d):
    """For a Kunz-valid deficit vector d[1..m-1], enumerate all unordered
    residue pairs {i,j} with i,j in [1,m-1] (with repetition when i=j) such
    that w_i+w_j = w_r with r=(i+j)%m != 0; check that the deficit
    admissibility predicate accepts (d_i,d_j,d_r) and that r is the unique
    target residue.  Returns the set of decomposable residues."""
    # Kunz coordinates k_r = b_r - d_r
    def b(r): return q if r <= r_star else q - 1
    k = [0] + [b(r) - d[r] for r in range(1, m)]
    # Kunz validity
    for r in range(1, m):
        if k[r] < 1:
            return None
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[r]:
                return None
    D = set()
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps == k[r]:
                assert admissible_closed(q, d[i], d[j], d[r]), (q, m, d, i, j, r)
                assert admissible_from_kunz(q, d[i], d[j], d[r])
                D.add(r)
    return D

def validate_admissible_exhaustively():
    """Cross-check closed form vs direct Kunz existence on all small triples
    and on actual Kunz vectors (enumerated from the Kunz inequalities)."""
    n1 = 0
    for q in range(2, 18):
        for a in range(0, q):
            for b in range(a, q):
                for c in range(0, q):
                    x = admissible_closed(q, a, b, c)
                    y = admissible_from_kunz(q, a, b, c)
                    assert x == y, (q, a, b, c, x, y)
                    n1 += 1
    # Actual Kunz vectors: m=4..7, q=2..5, all rho (r*=m-1-rho), all valid
    # Kunz vectors with deficits in [0,q-1].
    nvec = 0
    ntot = 0
    for m in range(4, 8):
        for q in range(2, 6):
            for rho in range(0, m - 1):
                rstar = m - 1 - rho
                # enumerate d_r in [0,b_r], b_r=q or q-1, via recursion
                bs = [None] + [q if r <= rstar else q - 1 for r in range(1, m)]
                d = [0] * m
                def rec(r):
                    nonlocal nvec, ntot
                    if r == m:
                        # check Kunz validity quickly
                        k = [0] + [bs[i] - d[i] for i in range(1, m)]
                        ok = all(k[i] >= 1 for i in range(1, m))
                        if ok:
                            for i in range(1, m):
                                for j in range(i, m):
                                    rr = (i + j) % m
                                    if rr == 0:
                                        continue
                                    eps = 1 if i + j >= m else 0
                                    if k[i] + k[j] + eps < k[rr]:
                                        ok = False
                                        break
                                if not ok:
                                    break
                        if ok:
                            nvec += 1
                            # verify every decomposable target
                            for i in range(1, m):
                                for j in range(i, m):
                                    rr = (i + j) % m
                                    if rr == 0:
                                        continue
                                    eps = 1 if i + j >= m else 0
                                    if k[i] + k[j] + eps == k[rr]:
                                        assert admissible_closed(q, d[i], d[j], d[rr])
                                        assert admissible_from_kunz(q, d[i], d[j], d[rr])
                                        ntot += 1
                        return
                    for v in range(0, bs[r] + 1):
                        d[r] = v
                        rec(r + 1)
                rec(1)
    return n1, nvec, ntot

# ---------------------------------------------------------------------------
# Value-level pair counts (independent implementation)
# ---------------------------------------------------------------------------
def analyse_partition(q, A, mu):
    """A = tuple of A_i (deficits q-A_i), mu = tuple of small positive deficits.
    Returns dict with h, Pany, Ppos, pos_mult, Zpos, pair table, min_f_refined,
    bad_m."""
    lam = [q - a for a in A] + list(mu)
    assert all(x >= 1 for x in lam), (q, A, mu)
    mult = Counter(lam)
    support = sorted(mult)
    h = len(lam)
    # pair occurrences table over value supports
    Pany = Ppos = 0
    occ_by_target = Counter()
    pairs = []
    for i, a in enumerate(support):
        for b in support[i:]:
            occ = mult[a] * (mult[a] + 1) // 2 if a == b else mult[a] * mult[b]
            targets = []
            for c in [0] + support:
                if admissible_closed(q, a, b, c):
                    targets.append(c)
            any_ok = bool(targets)
            pos_targets = [c for c in targets if c > 0]
            if any_ok:
                Pany += occ
            if pos_targets:
                Ppos += occ
            for c in pos_targets:
                occ_by_target[c] += occ
            pairs.append(dict(a=a, b=b, occ=occ, targets=tuple(targets),
                              pos_targets=tuple(pos_targets)))
    pos_mult = sum(mult[c] for c in support if occ_by_target[c] > 0)
    Zpos = sum(min(mult[c], occ_by_target[c]) for c in support
               if occ_by_target[c] > 0)
    return dict(lam=sorted(lam, reverse=True), h=h, Pany=Pany, Ppos=Ppos,
                pos_mult=pos_mult, Zpos=Zpos, pairs=pairs, mult=dict(mult),
                occ_by_target=dict(occ_by_target))

def B4(q, m, info):
    h = info['h']
    return min(info['Pany'], info['Ppos'] + m - 1 - h,
               info['Zpos'] + m - 1 - h)

def check_survivor(label, q, A, mu, expected):
    t = 27
    Delta = 2 * q + t
    info = analyse_partition(q, A, mu)
    for key, val in expected.items():
        if key == 'minf':
            continue
        assert info[key] == val, (label, key, info[key], val)
    # verify min_f_refined over m >= max(20,h+1)
    m0 = max(20, info['h'] + 1)
    bad = []
    minf = None
    for m in range(m0, 2000):
        B = B4(q, m, info)
        val = m * Delta - B * (q + Delta)
        if val < 0:
            bad.append(m)
        if minf is None or val < minf:
            minf = val
    # tail m >= 2000: B <= Pany = 15 and Delta*m - 15(q+Delta) increasing
    assert 2000 * Delta - 15 * (q + Delta) > 0
    assert minf == expected['minf'], (label, minf, expected['minf'])
    return info, bad, minf

def main():
    print("== 0. admissibility predicate validation")
    n1, nvec, ntot = validate_admissible_exhaustively()
    print(f"OK admissible closed form == direct Kunz/delta definition: {n1} triples; "
          f"{nvec} actual Kunz vectors, {ntot} decomposable residues checked")

    print("== 1. K3 survivor q=41 A=(2,2,21) mu=(3,2,2,1,1,1,1)")
    q = 41
    A3 = (2, 2, 21)
    mu3 = (3, 2, 2, 1, 1, 1, 1)
    info3, bad3, minf3 = check_survivor("K3", q, A3, mu3, dict(
        h=10, Pany=15, Ppos=6, pos_mult=6, Zpos=6, minf=-70))
    # order-3 closure hypotheses with M = max deficit other than two q-2=39
    M3 = max([q - a for a in (21,)] + list(mu3))
    assert q - A3[0] - A3[1] - 1 > M3 and q - 2 * A3[0] - 1 > M3, (M3,)
    print(f"  h={info3['h']} Pany={info3['Pany']} Ppos={info3['Ppos']} "
          f"pos_mult={info3['pos_mult']} Zpos={info3['Zpos']} minf={minf3} bad_m={bad3}")
    print(f"  M (max other deficit) = {M3}; q-A1-A2-1 = {q-A3[0]-A3[1]-1} > M, "
          f"q-2A1-1 = {q-2*A3[0]-1} > M => 3|m by order-3 closure")
    assert bad3 == [20]
    assert 20 % 3 != 0
    # exact W bound at the only bad m: B4(m=20)=15, W >= -70+rho <=0 possible,
    # but m=20 infeasible for any Kunz vector satisfying the order-3 closure
    print("  => only bad m=20, but 3 does not divide 20: K3 survivor killed exactly.")

    print("== 2. K4DH survivor q=41 A=(2,20,20,21) mu=(2,1,1,1,1,1,1)")
    A4 = (2, 20, 20, 21)
    mu4 = (2, 1, 1, 1, 1, 1, 1)
    info4, bad4, minf4 = check_survivor("K4DH", q, A4, mu4, dict(
        h=11, Pany=15, Ppos=8, pos_mult=8, Zpos=8, minf=-70))
    print(f"  h={info4['h']} Pany={info4['Pany']} Ppos={info4['Ppos']} "
          f"pos_mult={info4['pos_mult']} Zpos={info4['Zpos']} minf={minf4} bad_m={bad4}")
    assert bad4 == [20]
    # At m=20, inspect all pair occurrences whose only positive target support
    # value is 20 (multiplicity 1).
    m = 20
    mult = info4['mult']
    # occurrences whose positive target support is exactly {20} or empty:
    restricted = []
    nfree = 0
    for p in info4['pairs']:
        occ = p['occ']
        pos = p['pos_targets']
        if not p['targets']:
            continue  # not an admissible occurrence; contributes to neither
        if pos == (20,):
            restricted.append(p)
        else:
            nfree += occ
    print("  pairs with positive targets only {20}:", restricted)
    total_restricted = sum(p['occ'] for p in restricted)
    print(f"  occurrences restricted to the unique value-20 residue: {total_restricted}; "
          f"other occurrences: {nfree}")
    assert total_restricted == 2 and nfree == 13
    # Any decomposable residue must be witnessed by an admissible pair
    # occurrence; of the 15 occurrences, the 2 restricted ones can witness at
    # most the single value-20 residue, hence D <= 13 + 1 = 14.
    Dbound = nfree + 1
    assert Dbound == 14
    Wbound = m * (2 * q + 27) - Dbound * (q + 2 * q + 27)
    print(f"  => at m=20: D <= {Dbound}, W >= {Wbound} + rho > 0; for m>=21 B4 bound "
          f"already positive. K4DH survivor killed exactly.")
    assert Wbound == 80

    print("== 3. k=5 families F1..F4 at t=27 and the five-subset lemma")
    t = 27
    fams = [
        ("F1", 2 * t + 1, (t, t, t + 1, t + 1, t + 1), ()),
        ("F2", 2 * t + 1, (t, t + 1, t + 1, t + 1, t + 1), (1,)),
        ("F3", 2 * t + 3, (t + 1, t + 2, t + 2, t + 2, t + 2), ()),
        ("F4", 2 * t + 5, (t + 3, t + 3, t + 3, t + 3, t + 3), ()),
    ]
    for name, qf, Af, muf in fams:
        assert qf >= 41
        inf = analyse_partition(qf, Af, muf)
        # bad m for B4 only
        m0 = max(20, inf['h'] + 1)
        bm = [m for m in range(m0, 2000)
              if m * (2 * qf + t) - B4(qf, m, inf) * (qf + 2 * qf + t) < 0]
        assert bm == [21], (name, bm)
        # five large deficits at distinct residues, no collision with mu?
        # support values
        print(f"  {name}: q={qf} A={Af} mu={muf} h={inf['h']} Pany={inf['Pany']} "
              f"Ppos={inf['Ppos']} Zpos={inf['Zpos']} bad_m={bm}")
        assert inf['Pany'] == 15
        assert 21 * (2 * qf + t) - 14 * (qf + 2 * qf + t) == 7 * t > 0

    cnt = 0
    perfect = 0
    for S in combinations(range(1, 21), 5):
        cnt += 1
        sums = [((S[i] + S[j]) % 21) for i in range(5) for j in range(i, 5)]
        if len(set(sums)) == 15 and 0 not in sums and not (set(sums) & set(S)):
            perfect += 1
    assert cnt == 15504 and perfect == 0
    print(f"OK five-subset sum lemma in Z/21Z: {cnt} subsets, {perfect} perfect-sum sets")
    print("ALL INDEPENDENT t=27 SURVIVOR AUDIT CHECKS PASSED")

if __name__ == '__main__':
    main()
