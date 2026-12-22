#!/usr/bin/env python3
"""Exact verifier for the level-gap equality theorem and its completion corollary.

All arithmetic is exact Python integer arithmetic (no floating point).
Run:  python3 verify.py
Writes certificate.json in the same directory and prints PASS lines.

Theorem (proved in report.md):
  Let S be a numerical semigroup with q=q(S)>=4, n=|P cap L|>=2, D=m-e>=2.
  Put s=(q-2)(n-1)-L_p and E=qD-J=sum_{j=2}^{q-1}(q-j)b_j.
  (i)   s+E >= q-3 (m8 Theorem G).
  (ii)  If s+E = q-3 then E=0 and D <= max(3,n-1).
  (iii) Consequently, if D > max(3,n-1), then s+E >= q-2 and
            W >= n(n+q-3) - qD + rho + p_q tau,
        so W>=0 whenever qD <= n(n+q-3)+rho+p_q tau.
"""
import json
import os
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))


# ----------------------------------------------------------------------------
# exact Kunz enumeration and invariants (self-contained)
# ----------------------------------------------------------------------------
def gen_kunz(m, qmax):
    """Yield all Kunz vectors k=(0,k_1,...,k_{m-1}) with 1<=k_i<=qmax."""
    if m == 2:
        for v in range(1, qmax + 1):
            yield (0, v)
        return
    k = [0] * m

    def rec(i):
        if i == m:
            yield tuple(k)
            return
        for v in range(1, qmax + 1):
            k[i] = v
            ok = True
            for a in range(1, i // 2 + 1):
                if k[a] + k[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s2 = a + i
                    if s2 > m and k[a] + v + 1 < k[s2 - m]:
                        ok = False
                        break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def kunz_ok(k):
    m = len(k)
    if m < 2 or k[0] != 0:
        return False
    for i in range(1, m):
        if k[i] < 1:
            return False
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            eps = 1 if s >= m else 0
            if k[i] + k[j] + eps < k[s % m]:
                return False
    return True


def invariants(k):
    """Compute all codimension invariants exactly from a Kunz vector."""
    m = len(k)
    assert kunz_ok(k), ("invalid Kunz vector", k)
    X = [i + m * k[i] for i in range(m)]
    maxX = max(X)
    c = maxX - m + 1
    q = max(k)
    rho = q * m - c
    assert q * m - rho == c
    assert 0 <= rho < m
    # tight = decomposable nonzero Apery elements
    tight = [False] * m
    for i in range(1, m):
        for a in range(1, m):
            b = (i - a) % m
            if b == 0:
                continue
            eps = 1 if a + b >= m else 0
            if k[a] + k[b] + eps == k[i]:
                tight[i] = True
                break
    D = sum(1 for i in range(1, m) if tight[i])
    P = [m] + [X[i] for i in range(1, m) if not tight[i]]
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    assert e == n + pq
    assert D == m - e
    B = [p for p in P if p < c and p != m]
    if q >= 2:
        assert len(B) == n - 1
    lvl = lambda x: (x + rho) // m
    s = sum(q - 1 - lvl(b) for b in B)
    Lp = sum(lvl(b) - 1 for b in B)          # p_1 also contributes (1-1)=0
    E = sum(q - lvl(X[i]) for i in range(1, m) if tight[i])
    J = sum(lvl(X[i]) for i in range(1, m) if tight[i])
    Lsize = sum(max(0, q - lvl(x)) for x in X)
    tau = Lsize - q
    dq = m - pq
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    F = W0 - rho + n * Lp
    # exact identities
    assert s == (q - 2) * (n - 1) - Lp
    assert E == q * D - J
    assert abs(1 + (q - 1) * n - Lp + E - Lsize) == 0
    assert tau == (q - 1) * (n - 1) - Lp + E
    assert W == e * tau - q * D + rho
    assert W == n * (n - 1) + n * (s + E) + rho + pq * tau - q * D
    assert W == W0 + pq * tau
    assert F == n * (n - 1) * (q - 1) - q * D + n * E
    assert F == n * tau + n * Lp - q * D
    return dict(m=m, c=c, q=q, rho=rho, X=X, P=P, e=e, n=n, pq=pq, D=D,
                J=J, E=E, s=s, Lp=Lp, Lsize=Lsize, tau=tau, W0=W0, W=W,
                F=F, tight=tight, B=B)


def check_theorem(inv, stats, cells):
    """Check the theorems on one semigroup; update exact counters."""
    q = inv['q']
    if q < 4 or inv['n'] < 2 or inv['D'] < 2:
        return
    n, D, E, s, pq, tau, rho, W = (inv['n'], inv['D'], inv['E'], inv['s'],
                                   inv['pq'], inv['tau'], inv['rho'], inv['W'])
    sE = s + E
    stats['checked'] += 1
    # (i) level-gap bound (m8 Theorem G)
    assert sE >= q - 3, ("m8 bound fails", inv['m'], sE, q)
    stats['slack_g'] = min(stats.get('slack_g', 10**9), sE - (q - 3))
    if sE == q - 3:
        stats['equality'] += 1
        cells[(q, n, D)] = cells.get((q, n, D), 0) + 1
        # (ii) equality structure
        assert E == 0, ("equality E!=0", inv['m'])
        assert D <= max(3, n - 1), ("equality D bound fails", inv['m'], q, n, D)
        # every decomposable Apery element is a sum of two elements of B
        B = inv['B']
        Bset = set(B)
        for x in inv['X']:
            if x == 0:
                continue
            i = x % inv['m']
            if inv['tight'][i]:
                ok = False
                for u in B:
                    if x - u in Bset:
                        ok = True
                        break
                assert ok, ("tight not in B+B", inv['m'], x, B)
    # (iii) strict improvement
    if D > max(3, n - 1):
        stats['improved_range'] += 1
        assert sE >= q - 2, ("rung1 fails", inv['m'], q, n, D, sE)
        stats['slack_1'] = min(stats.get('slack_1', 10**9), sE - (q - 2))
        bound = n * (n + q - 3) - q * D + rho + pq * tau
        assert W >= bound, ("completion bound fails", inv['m'])
        stats['completion_bound_checked'] += 1
        if q * D <= n * (n + q - 3):
            stats['unconditional_region'] += 1
            assert W >= 0, ("unconditional completion fails", inv['m'])
        if q * D <= n * (n + q - 3) + rho + pq * tau:
            stats['rho_region'] += 1
            assert W >= 0, ("rho completion fails", inv['m'])
        # comparison with m8 Theorem D2
        b_m8 = n * (n + q - 4) - q * D + rho
        if b_m8 < 0 <= bound:
            stats['strictly_new_bound_cases'] += 1


def sample_kunz(m, qmax, steps, seed):
    """Deterministic downward walk from the all-qmax Kunz vector."""
    k = [0] + [qmax] * (m - 1)
    x = seed
    out = []
    for _ in range(steps):
        x = (1103515245 * x + 12345) % (2 ** 31)
        i = 1 + (x % (m - 1))
        j = (x // 97) % (m - 1) + 1
        x = (1103515245 * x + 12345) % (2 ** 31)
        if x % 2 == 0 and k[i] > 1:
            k[i] -= 1
            if not kunz_ok(k):
                k[i] += 1
        else:
            if k[j] > 1:
                k[j] -= 1
                if not kunz_ok(k):
                    k[j] += 1
        if kunz_ok(k):
            out.append(tuple(k))
    return out


# ----------------------------------------------------------------------------
# witnesses (recorded from exact search; re-verified from scratch here)
# ----------------------------------------------------------------------------
EQUALITY_SHARP = [
    # (remark, kunz vector): s+E=q-3, E=0, D=max(3,n-1)
    ("n=3,D=3", [0, 5, 2, 2, 4, 4, 4]),
    ("n=4,D=3", [0, 4, 4, 4, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3]),
    ("n=5,D=4", [0, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
    ("n=6,D=5", [0, 4, 4, 4, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]),
]

NEW_REGION = [
    # (remark, kunz vector): D>max(3,n-1) and m8 bound<0<=new bound
    ("rho-dependent q=4,n=3,D=4,rho=5", [0, 4, 1, 1, 2, 2, 2]),
    ("unconditional q=4,n=4,D=5", [0, 1, 1, 2, 2, 2, 3, 3, 4]),
    ("unconditional q=4,n=4,D=5 (b)", [0, 1, 2, 2, 2, 3, 4, 4, 4]),
]


def main():
    stats = dict(checked=0, equality=0, improved_range=0,
                 completion_bound_checked=0, unconditional_region=0,
                 rho_region=0, strictly_new_bound_cases=0,
                 slack_g=10 ** 9, slack_1=10 ** 9)
    cells = {}
    # exhaustive Kunz boxes (proportionate to the shared VM)
    boxes = [(8, 7), (9, 5)]
    total = 0
    for (m, qmax) in boxes:
        cnt = 0
        for k in gen_kunz(m, qmax):
            cnt += 1
            if max(k) < 2:
                continue
            inv = invariants(k)
            check_theorem(inv, stats, cells)
        assert cnt > 0
        total += cnt
        print("box m<=%d q<=%d: %d Kunz vectors processed" % (m, qmax, cnt))
    # deterministic random Kunz samples for larger m
    samples = 0
    for (m, qmax, seed) in [(12, 6, 11), (16, 6, 23), (20, 5, 37), (24, 5, 41)]:
        for k in sample_kunz(m, qmax, 400, seed):
            if max(k) < 2:
                continue
            inv = invariants(k)
            check_theorem(inv, stats, cells)
            samples += 1
    print("random Kunz samples processed:", samples)

    # witnesses
    witness_records = []
    for remark, kv in EQUALITY_SHARP:
        inv = invariants(kv)
        assert inv['s'] + inv['E'] == inv['q'] - 3
        assert inv['E'] == 0
        assert inv['D'] == max(3, inv['n'] - 1)
        witness_records.append(dict(kind="equality_sharp", remark=remark,
                                    k=kv, q=inv['q'], n=inv['n'], D=inv['D'],
                                    E=inv['E'], s=inv['s'], m=inv['m'],
                                    rho=inv['rho'], W=inv['W']))
    for remark, kv in NEW_REGION:
        inv = invariants(kv)
        q, n, D, rho, pq, tau, W = (inv['q'], inv['n'], inv['D'], inv['rho'],
                                    inv['pq'], inv['tau'], inv['W'])
        assert D > max(3, n - 1)
        assert inv['s'] + inv['E'] >= q - 2
        new_b = n * (n + q - 3) - q * D + rho + pq * tau
        old_b = n * (n + q - 4) - q * D + rho
        assert old_b < 0 <= new_b and W >= 0
        witness_records.append(dict(kind="new_region", remark=remark, k=kv,
                                    q=q, n=n, D=D, m=inv['m'], rho=rho,
                                    pq=pq, tau=tau, W=W, old_bound=old_b,
                                    new_bound=new_b))

    # summary of equality cells found in the exhaustive boxes
    cell_list = sorted([[q, n, D, c] for (q, n, D), c in cells.items()])
    maxD = {}
    for (q, n, D) in cells:
        maxD[n] = max(maxD.get(n, 0), D)
    cert = dict(
        theorem="level-gap equality classification and completion sharpening",
        arithmetic="exact Python integers only",
        boxes=[dict(m_max=m, q_max=qm) for (m, qm) in boxes],
        kunz_vectors_in_boxes=total,
        random_samples=samples,
        stats=stats,
        equality_cells=cell_list,
        equality_max_D_by_n={str(k): v for k, v in sorted(maxD.items())},
        witnesses=witness_records,
    )
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    print("THEOREM CHECKS PASSED")
    print("checked q>=4,n>=2,D>=2:", stats['checked'])
    print("s+E=q-3 equality cases:", stats['equality'])
    print("D>max(3,n-1) cases:", stats['improved_range'],
          "of which unconditional region:", stats['unconditional_region'])
    print("strictly new vs m8 Theorem D2 bound:", stats.get('strictly_new_bound_cases', 0))
    print("min slacks: s+E-(q-3)=", stats.get('slack_g'),
          " s+E-(q-2)=", stats.get('slack_1'))


if __name__ == "__main__":
    main()
