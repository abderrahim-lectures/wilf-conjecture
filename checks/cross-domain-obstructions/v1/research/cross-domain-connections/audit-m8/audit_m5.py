#!/usr/bin/env python3
"""Independent audit of m5's Kunz-polytope rational-violation claims.
Exact Fraction arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from math import floor

def kunz_slack(x, m):
    """x is list index 0..m-2 for x_1..x_{m-1}; return list of (i,j,k,carry,slack)."""
    out = []
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                k, carry = s, 0
            elif s > m:
                k, carry = s - m, 1
            else:
                continue
            out.append((i, j, k, carry, x[i-1] + x[j-1] + carry - x[k-1]))
    return out

def face_invariants(x, m):
    sl = kunz_slack(x, m)
    assert all(s >= 0 for *_, s in sl), ("not in P'_m", [(i,j,k,c,s) for i,j,k,c,s in sl if s<0][:5])
    tight = [(i,j,k,c) for i,j,k,c,s in sl if s == 0]
    rhs = {k for i,j,k,c in tight}
    lhs = {i for i,j,k,c in tight} | {j for i,j,k,c in tight}
    e = m - len(rhs)
    t = (m - 1) - len(lhs)
    w = [m*x[i-1] + i for i in range(1, m)]
    M = max(w)
    assert all(v <= M for v in w)
    c = M - m + 1
    g = sum(x)
    L = c - g
    W = (e - 1)*c - e*g
    return dict(e=e, t=t, c=c, g=g, L=L, W=W, M=M, tight=tight)

def test_lemma21():
    # sample A,h, verify identity and tight set criterion
    for m in (5, 6, 7, 9, 12):
        for r in range(1, m):
            for A in combinations(range(1, m), r):
                Aset = set(A)
                Lmax = max(A)
                h = m + Lmax
                x = []
                for i in range(1, m):
                    eps = 1 if i in Aset else 2
                    x.append(F(eps*h - i, m))
                assert all(v >= 1 for v in x), (m, A, x)
                sl = kunz_slack(x, m)
                assert all(s >= 0 for *_, s in sl), (m, A)
                for i, j, k, carry, s in sl:
                    tight_pred = (i in Aset and j in Aset and k not in Aset)
                    if (s == 0) != tight_pred:
                        raise AssertionError((m, A, i, j, k, carry, s, tight_pred))
                inv = face_invariants(x, m)
                E = {(a + b) % m for a in A for b in A} - {0}
                R = {k for k in E if k not in Aset}
                U = {a for a in A if any((a + b) % m in E and (a + b) % m not in Aset for b in A)}
                assert inv['e'] == m - len(R)
                assert inv['t'] == m - 1 - len(U)
    print("Lemma 2.1 identity/tight-set/e,t formulas verified on all A for m in {5,6,7,9,12}")

def test_theorem31():
    for r in range(3, 10):
        m = 4*r
        A = set(range(1, 2*r, 2)) | {2*r}
        h = 6*r
        x = [F((1 if i in A else 2)*h - i, m) for i in range(1, m)]
        inv = face_invariants(x, m)
        assert inv['e'] == r + 2 and inv['t'] == 3*r - 2, (r, inv)
        assert inv['c'] == 8*r + 1, (r, inv)
        assert inv['g'] == F(17*r - 8, 2), (r, inv)
        assert inv['W'] == F(-(r*r + 8*r - 18), 2), (r, inv)
        # integer point y
        y = [F(1 if i in A else 2) for i in range(1, m)]
        invy = face_invariants(y, m)  # also verifies Kunz
        assert invy['c'] == 8*r and invy['g'] == 7*r - 3, (r, invy)
        assert invy['e'] == r + 2, (r, invy)
        assert invy['W'] == r*r - 3*r + 6, (r, invy)
        # same exact tight set?
        assert set(inv['tight']) == set(invy['tight']), r
    print("Theorem 3.1 formulas and integer y^(r) verified for r=3..9 (Kunz valid, same tight face)")

def test_examples():
    ex = {
        9: [F(3), F(4,3), F(11,9), F(8,3), F(1), F(22,9), F(7,3), F(20,9)],
        11: [F(3), F(15,11), F(14,11), F(30,11), F(12,11), F(1), F(27,11), F(26,11), F(25,11), F(24,11)],
        12: [F(17,12), F(17,6), F(5,4), F(8,3), F(13,12), F(1), F(29,12), F(7,3), F(9,4), F(13,6), F(25,12)],
    }
    exp = {9: (4,5,20,F(146,9),F(-44,9)), 11: (5,6,24,F(217,11),F(-29,11)),
           12: (5,7,25,F(43,2),F(-15,2))}
    for m, x in ex.items():
        inv = face_invariants(x, m)
        e,t,c,g,W = exp[m]
        assert (inv['e'], inv['t'], inv['c'], inv['g'], inv['W']) == (e,t,c,g,W), (m, inv)
        print(f"Example m={m}: verified e={e} t={t} c={c} g={g} |L|={inv['L']} W={W}")
    # integer point m=12
    y = [F(v) for v in (1,2,1,2,1,1,2,2,2,2,2)]
    inv = face_invariants(y, 12)
    print("m=12 integer point invariants:", {k: inv[k] for k in ('e','t','c','g','L','W')})
    assert inv['c'] == 24 and inv['g'] == 18 and inv['e'] == 5 and inv['W'] == 6

def test_two_level_table(mmax=12):
    """Enumerate all nonempty proper A for m<=mmax with h=m+max A; count bad with W<0."""
    for m in range(5, mmax + 1):
        bad = neg = 0
        best = None
        for mask in range(1, (1 << (m - 1)) - 1):
            A = {i + 1 for i in range(m - 1) if (mask >> i) & 1}
            Lmax = max(A)
            h = m + Lmax
            x = [F((1 if i in A else 2)*h - i, m) for i in range(1, m)]
            inv = face_invariants(x, m)
            isbad = (inv['e'] <= inv['t'] and 2*inv['e'] < m)
            if isbad:
                bad += 1
                if inv['W'] < 0:
                    neg += 1
                    key = val = 2*m*inv['W']
                    if best is None or key < best[0]:
                        best = (key, sorted(A), inv['e'], inv['t'])
        print(f"m={m}: bad={bad} negative={neg} best={best}")

if __name__ == "__main__":
    test_lemma21()
    test_theorem31()
    test_examples()
    test_two_level_table(12)
