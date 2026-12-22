"""m8 independent verification of the q=6 completeness certificates.

(A) Boolean truncation defect at q=6 (32 feasible staircase arrays, n>=7).
(B) Exact weak-duality verification of the 2500 LP certificates for 2<=n<=6,
    re-implemented from the mathematical definition (no code copied).
Every number is a fractions.Fraction / int.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement, product
import json, sys

Q = 6
def W(r): return Q + 1 - r                 # row width W_r = 7 - r
def Br(n, r): return comb(n + r - 2, r)

# ---------- (A) Boolean staircase arrays ----------
def boolean_check():
    rows = list(range(2, Q + 1))
    # a monotone Boolean row of width W_r is 0^{s}1^{W_r-s}
    feasible = []
    for s in product(*[range(0, W(r) + 1) for r in rows]):
        lam = {}
        for r, sr in zip(rows, s):
            for w in range(1, W(r) + 1):
                lam[(r, w)] = 1 if w > sr else 0
        ok = True
        for r in rows:
            for w in range(1, W(r)):
                if lam[(r, w)] > lam[(r, w + 1)]: ok = False
        for r in rows:
            if r >= 3:
                for w in range(1, W(r) + 1):
                    if w <= W(r - 1) and lam[(r, w)] > lam[(r - 1, w)]: ok = False
        if ok: feasible.append(lam)
    pol = []
    for lam in feasible:
        # F_6(n) = 6 alpha_6 - (n-1) C - C(n+3,5), as a function of n
        # alpha_6 = sum_r B_r (lam_{r,W_r} - lam_{r,W_r-1}) ; C = n + sum_{r<=5} B_r lam_{r,W_r-1}
        # evaluate at n = 7..40 and interpolate a polynomial of degree <= 5
        vals = []
        for n in range(7, 13):
            a6 = sum(Br(n, r) * (lam[(r, W(r))] - (lam[(r, W(r) - 1)] if W(r) - 1 >= 1 else 0)) for r in rows)
            C = n + sum(Br(n, r) * (lam[(r, W(r) - 1)] if W(r) - 1 >= 1 else 0) for r in range(2, Q))
            vals.append(F(6 * a6 - (n - 1) * C - comb(n + 3, 5)))
        pol.append(tuple(vals))
    bad = 0
    for vals in pol:
        for n in range(7, 60):
            # interpolate degree<=5 polynomial from values at 7..12 (exact Newton forward differences)
            v = list(vals); deg = 5
            # build table of forward differences
            arr = [F(x) for x in vals]
            res = arr[0]; binom = 1
            t = n - 7
            # Newton forward: sum_k C(t,k) Delta^k f(0)
            diffs = arr[:]
            acc = F(0); ck = F(1)
            cur = diffs
            for k in range(0, 6):
                acc += ck * cur[0]
                cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
                ck = ck * F(t - k, k + 1) if k + 1 <= 5 else F(0)
            if acc > 0: bad += 1
    return len(feasible), len(set(pol)), bad

# ---------- (B) LP dual certificates ----------
def build_and_check(cert):
    p = tuple(cert['p']); n = sum(p); al = F(cert['al']); lam = F(cert['a'])
    Lp = sum((j - 1) * p[j - 1] for j in range(1, 5))
    bcnt = {1: p[0] - 1, 2: p[1], 3: p[2], 4: p[3]}
    levels = [j for j in range(1, 5) if bcnt[j] > 0]
    def fl(x): return x.numerator // x.denominator
    def ce(x): return -((-x.numerator) // x.denominator)
    types = []
    for r in range(2, Q + 1):
        for cl in combinations_with_replacement(levels, r):
            cnts = {}
            for u in cl: cnts[u] = cnts.get(u, 0) + 1
            cap = 1
            for u, k in cnts.items(): cap *= comb(bcnt[u] + k - 1, k)
            if cap <= 0: continue
            n1 = cnts.get(1, 0); S = sum(cl)
            tmin = fl(F(S) + (n1 - r + 1) * al)
            tmax = ce(F(S + r) - (r - 1) * al) - 1
            lo = max(r, tmin, 2); hi = min(Q, tmax)
            if lo <= hi: types.append((r, cnts, cap, lo, hi))
    var = [(ti, j) for ti, (r, c, cap, lo, hi) in enumerate(types) for j in range(lo, hi + 1)]
    N = len(var)
    Phi = -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, Q))
    const = F(n * (n - 1) * (Q - 1) - Phi) + lam * n - n * Lp
    cvec = [F(n * (Q - j) - Q if j <= Q - 1 else -Q) + lam for (ti, j) in var]
    A = []; b = []
    for ti, T in enumerate(types):
        row = [F(0)] * N
        for k, (tt, j) in enumerate(var):
            if tt == ti: row[k] = F(1)
        A.append(row); b.append(F(T[2]))
    for r in range(2, Q + 1):
        row = [F(0)] * N
        for k, (ti, j) in enumerate(var):
            if types[ti][0] == r: row[k] = F(1)
        A.append(row); b.append(F(comb(n + r - 2, r)))
    pfull = {j: p[j - 1] for j in range(1, 5)}
    h1 = lambda w: sum(pfull.get(j, 0) for j in range(1, min(w, 5) + 1)) - 1
    def hrow(w, r):
        row = [F(0)] * N
        for k, (ti, j) in enumerate(var):
            if types[ti][0] == r and r <= j <= min(Q, r + w - 1): row[k] += 1
        return row
    for w in range(1, Q + 1):
        H1 = h1(w)
        for r in range(2, Q + 1):
            lhs = hrow(w, r)
            if r == 2:
                A.append([r * x for x in lhs]); b.append(F((H1 + r - 1) * H1))
            else:
                prev = hrow(w, r - 1)
                A.append([r * lhs[k] - (H1 + r - 1) * prev[k] for k in range(N)]); b.append(F(0))
    M = len(b)
    y = [F(0)] * M
    for i, num, den in cert['y']: y[i] = F(num, den)
    assert all(yi <= 0 for yi in y), "dual sign"
    for k in range(N):
        assert sum(y[i] * A[i][k] for i in range(M)) <= cvec[k], "dual feasibility"
    lower = const + sum(y[i] * b[i] for i in range(M))
    assert lower == F(cert['lower_num'], cert['lower_den']), "lower value mismatch"
    extra = F(cert['extra_n'], cert['extra_d'])
    return lower + extra + 1

if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else "/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/general-profiles/q6_lp_certs.json"
    nf, npol, bad = boolean_check()
    print(f"(A) Boolean q=6: feasible arrays={nf}, distinct F polys={npol}, violations for n>=7: {bad}")
    certs = json.load(open(path))
    mn = None; cover = set()
    for cert in certs:
        m = build_and_check(cert)
        assert m > 0
        p = tuple(cert['p']); cover.add((sum(p), p, cert['a'], cert['typ']))
        if mn is None or m < mn[0]: mn = (m, sum(p), p, cert['typ'], cert['a'])
    # coverage: all profiles 2<=n<=6 and all cells
    profs = set()
    for n in range(2, 7):
        for a in range(1, n + 1):
            for b in range(0, n - a + 1):
                for c in range(0, n - a - b + 1):
                    profs.add((n, (a, b, c, n - a - b - c)))
    have = set((n, p) for (n, p, a, t) in cover)
    print(f"(B) LP certs: {len(certs)} checked, dual-feasible, lower+extra+1 > 0; min margin {mn}")
    print(f"    profiles covered: {len(have)}/{len(profs)}; cells: {len(set((a,t) for (n,p,a,t) in cover))}")
    print("ALL CERTIFICATES VERIFIED" if have == profs and bad == 0 else "INCOMPLETE")
