#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations

def solve_subset(rows, idxs, target):
    """Exact solution of sum_{i in idxs} lam_i * rows[i] = target with
    lam_i rational; return list of (idx, Fraction) or None."""
    k = len(idxs)
    R = [rows[i] for i in idxs]
    T = target
    if k == 1:
        r = R[0]
        lam = None
        for c in range(3):
            if r[c] != 0:
                lam = F(T[c], r[c])
                break
        if lam is None:
            return None
        if all(lam * r[c] == T[c] for c in range(3)) and lam >= 0:
            return [(idxs[0], lam)]
        return None
    if k == 2:
        r0, r1 = R
        # find two coordinates with nonzero det
        for a, b in ((0, 1), (0, 2), (1, 2)):
            det = r0[a] * r1[b] - r0[b] * r1[a]
            if det != 0:
                l0 = F(T[a] * r1[b] - T[b] * r1[a], det)
                l1 = F(r0[a] * T[b] - r0[b] * T[a], det)
                if l0 < 0 or l1 < 0:
                    return None
                if all(l0 * r0[c] + l1 * r1[c] == T[c] for c in range(3)):
                    return [(idxs[0], l0), (idxs[1], l1)]
                return None
        return None
    # k == 3: exact 3x3 solve
    A = [[F(R[j][i]) for j in range(3)] for i in range(3)]
    b = [F(T[i]) for i in range(3)]
    # Gaussian elimination
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            b[col], b[piv] = b[piv], b[col]
        pv = A[col][col]
        for j in range(col, 3):
            A[col][j] /= pv
        b[col] /= pv
        for r in range(3):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, 3):
                    A[r][j] -= fac * A[col][j]
                b[r] -= fac * b[col]
    lam = b
    if any(l < 0 for l in lam):
        return None
    if all(sum(lam[j] * F(R[j][c]) for j in range(3)) == F(T[c]) for c in range(3)):
        return [(idxs[j], lam[j]) for j in range(3) if lam[j] != 0]
    return None


def find_dual(rows, bs, target, xstar=None, marginals=None):
    """Find sparse exact lambda >= 0 with sum lam_i rows[i] = target."""
    n = len(rows)
    # candidate rows: tight at xstar plus nonzero marginals
    cand = []
    if xstar is not None:
        for i in range(n):
            r = rows[i]
            val = r[0] * xstar[0] + r[1] * xstar[1] + r[2] * xstar[2] - bs[i]
            tol = 1e-6 * (1.0 + abs(bs[i]) + abs(r[0] * xstar[0]) + abs(r[1] * xstar[1]) + abs(r[2] * xstar[2]))
            if val >= -tol:
                cand.append(i)
    if marginals is not None:
        for i in range(n):
            if abs(marginals[i]) > 1e-9 and i not in cand:
                cand.append(i)
    # sort by marginal magnitude descending
    if marginals is not None:
        cand.sort(key=lambda i: -abs(marginals[i]))
    cand = cand[:25]
    if not cand:
        cand = list(range(n))[:25]
    for k in (1, 2, 3):
        for idxs in combinations(cand, k):
            sol = solve_subset(rows, idxs, target)
            if sol is not None:
                # verify exact identity and nonneg
                if all(l >= 0 for _, l in sol):
                    acc = [F(0), F(0), F(0)]
                    for idx, l in sol:
                        for c in range(3):
                            acc[c] += l * rows[idx][c]
                    if tuple(acc) == tuple(F(t) for t in target):
                        return sol
    return None



def _solve_exact_system(M, rhs):
    """Solve M (r x k Fraction/int) * x = rhs (r) exactly; return list x or None if inconsistent/non-unique."""
    r = len(M); k = len(M[0])
    A = [[F(M[i][j]) for j in range(k)] + [F(rhs[i])] for i in range(r)]
    piv = []
    row = 0
    for col in range(k):
        pr = None
        for i in range(row, r):
            if A[i][col] != 0:
                pr = i; break
        if pr is None:
            continue
        A[row], A[pr] = A[pr], A[row]
        pv = A[row][col]
        for j in range(col, k + 1):
            A[row][j] /= pv
        for i in range(r):
            if i != row and A[i][col] != 0:
                fac = A[i][col]
                for j in range(col, k + 1):
                    A[i][j] -= fac * A[row][j]
        piv.append(col); row += 1
        if row == r: break
    for i in range(row, r):
        if A[i][k] != 0:
            return None
    if len(piv) < k:
        return None  # non-unique (we search smaller supports too)
    x = [F(0)] * k
    for i, col in enumerate(piv):
        x[col] = A[i][k]
    return x

def find_farkas(rows, bs):
    """Exact rational certificate that {z : rows z <= bs} is infeasible:
    lambda >= 0 with sum lambda_i rows[i] = 0 and sum lambda_i bs[i] < 0."""
    import numpy as np
    from scipy.optimize import linprog
    n = len(rows)
    A = np.array(rows, float); b = np.array(bs, float)
    res = linprog(np.ones(n), A_ub=b.reshape(1, n), b_ub=[-1.0],
                  A_eq=A.T, b_eq=[0.0, 0.0, 0.0],
                  bounds=[(0, None)] * n, method='highs')
    if res.status != 0:
        return None
    lam = np.maximum(res.x, 0.0)
    supp = [i for i in range(n) if lam[i] > 1e-9]
    def check(vec):
        acc = [F(0), F(0), F(0)]; val = F(0)
        for i, l in vec:
            if l < 0: return None
            for c in range(3): acc[c] += l * F(rows[i][c])
            val += l * F(bs[i])
        if acc == [F(0), F(0), F(0)] and val < 0:
            return val
        return None
    for den in (10**3, 10**4, 10**5, 10**6, 10**8, 10**10, 10**12):
        vec = [(i, F(float(lam[i])).limit_denominator(den)) for i in supp]
        vec = [(i, l) for i, l in vec if l != 0]
        val = check(vec)
        if val is not None:
            # normalize sum lambda bs = -1 if rational
            scale = -1 / val
            vec = [(i, l * scale) for i, l in vec]
            if check(vec) == -1:
                return vec
            return vec
    from itertools import combinations
    for k in range(1, min(5, len(supp)) + 1):
        for idxs in combinations(supp, k):
            M = [[rows[i][c] for i in idxs] for c in range(3)] + [[bs[i] for i in idxs]]
            sol = _solve_exact_system(M, [0, 0, 0, -1])
            if sol is not None and all(x >= 0 for x in sol):
                vec = [(idxs[j], sol[j]) for j in range(k) if sol[j] != 0]
                if check(vec) is not None:
                    return vec
    return None
