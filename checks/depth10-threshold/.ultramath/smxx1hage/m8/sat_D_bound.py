#!/usr/bin/env python3
"""Exact SAT test: does there exist an assignment of the deficit multiset
lambda to residues 1..m-1 (respecting multiplicities, NO multiplicity/rho
constraints) with at least T distinct admissible decomposition target
residues?  If UNSAT, every numerical semigroup with partition lambda has
D <= T-1 (a rigorous upper bound, valid for all m,rho with that lambda,q).

Uses cadical.  Exact integer/boolean encoding.
"""
import os, subprocess, tempfile
from collections import Counter
from sat_feasible import _seq_at_most

def feas_simple(a, b, c, q):
    s0 = a + b - q
    if c < 0 or c not in (s0 - 1, s0, s0 + 1):
        return False
    if c == s0 + 1 and (a >= q - 1 or b >= q - 1):
        return False
    return True

def build_ucnf(lam, q, m, T):
    """CNF for existence of assignment with >= T distinct target residues."""
    h = len(lam)
    if h > m - 1:
        return None
    if T <= 0:
        return (0, [], {}, {})
    cnt = Counter(lam)
    vals = sorted(cnt.keys())
    allvals = vals + [0]
    zero_count = m - 1 - h
    clauses = []
    var = {}
    nxt = 1
    # x vars
    for r in range(1, m):
        for v in allvals:
            var[(r, v)] = nxt
            nxt += 1
    # exactly one per residue
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in allvals])
        for i in range(len(allvals)):
            for j in range(i + 1, len(allvals)):
                clauses.append([-var[(r, allvals[i])], -var[(r, allvals[j])]])
    # multiplicities of positive values
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m)]
        c = cnt[v]
        if len(lits) < c:
            return None
        nxt = _seq_at_most(len(lits), lits, c, nxt, clauses)
        neg = [-x for x in lits]
        nxt = _seq_at_most(len(neg), neg, len(neg) - c, nxt, clauses)
    # y_r variables
    y = {}
    for r in range(1, m):
        y[r] = nxt
        nxt += 1
    # admissible target sets for value pairs
    targ = {}
    for u in allvals:
        for v in allvals:
            if u > v:
                continue
            targ[(u, v)] = [w for w in allvals if feas_simple(u, v, w, q)]
    # z literals per admissible (i,j,u,v,w)
    # i,j residues with i<=j, r=(i+j)%m != 0
    zlist = []  # (zvar, r)
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            for u in allvals:
                for v in allvals:
                    if i == j and u != v:
                        continue
                    if u > v and i != j:
                        # handle ordered pair; we want both orders if u>v; easier loop u,v all
                        pass
                    # to avoid missing (u,v) with u>v for i<j, do not restrict
                    ws = targ.get((min(u, v), max(u, v)), [])
                    if not ws:
                        continue
                    for w in ws:
                        z = nxt
                        nxt += 1
                        zi = var[(i, u)]
                        zj = var[(j, v)]
                        zr = var[(r, w)]
                        # z -> xi, xj, xr
                        clauses.append([-z, zi])
                        clauses.append([-z, zj])
                        clauses.append([-z, zr])
                        # xi & xj & xr -> z
                        clauses.append([-zi, -zj, -zr, z])
                        # z -> y_r
                        clauses.append([-z, y[r]])
                        zlist.append((z, r))
    # y_r -> OR z targeting r
    byr = {r: [] for r in range(1, m)}
    for z, r in zlist:
        byr[r].append(z)
    for r in range(1, m):
        if byr[r]:
            clauses.append([-y[r]] + byr[r])
        else:
            clauses.append([-y[r]])
    # at least T of y[1..m-1]
    ys = [y[r] for r in range(1, m)]
    negy = [-z for z in ys]
    nxt = _seq_at_most(len(negy), negy, len(negy) - T, nxt, clauses)
    # preprocessing: if no z etc. handled
    return nxt - 1, clauses, var, y

def solve(nvars, clauses, timeout=None):
    os.makedirs('.scratch', exist_ok=True)
    with tempfile.TemporaryDirectory(dir='.scratch') as td:
        f = os.path.join(td, 'd.cnf')
        with open(f, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nvars, len(clauses)))
            for cl in clauses:
                fh.write(" ".join(str(x) for x in cl) + " 0\n")
        try:
            p = subprocess.run(['cadical', '--quiet', f], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None, 'timeout'
        out = p.stdout
        if 's SATISFIABLE' in out:
            model = set()
            for line in out.splitlines():
                if line.startswith('v '):
                    for tok in line.split()[1:]:
                        x = int(tok)
                        if x > 0:
                            model.add(x)
            return model, 'sat'
        elif 's UNSATISFIABLE' in out:
            return None, 'unsat'
        return None, 'error'

def exists_code(lam, q, m, T, timeout=None):
    """Returns (status, witness) where status in {'sat','unsat','timeout','empty'}.
    witness = (assignment dict, target set) if sat."""
    res = build_ucnf(lam, q, m, T)
    if res is None:
        return 'empty', None
    nv, clauses, var, y = res
    model, status = solve(nv, clauses, timeout=timeout)
    if status != 'sat':
        return status, None
    inv = {v: k for k, v in var.items()}
    d = {}
    for x in model:
        if x in inv:
            r, v = inv[x]
            d[r] = v
    targ = set()
    for r in range(1, m):
        if y[r] in model:
            targ.add(r)
    return 'sat', (d, targ)

def upper_bound_D(lam, q, m, maxT=None, timeout=None, verbose=False):
    """Find exact max of |T(assign)| (or prove <= maxT-1 by UNSAT)."""
    if maxT is None:
        maxT = m - 1
    # binary search / linear from high
    best = 0
    for T in range(maxT, 0, -1):
        st, wit = exists_code(lam, q, m, T, timeout=timeout)
        if verbose:
            print("   T=%d -> %s" % (T, st), flush=True)
        if st == 'sat':
            best = T
            break
        if st in ('timeout', 'error'):
            return None, st
    return best, 'ok'

if __name__ == '__main__':
    import sys, time
    tests = [
        ((25, 24, 2, 2, 1, 1, 1, 1, 1), 26, 21, 15),
        ((24, 24, 2, 2, 2, 1, 1, 1, 1, 1), 26, 21, 15),
        ((25, 24, 3, 2, 1, 1, 1, 1, 1), 26, 21, 15),
        ((25, 24, 2, 2, 2, 1, 1, 1, 1), 26, 21, 15),
        ((25, 24, 2, 2, 1, 1, 1, 1, 1, 1), 26, 21, 15),
        ((25, 24, 2, 2, 1, 1, 1, 1, 1, 1), 26, 24, 17),
        ((26, 25, 2, 2, 1, 1, 1, 1, 1), 27, 21, 15),
    ]
    for lam, q, m, T in tests:
        t0 = time.time()
        st, wit = exists_code(lam, q, m, T, timeout=300)
        print("lam=%s q=%d m=%d T=%d -> %s (%.1fs)" % (lam, q, m, T, st, time.time() - t0), flush=True)
