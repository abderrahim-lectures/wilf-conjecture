#!/usr/bin/env python3
"""Exact SAT-based realisability test for a deficit partition lambda at
depth q, multiplicity m and rho, via the carry-form Kunz criterion
(Theorem 1.1 of results/realisability-additive.md).

Encodes domains d_r in {distinct positive parts} U {0} with exact
multiplicities, d_{r*}=0, k_r=b_r-d_r>=1, and Kunz inequalities
k_i+k_j+eps >= k_{(i+j)%m}.  Calls cadical.  Exact, no floats.
"""
import os, subprocess, tempfile
from collections import Counter

def _seq_at_most(n, lits, k, nextvar, clauses):
    """Sinz sequential counter for at most k true among lits (len n).
    Returns nextvar; appends clauses."""
    if k < 0:
        clauses.append([])
        return nextvar
    if k >= n:
        return nextvar
    # s[i][j] for i in 0..n-1, j in 0..k
    s = [[nextvar + i * (k + 1) + j for j in range(k + 1)] for i in range(n)]
    nextvar += n * (k + 1)
    def add(cl): clauses.append(cl)
    # (¬l_i ∨ s[i][0])
    add([-lits[0], s[0][0]])
    for j in range(1, k + 1):
        add([-s[0][j]])
    for i in range(1, n):
        add([-lits[i], s[i][0]])
        add([-s[i - 1][0], s[i][0]])
        for j in range(1, k + 1):
            add([-lits[i], -s[i - 1][j - 1], s[i][j]])
            add([-s[i - 1][j], s[i][j]])
        add([-s[i][k], -lits[i]])
    # Actually standard Sinz needs the "overflow" clause ¬l_i ∨ ¬s[i-1][k]
    # add for all i>=1
    for i in range(1, n):
        add([-lits[i], -s[i - 1][k]])
    return nextvar

def build_cnf(lam, q, m, rho, need_zero_at_rstar=True):
    h = len(lam)
    rstar = m - 1 - rho
    if h > m - 1:
        return None
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam)
    vals = sorted(cnt.keys())  # positive distinct
    if m - 1 - h < 1:
        return None
    # variables x[r,v] for r in 1..m-1, v in vals+[0], allowed only if b[r]-v>=1
    clauses = []
    var = {}
    nxt = 1
    dom = {}
    for r in range(1, m):
        dom[r] = []
        for v in vals + [0]:
            if b[r] - v >= 1:
                var[(r, v)] = nxt
                nxt += 1
                dom[r].append(v)
        if not dom[r]:
            return None
    # exactly one per residue
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in dom[r]])
        for i in range(len(dom[r])):
            for j in range(i + 1, len(dom[r])):
                clauses.append([-var[(r, dom[r][i])], -var[(r, dom[r][j])]])
    # multiplicities for positive values
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c:
            return None
        # at most c
        nxt = _seq_at_most(len(lits), lits, c, nxt, clauses)
        # at least c  == at most (len(lits)-c) of negations
        neg = [-x for x in lits]
        nxt = _seq_at_most(len(neg), neg, len(neg) - c, nxt, clauses)
    # d_{r*}=0
    if need_zero_at_rstar:
        if (rstar, 0) not in var:
            return None
        clauses.append([var[(rstar, 0)]])
    # Kunz inequalities on triples of values
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            bi, bj, bt = b[i], b[j], b[t]
            for u in dom[i]:
                ki = bi - u
                for v in dom[j]:
                    if i == j and u != v:
                        continue
                    kj = bj - v
                    lhs = ki + kj + eps
                    for w in dom[t]:
                        kt = bt - w
                        if lhs < kt:
                            if i == j:
                                # ¬x_{i,u} ∨ ¬x_{t,w}  (unless same var, impossible t!=i? could t==i)
                                if (i, u) == (t, w):
                                    clauses.append([])
                                else:
                                    clauses.append([-var[(i, u)], -var[(t, w)]])
                            else:
                                clauses.append([-var[(i, u)], -var[(j, v)], -var[(t, w)]])
    return nxt - 1, clauses, var

def solve_cnf(nvars, clauses, timeout=None):
    with tempfile.TemporaryDirectory(dir='.scratch') as td:
        f = os.path.join(td, 'f.cnf')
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
        else:
            return None, 'error:' + out[:200]

def feasible(lam, q, m, rho, timeout=None):
    res = build_cnf(lam, q, m, rho)
    if res is None:
        return None, 'empty'
    nv, clauses, var = res
    model, status = solve_cnf(nv, clauses, timeout=timeout)
    if status != 'sat':
        return None, status
    # decode assignment
    inv = {v: k for k, v in var.items()}
    d = {}
    for x in model:
        if x in inv:
            r, v = inv[x]
            d[r] = v
    return d, 'sat'

def feasible_any_rho(lam, q, m, timeout=None):
    out = []
    statuses = []
    for rho in range(0, m - 1):
        d, st = feasible(lam, q, m, rho, timeout=timeout)
        statuses.append((rho, st))
        if st == 'sat':
            out.append((rho, d))
    return out, statuses

if __name__ == '__main__':
    os.makedirs('.scratch', exist_ok=True)
    tests = [
        # positive control: S=<14,36,37> U [98,inf): m=14,q=7,rho=0,n=3,profile (1,2,0^4)
        # deficits from actual semigroup need computing; instead test simple known
        # negative controls: the bad shapes
        (26, 21, (25, 24, 2, 2, 1, 1, 1, 1, 1)),
        (26, 21, (24, 24, 2, 2, 2, 1, 1, 1, 1, 1)),
        (26, 24, (25, 24, 2, 2, 1, 1, 1, 1, 1, 1)),
        (26, 20, (24, 24, 2, 2, 1, 1, 1, 1, 1)),
    ]
    for q, m, lam in tests:
        out, st = feasible_any_rho(lam, q, m, timeout=60)
        print("q=%d m=%d lam=%s -> feasible rhos %d, statuses %s" % (
            q, m, lam[:5], len(out), sorted(set(s for _, s in st))), flush=True)
        for rho, d in out[:3]:
            print("   rho=%d d=%s" % (rho, d))
