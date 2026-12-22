#!/usr/bin/env python3
"""Optimized exact CNF builder for q=4 deficit tasks (and general q).
Key reductions (all proved):
 - zero-deficit source and (<=1,<=1) source pairs never decompose for q=4
   (and never yield nontrivial Kunz inequalities); skip such z/Kunz terms.
All arithmetic python ints."""
import os, subprocess, tempfile
from collections import Counter
from lib_exact import adm

def seq_at_most(lits, k, nxt, clauses):
    n = len(lits)
    if k < 0:
        clauses.append([]); return nxt
    if k >= n:
        return nxt
    s = [[nxt + i * (k + 1) + j for j in range(k + 1)] for i in range(n)]
    nxt += n * (k + 1)
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k + 1):
        clauses.append([-s[0][j]])
    for i in range(1, n):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k + 1):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-s[i][k], -lits[i]])
        clauses.append([-lits[i], -s[i - 1][k]])
    return nxt

def build_cnf_fast(lam, q, m, rho, T, include_kunz=True, skip_trivial=True):
    h = len(lam)
    rstar = m - 1 - rho
    if h > m - 1: return None, 'h>m-1'
    if m - 1 - h < 1: return None, 'z<1'
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam); vals = sorted(cnt.keys()); allvals = vals + [0]
    clauses = []; var = {}; nxt = 1; dom = {}
    for r in range(1, m):
        allowed = [v for v in allvals if b[r] - v >= 1]
        if r == rstar:
            if 0 not in allowed: return None, 'rstar_no_zero'
            allowed = [0]
        if not allowed: return None, 'domain_empty_r%d' % r
        dom[r] = allowed
        for v in allowed:
            var[(r, v)] = nxt; nxt += 1
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in dom[r]])
        d = dom[r]
        for i in range(len(d)):
            for j in range(i + 1, len(d)):
                clauses.append([-var[(r, d[i])], -var[(r, d[j])]])
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c: return None, 'value_%d_mult_%d_avail_%d' % (v, c, len(lits))
        nxt = seq_at_most(lits, c, nxt, clauses)
        neg = [-x for x in lits]
        nxt = seq_at_most(neg, len(neg) - c, nxt, clauses)
    y = {}
    for r in range(1, m):
        y[r] = nxt; nxt += 1
    byr = {r: [] for r in range(1, m)}
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0: continue
            eps = 1 if i + j >= m else 0
            for u in dom[i]:
                if skip_trivial and u == 0: continue
                ki = b[i] - u
                for v in dom[j]:
                    if skip_trivial:
                        if v == 0: continue
                        if u <= 1 and v <= 1: continue
                    if i == j and u > v: continue  # symmetric ordered? domains same for i=j
                    kj = b[j] - v
                    lhs = ki + kj + eps
                    w = b[t] - lhs
                    if (t, w) not in var: continue
                    z = nxt; nxt += 1
                    zi = var[(i, u)]; zj = var[(j, v)]; zt = var[(t, w)]
                    clauses.append([-z, zi]); clauses.append([-z, zj]); clauses.append([-z, zt])
                    clauses.append([-zi, -zj, -zt, z])
                    clauses.append([-z, y[t]])
                    byr[t].append(z)
    for r in range(1, m):
        if byr[r]: clauses.append([-y[r]] + byr[r])
        else: clauses.append([-y[r]])
    ys = [y[r] for r in range(1, m)]
    negy = [-z for z in ys]
    if T > len(ys): return None, 'T>m-1'
    nxt = seq_at_most(negy, len(ys) - T, nxt, clauses)
    if include_kunz:
        for i in range(1, m):
            for j in range(i, m):
                t = (i + j) % m
                if t == 0: continue
                eps = 1 if i + j >= m else 0
                bi, bj, bt = b[i], b[j], b[t]
                for u in dom[i]:
                    if skip_trivial and u == 0: continue
                    ki = bi - u
                    for v in dom[j]:
                        if skip_trivial:
                            if v == 0: continue
                            if u <= 1 and v <= 1: continue
                        if i == j and u > v: continue
                        kj = bj - v
                        lhs = ki + kj + eps
                        for w in dom[t]:
                            kt = bt - w
                            if lhs < kt:
                                if i == j:
                                    if (i, u) == (t, w): clauses.append([])
                                    else: clauses.append([-var[(i, u)], -var[(t, w)]])
                                else:
                                    clauses.append([-var[(i, u)], -var[(j, v)], -var[(t, w)]])
    return (nxt - 1, clauses, var, y, dom, b), None

def solve_cnf(nv, clauses, timeout=30, scratch='.scratch', solver='cadical'):
    os.makedirs(scratch, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as td:
        f = os.path.join(td, 't.cnf')
        with open(f, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nv, len(clauses)))
            fh.write("\n".join(" ".join(map(str, cl)) + " 0" for cl in clauses)); fh.write("\n")
        try:
            if solver == 'cadical':
                p = subprocess.run(['cadical', '--quiet', f], capture_output=True, text=True, timeout=timeout)
            else:
                p = subprocess.run([solver, '--quiet', f], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None, 'timeout'
    out = p.stdout
    if 's SATISFIABLE' in out:
        model = set()
        for line in out.splitlines():
            if line.startswith('v '):
                for tok in line.split()[1:]:
                    x = int(tok)
                    if x > 0: model.add(x)
        return model, 'sat'
    if 's UNSATISFIABLE' in out:
        return None, 'unsat'
    return None, 'error'

def check_task_fast(lam, q, m, rho, T, timeout=30, include_kunz=True, solver='cadical'):
    res, reason = build_cnf_fast(lam, q, m, rho, T, include_kunz=include_kunz)
    if res is None:
        return dict(status='empty', reason=reason)
    nv, clauses, var, y, dom, b = res
    model, st = solve_cnf(nv, clauses, timeout=timeout, solver=solver)
    if st == 'sat':
        return dict(status='sat', nv=nv, nc=len(clauses))
    return dict(status=st, nv=nv, nc=len(clauses))
