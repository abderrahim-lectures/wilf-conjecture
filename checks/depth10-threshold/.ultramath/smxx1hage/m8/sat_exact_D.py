#!/usr/bin/env python3
"""Exact SAT encoding of: exists Kunz assignment with deficit partition
lambda at depth q, multiplicity m, rho, and at least T decomposable
nonzero Apery elements (D >= T).

Uses the exact decomposition equality w_i+w_j=w_r in k/d coordinates:
  k_r = b_r - d_r,  k_i+k_j+eps = k_r  (r=(i+j)%m != 0).
The encoding includes one-hot deficit domains, exact multiplicities,
d_{r*}=0, k_r>=1, and the D>=T cardinality constraint.  Full Kunz
inequalities are NOT imposed here (relaxation); UNSAT is therefore a
rigorous bound, SAT witnesses are checked separately.
"""
import os, subprocess, tempfile
from collections import Counter
from sat_feasible import _seq_at_most

def build_cnf_D(lam, q, m, rho, T):
    h = len(lam)
    rstar = m - 1 - rho
    if h > m - 1:
        return None
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam)
    vals = sorted(cnt.keys())
    allvals = vals + [0]
    if m - 1 - h < 1:
        return None
    clauses = []
    var = {}
    nxt = 1
    dom = {}
    for r in range(1, m):
        allowed = [v for v in allvals if b[r] - v >= 1]
        if (r == rstar) and (0 not in allowed):
            return None
        if r == rstar:
            allowed = [0]
        dom[r] = allowed
        for v in allowed:
            var[(r, v)] = nxt
            nxt += 1
        if not allowed:
            return None
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in dom[r]])
        for i in range(len(dom[r])):
            for j in range(i + 1, len(dom[r])):
                clauses.append([-var[(r, dom[r][i])], -var[(r, dom[r][j])]])
    # multiplicities of positive values over all residues (only allowed domains)
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c:
            return None
        nxt = _seq_at_most(len(lits), lits, c, nxt, clauses)
        neg = [-x for x in lits]
        nxt = _seq_at_most(len(neg), neg, len(neg) - c, nxt, clauses)
    # zero multiplicity is automatic (exactly one per residue and positives fixed)
    # y_r
    y = {}
    for r in range(1, m):
        y[r] = nxt
        nxt += 1
    byr = {r: [] for r in range(1, m)}
    # equality triples
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            for u in dom[i]:
                ki = b[i] - u
                for v in dom[j]:
                    if i == j and u != v:
                        continue
                    kj = b[j] - v
                    lhs = ki + kj + eps
                    # need w with b[t]-w = lhs  => w = b[t]-lhs
                    w = b[t] - lhs
                    if (t, w) not in var:
                        continue
                    z = nxt
                    nxt += 1
                    zi = var[(i, u)]
                    zj = var[(j, v)]
                    zt = var[(t, w)]
                    clauses.append([-z, zi])
                    clauses.append([-z, zj])
                    clauses.append([-z, zt])
                    clauses.append([-zi, -zj, -zt, z])
                    clauses.append([-z, y[t]])
                    byr[t].append(z)
    for r in range(1, m):
        if byr[r]:
            clauses.append([-y[r]] + byr[r])
        else:
            clauses.append([-y[r]])
    ys = [y[r] for r in range(1, m)]
    negy = [-z for z in ys]
    nxt = _seq_at_most(len(negy), negy, len(negy) - T, nxt, clauses)
    return nxt - 1, clauses, var, y, dom, b

def solve(nvars, clauses, timeout=None):
    os.makedirs('.scratch', exist_ok=True)
    with tempfile.TemporaryDirectory(dir='.scratch') as td:
        f = os.path.join(td, 'e.cnf')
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

def compute_D(q, m, rho, d):
    rstar = m - 1 - rho
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    k = {r: b[r] - d[r] for r in range(1, m)}
    w = {0: 0}
    for r in range(1, m):
        w[r] = r + m * k[r]
    dec = set()
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            r = s % m
            if r != 0 and s == w[r]:
                dec.add(r)
    return len(dec), dec, k, w

def check_D(lam, q, m, rho, T, timeout=None):
    res = build_cnf_D(lam, q, m, rho, T)
    if res is None:
        return None, 'empty'
    nv, clauses, var, y, dom, b = res
    model, status = solve(nv, clauses, timeout=timeout)
    if status != 'sat':
        return None, status
    inv = {v: k for k, v in var.items()}
    d = {}
    for x in model:
        if x in inv:
            r, v = inv[x]
            d[r] = v
    D, dec, k, w = compute_D(q, m, rho, d)
    return (d, D, dec), 'sat'

def max_D_any_rho(lam, q, m, T, timeout=None, verbose=False):
    """Return ('unsat_all', None) if for every rho no assignment has D>=T;
    otherwise list of (rho, d, D) witnesses."""
    wits = []
    stats = Counter()
    for rho in range(0, m - 1):
        res, st = check_D(lam, q, m, rho, T, timeout=timeout)
        stats[st] += 1
        if st == 'sat':
            wits.append((rho,) + res)
        if verbose and st not in ('sat', 'unsat'):
            print("     rho=%d -> %s" % (rho, st), flush=True)
    return wits, stats

if __name__ == '__main__':
    tests = [
        ((25, 24, 2, 2, 1, 1, 1, 1, 1), 26, 21, 15),
        ((25, 24, 2, 2, 2, 1, 1, 1, 1), 26, 21, 15),
    ]
    for lam, q, m, T in tests:
        import time
        t0 = time.time()
        wits, stats = max_D_any_rho(lam, q, m, T, timeout=300)
        print("lam=%s q=%d m=%d T=%d stats=%s wits=%d (%.1fs)" % (
            lam, q, m, T, dict(stats), len(wits), time.time() - t0), flush=True)
        for w in wits[:3]:
            print("   witness rho=%d D=%d" % (w[0], w[2]))
