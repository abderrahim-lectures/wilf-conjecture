#!/usr/bin/env python3
"""Independent exact Kunz CNF encoder/decoder and cadical interface.

For fixed (lam, q, m, rho, T):
  variables x_{r,v}: deficit d_r = v (v in support(lam) union {0},
                     v <= b_r-1; d_{r*}=0 with r*=m-1-rho);
  exactly one value per residue r in 1..m-1;
  exact multiplicity of every positive part v of lam;
  full Kunz inequalities k_i+k_j+eps >= k_t (t=(i+j) mod m != 0);
  y_t <-> exists (i,j) with w_i+w_j=w_t (exact integer equality);
  at least T of the y_t are true (D>=T).
All arithmetic exact ints.  SAT is cadical via temporary CNF file.
"""
import os
import subprocess
import tempfile
from collections import Counter
import lib_indep as LI


def at_most_k(lits, k, nxt, clauses):
    """Sinz sequential at-most-k encoding for literals lits.
    Appends clauses; returns next free variable index."""
    n = len(lits)
    if k < 0:
        clauses.append([])
        return nxt
    if k >= n:
        return nxt
    if k == 0:
        for x in lits:
            clauses.append([-x])
        return nxt
    # n >= 2, 1 <= k < n
    s = [[nxt + i * k + j for j in range(k)] for i in range(n - 1)]
    nxt += (n - 1) * k
    add = clauses.append
    add([-lits[0], s[0][0]])
    for j in range(1, k):
        add([-s[0][j]])
    for i in range(1, n - 1):
        add([-lits[i], s[i][0]])
        add([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            add([-lits[i], -s[i - 1][j - 1], s[i][j]])
            add([-s[i - 1][j], s[i][j]])
        add([-lits[i], -s[i - 1][k - 1]])
    add([-lits[n - 1], -s[n - 2][k - 1]])
    return nxt


def build_kunz_cnf(lam, q, m, rho, T):
    """Return ('empty', reason) or ('cnf', nvars, clauses, meta)."""
    h = len(lam)
    rstar = m - 1 - rho
    if not (1 <= rstar <= m - 1):
        return ('empty', 'bad_rstar')
    if h > m - 2:
        return ('empty', 'h>m-2')
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam)
    vals = sorted(cnt)
    allvals = sorted(set(vals) | {0})
    dom = {}
    var = {}
    nxt = 1
    clauses = []
    for r in range(1, m):
        if r == rstar:
            allowed = [0]
        else:
            allowed = [v for v in allvals if b[r] - v >= 1]
        if not allowed:
            return ('empty', 'empty_domain')
        dom[r] = allowed
        for v in allowed:
            var[(r, v)] = nxt
            nxt += 1
    # exactly one value per residue
    for r in range(1, m):
        dr = dom[r]
        clauses.append([var[(r, v)] for v in dr])
        for i in range(len(dr)):
            for j in range(i + 1, len(dr)):
                clauses.append([-var[(r, dr[i])], -var[(r, dr[j])]])
    # exact multiplicities of positive values
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c:
            return ('empty', 'mult_too_large')
        nxt = at_most_k(lits, c, nxt, clauses)
        nxt = at_most_k([-x for x in lits], len(lits) - c, nxt, clauses)
    # full Kunz inequalities
    for i in range(1, m):
        bi = b[i]
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            bj, bt = b[j], b[t]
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
                                clauses.append([-var[(i, u)], -var[(t, w)]])
                            else:
                                clauses.append([-var[(i, u)], -var[(j, v)], -var[(t, w)]])
    # decomposition equality indicators z and residue indicators y
    y = {}
    for r in range(1, m):
        y[r] = nxt
        nxt += 1
    byr = {r: [] for r in range(1, m)}
    for i in range(1, m):
        bi = b[i]
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            bj, bt = b[j], b[t]
            for u in dom[i]:
                ki = bi - u
                for v in dom[j]:
                    if i == j and u != v:
                        continue
                    kj = bj - v
                    lhs = ki + kj + eps
                    w = bt - lhs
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
    if T > len(ys):
        return ('empty', 'T_gt_m_minus_1')
    if sum(1 for r in range(1, m) if byr[r]) < T:
        return ('empty', 'potential_targets_lt_T')
    nxt = at_most_k([-yy for yy in ys], len(ys) - T, nxt, clauses)
    nvars = nxt - 1
    meta = {'var': var, 'y': y, 'dom': dom, 'b': b}
    return ('cnf', nvars, clauses, meta)


def write_cnf(path, nvars, clauses):
    with open(path, 'w') as fh:
        fh.write("p cnf %d %d\n" % (nvars, len(clauses)))
        for cl in clauses:
            fh.write(" ".join(str(x) for x in cl))
            fh.write(" 0\n")


def solve_cnf_text(nvars, clauses, timeout=300, tmpbase=None):
    """Run cadical on CNF; return (status, model_set_or_None)."""
    td = None
    try:
        td = tempfile.TemporaryDirectory(dir=tmpbase) if tmpbase else tempfile.TemporaryDirectory()
        path = os.path.join(td.name, 'task.cnf')
        write_cnf(path, nvars, clauses)
        try:
            p = subprocess.run(['cadical', '--quiet', path],
                               capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return ('timeout', None)
        out = p.stdout
        if 's SATISFIABLE' in out:
            model = set()
            for line in out.splitlines():
                if line.startswith('v '):
                    for tok in line.split()[1:]:
                        x = int(tok)
                        if x > 0:
                            model.add(x)
            return ('sat', model)
        if 's UNSATISFIABLE' in out:
            return ('unsat', None)
        return ('error', None)
    finally:
        if td is not None:
            td.cleanup()


def decode_and_check(model, meta, q, m, rho, lam, T):
    """Independently decode a SAT model and verify all semigroup constraints."""
    var = meta['var']
    dom = meta['dom']
    b = meta['b']
    inv = {v: k for k, v in var.items()}
    d = {}
    for x in model:
        if x in inv:
            r, v = inv[x]
            if r in d:
                return (False, None, None, d, "duplicate residue value")
            d[r] = v
    if len(d) != m - 1:
        return (False, None, None, d, "missing residue")
    for r in range(1, m):
        if d[r] not in dom[r]:
            return (False, None, None, d, "domain violation")
    rstar = m - 1 - rho
    if d.get(rstar) != 0:
        return (False, None, None, d, "rstar nonzero")
    if Counter(d[r] for r in range(1, m) if d[r] > 0) != Counter(lam):
        return (False, None, None, d, "multiplicity mismatch")
    k = {r: b[r] - d[r] for r in range(1, m)}
    for r in range(1, m):
        if k[r] < 1:
            return (False, None, None, d, "k<1")
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[t]:
                return (False, None, None, d, "Kunz inequality failed")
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
    D = len(dec)
    Delta = sum(lam)
    c = q * m - rho
    e = m - D
    Lval = q + Delta
    W = e * Lval - c
    ok = (D >= T)
    return (ok, D, W, d, None if ok else "D<T")
