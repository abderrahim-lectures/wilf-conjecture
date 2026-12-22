#!/usr/bin/env python3
"""Exact CNF encoding and cadical wrapper for deficit-partition Kunz
realisability with D >= T.  All integer arithmetic."""
import os, subprocess, tempfile, hashlib
from collections import Counter
from lib_exact import adm, pair_data, partitions, b_match

def seq_at_most(lits, k, nxt, clauses):
    """Sinz sequential counter: at most k of lits true.  Returns next var."""
    n = len(lits)
    if k < 0:
        clauses.append([])
        return nxt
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

def build_cnf(lam, q, m, rho, T, include_kunz=True):
    """Return (nv, clauses, var, y, dom, b, empty_reason) or None/empty.
    Encodes: d_r in {0} U supp(lam), exact multiplicities, d_{r*}=0,
    k_r=b_r-d_r>=1, D>=T, and optionally full Kunz inequalities."""
    h = len(lam)
    rstar = m - 1 - rho
    if h > m - 1:
        return None, 'h>m-1'
    if m - 1 - h < 1:
        return None, 'z<1'
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    cnt = Counter(lam)
    vals = sorted(cnt.keys())
    allvals = vals + [0]
    clauses = []
    var = {}
    nxt = 1
    dom = {}
    for r in range(1, m):
        allowed = [v for v in allvals if b[r] - v >= 1]
        if r == rstar:
            if 0 not in allowed:
                return None, 'rstar_no_zero'
            allowed = [0]
        if not allowed:
            return None, 'domain_empty_r%d' % r
        dom[r] = allowed
        for v in allowed:
            var[(r, v)] = nxt
            nxt += 1
    # exactly one domain value per residue
    for r in range(1, m):
        clauses.append([var[(r, v)] for v in dom[r]])
        for i in range(len(dom[r])):
            for j in range(i + 1, len(dom[r])):
                clauses.append([-var[(r, dom[r][i])], -var[(r, dom[r][j])]])
    # exact multiplicities of each positive deficit value
    for v in vals:
        lits = [var[(r, v)] for r in range(1, m) if (r, v) in var]
        c = cnt[v]
        if len(lits) < c:
            return None, 'value_%d_mult_%d_avail_%d' % (v, c, len(lits))
        nxt = seq_at_most(lits, c, nxt, clauses)
        neg = [-x for x in lits]
        nxt = seq_at_most(neg, len(neg) - c, nxt, clauses)
    # decomposition indicators y_r
    y = {}
    for r in range(1, m):
        y[r] = nxt
        nxt += 1
    byr = {r: [] for r in range(1, m)}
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
                    w = b[t] - lhs  # d_t required for equality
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
    # D >= T  <=> at most (m-1 - T) of y_1..y_{m-1} are false
    ys = [y[r] for r in range(1, m)]
    negy = [-z for z in ys]
    if T > len(ys):
        return None, 'T>m-1'
    nxt = seq_at_most(negy, len(ys) - T, nxt, clauses)

    # ---- Svoray n>=5: at most h-5 positive-deficit positions may be targets ----
    zprim = {}
    for r in range(1, m):
        zr = nxt; nxt += 1
        zprim[r] = zr
        # zr -> y[r]
        clauses.append([-zr, y[r]])
        posvars = [var[(r, v)] for v in dom[r] if v > 0]
        if not posvars:
            clauses.append([-zr])
        else:
            clauses.append([-zr] + posvars)
            for xv in posvars:
                clauses.append([-y[r], -xv, zr])
    zs = [zprim[r] for r in range(1, m)]
    nxt = seq_at_most(zs, h - 5, nxt, clauses)

    # full Kunz inequalities k_t <= k_i + k_j + eps
    if include_kunz:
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
                                    if (i, u) == (t, w):
                                        clauses.append([])
                                    else:
                                        clauses.append([-var[(i, u)], -var[(t, w)]])
                                else:
                                    clauses.append([-var[(i, u)], -var[(j, v)], -var[(t, w)]])
    return (nxt - 1, clauses, var, y, dom, b), None

def solve_cnf(nv, clauses, timeout=30, scratch='.scratch'):
    os.makedirs(scratch, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as td:
        f = os.path.join(td, 't.cnf')
        with open(f, 'w') as fh:
            fh.write("p cnf %d %d\n" % (nv, len(clauses)))
            fh.write("\n".join(" ".join(map(str, cl)) + " 0" for cl in clauses))
            fh.write("\n")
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
    if 's UNSATISFIABLE' in out:
        return None, 'unsat'
    return None, 'error:%d:%s' % (p.returncode, out[:120].replace('\n', ' '))

def decode_and_check(model, var, q, m, rho, lam, T, include_kunz=True):
    """Decode model, verify exact multiplicities, Kunz, rho, D and W.
    Returns dict with d, k, D, W, ok, errors."""
    inv = {v: k for k, v in var.items()}
    d = {}
    for x in model:
        if x in inv:
            r, v = inv[x]
            d[r] = v
    errs = []
    for r in range(1, m):
        if r not in d:
            # default? choose first allowed? model may omit false; decode uniquely
            pass
    # Reconstruct each residue's value from model or domain: exactly-one model
    # may not assign all positive literals? cadical outputs complete model; but
    # ensure: for each r, find value whose var in model.
    dd = {}
    for r in range(1, m):
        found = [v for (rr, v), x in inv.items() if False]
    # faster: build inv by residue
    byr = {}
    for (r, v), x in var.items():
        byr.setdefault(r, []).append((v, x))
    for r in range(1, m):
        got = [v for v, x in byr[r] if x in model]
        if len(got) != 1:
            errs.append('residue_%d_got_%s' % (r, got))
            if got:
                dd[r] = got[0]
            else:
                # fallback: pick first domain
                dd[r] = byr[r][0][0]
        else:
            dd[r] = got[0]
    rstar = m - 1 - rho
    b = [0] * m
    for r in range(1, m):
        b[r] = q if r <= rstar else q - 1
    # multiplicities
    mult = Counter(dd[r] for r in range(1, m) if dd[r] > 0)
    lamc = Counter(lam)
    if mult != lamc:
        errs.append('mult_mismatch')
    if dd.get(rstar) != 0:
        errs.append('rstar_nonzero')
    k = {r: b[r] - dd[r] for r in range(1, m)}
    if any(k[r] < 1 for r in range(1, m)):
        errs.append('k_nonpositive')
    # Kunz check
    if include_kunz:
        for i in range(1, m):
            for j in range(i, m):
                t = (i + j) % m
                if t == 0:
                    continue
                eps = 1 if i + j >= m else 0
                if k[i] + k[j] + eps < k[t]:
                    errs.append('kunz_%d_%d_%d' % (i, j, t))
                    break
            if errs and errs[-1].startswith('kunz'):
                break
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
    W = m * (sum(lam)) + rho - D * (q + sum(lam))
    ok = (not errs) and D >= T and W < 0
    return dict(d=dd, k=k, D=D, W=W, T=T, ok=ok, errors=errs)

def check_task(lam, q, m, rho, T, timeout=30, include_kunz=True):
    """Run one exact SAT task.  Returns record dict."""
    res, reason = build_cnf(lam, q, m, rho, T, include_kunz=include_kunz)
    if res is None:
        return dict(status='empty', reason=reason, kind='kunz' if include_kunz else 'relax')
    nv, clauses, var, y, dom, b = res
    model, st = solve_cnf(nv, clauses, timeout=timeout)
    kind = 'kunz' if include_kunz else 'relax'
    if st == 'unsat':
        return dict(status='unsat', kind=kind, nvars=nv, nclauses=len(clauses))
    if st == 'sat':
        chk = decode_and_check(model, var, q, m, rho, lam, T, include_kunz=include_kunz)
        return dict(status='sat', kind=kind, nvars=nv, nclauses=len(clauses), check=chk)
    return dict(status=st, kind=kind, nvars=nv, nclauses=len(clauses))

if __name__ == '__main__':
    import sys, time
    # benchmark a few tasks from q=4,5 L=20
    from lib_exact import layer_stats
    for q, L in [(4,20),(5,20)]:
        st = layer_stats(q, L)
        rows = st['pairs_neg']
        print('=== benchmark q,L', q, L, 'rows', len(rows))
        t0 = time.time(); n = 0
        from collections import Counter
        c = Counter()
        for lam, m, T, B, Bm in rows[:40]:
            rho = 0
            rec = check_task(lam, q, m, rho, T, timeout=10, include_kunz=True)
            c[rec['status']] += 1
            n += 1
        print('first 40 rows rho=0:', dict(c), 'time %.2fs' % (time.time()-t0))
