#!/usr/bin/env python3
"""
Exact Kunz-coordinate SAT test for a fixed (q,t,m,rho) and deficit multiset.
Searches for a valid Kunz vector with D >= K (i.e. D(q+Delta) > m*Delta+rho).
All arithmetic exact integers; CNF solved by pysat Cadical195.

Run: python3 sat_kunz_resid.py q t m K 'A1,A2,...' 'mu1,mu2,...'
"""
import sys
from collections import Counter
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from scan_k2df import admissible

def build_cnf(q, t, m, rho, A, mu, K, forced_d=None):
    lam = [q - a for a in A] + list(mu)
    h = len(lam)
    mult = Counter(lam)
    values = sorted(mult.keys() | {0})
    zero_mult = m - 1 - h
    assert zero_mult >= 0
    assert zero_mult == (m - 1 - sum(mult.values()))
    rstar = m - 1 - rho
    nv = len(values)
    # variable ids
    x = {}  # (r,v)->id
    nid = 0
    def new():
        nonlocal nid
        nid += 1
        return nid
    for r in range(1, m):
        for v in values:
            x[(r, v)] = new()
    cl = []
    if forced_d is not None:
        for r in range(1, m):
            assert forced_d[r] in values
            cl.append([x[(r, forced_d[r])]])
    # exactly one value per residue
    for r in range(1, m):
        cl.append([x[(r, v)] for v in values])
        for i in range(nv):
            for j in range(i + 1, nv):
                cl.append([-x[(r, values[i])], -x[(r, values[j])]])
    # exact multiplicities (including zero)
    for v in values:
        cnt = zero_mult if v == 0 else mult[v]
        lits = [x[(r, v)] for r in range(1, m)]
        if cnt == 0:
            for l in lits: cl.append([-l])
        elif cnt < len(lits):
            enc = CardEnc.equals(lits=lits, bound=cnt, top_id=nid, encoding=EncType.seqcounter)
            cl.extend(enc.clauses)
            nid = max(nid, enc.nv)
    # d_{r*} = 0
    cl.append([x[(rstar, 0)]])
    # deficit <= b_r
    def bval(r):
        return q if r <= rstar else q - 1
    for r in range(1, m):
        for v in values:
            if v > bval(r):
                cl.append([-x[(r, v)]])
    # delta bits
    delta = [0] * m
    for r in range(1, m):
        delta[r] = 1 if r > rstar else 0
    # full Kunz inequalities
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            eta = delta[i] + delta[j] - delta[r] - eps
            if i == j:
                for a in values:
                    for c in values:
                        if c < 2 * a - q + eta:
                            cl.append([-x[(i, a)], -x[(r, c)]])
            else:
                for a in values:
                    for b in values:
                        for c in values:
                            if c < a + b - q + eta:
                                cl.append([-x[(i, a)], -x[(j, b)], -x[(r, c)]])
    # decomposability variables
    dec = {r: new() for r in range(1, m)}
    reps_by_r = {r: [] for r in range(1, m)}
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            eta = delta[i] + delta[j] - delta[r] - eps
            # equality: c = a + b - q + eta
            for a in values:
                for b in values:
                    if i == j and a != b:
                        continue
                    c = a + b - q + eta
                    if c not in values:
                        continue
                    z = new()
                    reps_by_r[r].append(z)
                    cl.append([-z, x[(i, a)]])
                    cl.append([-z, x[(j, b)]])
                    cl.append([-z, x[(r, c)]])
                    cl.append([-z, dec[r]])
    # exact Dec_r -> at least one rep; if no reps, Dec_r false
    for r in range(1, m):
        if reps_by_r[r]:
            cl.append([-dec[r]] + reps_by_r[r])
        else:
            cl.append([-dec[r]])
    # D >= K
    if K > 0:
        enc = CardEnc.atleast(lits=[dec[r] for r in range(1, m)], bound=K,
                              top_id=nid, encoding=EncType.seqcounter)
        cl.extend(enc.clauses)
        nid = max(nid, enc.nv)
    return cl, nid

def solve(q, t, m, rho, A, mu, K, save_cnf=None):
    cl, nid = build_cnf(q, t, m, rho, A, mu, K)
    if save_cnf:
        with open(save_cnf, 'w') as f:
            f.write(f"p cnf {nid} {len(cl)}\n")
            for c in cl:
                f.write(' '.join(map(str, c)) + ' 0\n')
    with Cadical195(bootstrap_with=cl) as solver:
        sat = solver.solve()
        model = solver.get_model() if sat else None
    return sat, model, cl, nid

def main():
    if len(sys.argv) < 8:
        print(__doc__); return 1
    q = int(sys.argv[1]); t = int(sys.argv[2]); m = int(sys.argv[3]); K = int(sys.argv[4])
    A = tuple(int(x) for x in sys.argv[5].split(',') if x.strip())
    mu = tuple(int(x) for x in sys.argv[6].split(',') if x.strip()) if sys.argv[6] != '-' else ()
    # optional rho single or 'all'
    rhospec = sys.argv[7]
    rhos = range(0, m - 1) if rhospec == 'all' else [int(rhospec)]
    for rho in rhos:
        sat, model, cl, nid = solve(q, t, m, rho, A, mu, K)
        print(f"q={q} t={t} m={m} rho={rho} A={A} mu={mu} K={K}: "
              f"{'SAT' if sat else 'UNSAT'} (vars={nid} clauses={len(cl)})")
        if sat:
            # decode assignment
            lam = [q - a for a in A] + list(mu)
            mult = Counter(lam); values = sorted(mult.keys() | {0})
            pos = {}
            for (r, v), vid in []: pass
            # need variable map; rebuild quickly not returned; skip detailed here
            return 2
    return 0

if __name__ == '__main__':
    sys.exit(main())
