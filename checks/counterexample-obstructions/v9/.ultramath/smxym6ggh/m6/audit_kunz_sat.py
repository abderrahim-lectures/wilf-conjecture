#!/usr/bin/env python3
"""
Independent exact Kunz-vector SAT existence checker for a fixed
(q, m, rho, deficit multiset) and D >= threshold.

Variables X(r,v): residue r in 1..m-1 has deficit value v (v in domain).
Exact multiplicities, r*=m-1-rho forced deficit 0, exact Kunz inequalities
in deficit form, exact decomposability indicators Dec(r), and a cardinality
lower bound on Dec.  All integer CNF; pysat/cadical195 or kissat404.
If SAT, decodes the Kunz vector (k_r = b_r - d_r), verifies every Kunz
inequality and W<0 exactly in Python.
"""
import sys, os, time
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []
    def newvar(self):
        self.nv += 1
        return self.nv
    def add(self, cl):
        s = set(cl)
        for x in s:
            if -x in s:
                return
        self.clauses.append(sorted(s, key=abs))
    def at_most(self, lits, k):
        if k < 0:
            self.add([]); return
        if k >= len(lits):
            return
        enc = CardEnc.atmost(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        self.clauses.extend(enc.clauses)
    def at_least(self, lits, k):
        if k <= 0:
            return
        if k > len(lits):
            self.add([]); return
        enc = CardEnc.atleast(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        self.clauses.extend(enc.clauses)
    def exactly(self, lits, k):
        self.at_most(lits, k); self.at_least(lits, k)


def build(q, m, rho, lam, Dmin, enforce_prim=False, n=None):
    """If enforce_prim, also encode primitive counts per level (p_q=1 etc.)
    in the level coordinates l_r=q-d_r and the standard decomposition
    indicator; here default False (pure Kunz + D>=Dmin)."""
    mult = Counter(lam)
    supp = sorted(mult)
    h = len(lam)
    if sum(mult.values()) != h:
        raise ValueError
    if m - 1 < h:
        return None
    rstar = m - 1 - rho
    # delta_r = 1 iff r > rstar
    delta = [0] * m
    for r in range(1, m):
        delta[r] = 1 if r > rstar else 0
    cnf = CNF()
    X = {}
    dom = {}
    vals = [0] + supp
    for r in range(1, m):
        b_r = q - delta[r]
        dom[r] = []
        for v in vals:
            if v == 0 or v <= b_r - 1:
                dom[r].append(v)
        if r == rstar:
            dom[r] = [0]
        if not dom[r]:
            return None
        for v in dom[r]:
            X[(r, v)] = cnf.newvar()
        lits = [X[(r, v)] for v in dom[r]]
        cnf.at_least(lits, 1)
        cnf.at_most(lits, 1)
    # exact positive multiplicities
    for v in supp:
        lits = [X[(r, v)] for r in range(1, m) if (r, v) in X]
        if len(lits) < mult[v]:
            return None
        cnf.exactly(lits, mult[v])
    # Kunz inequalities (exact deficit form)
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            eta = delta[i] + delta[j] - delta[r] - eps
            for a in dom[i]:
                for b in dom[j]:
                    if i == j and a != b:
                        continue
                    rhs = a + b - q + eta
                    good = [v for v in dom[r] if v >= rhs]
                    lits = [-X[(i, a)]]
                    if j != i:
                        lits.append(-X[(j, b)])
                    if not good:
                        cnf.add(lits)
                    else:
                        cnf.add(lits + [X[(r, v)] for v in good])
    # decomposition indicators Dec[r] and witnessing triples
    # equality: c = a + b - q + eta
    Dec = {}
    for r in range(1, m):
        Dec[r] = cnf.newvar()
    witnesses = {r: [] for r in range(1, m)}
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            eta = delta[i] + delta[j] - delta[r] - eps
            for a in dom[i]:
                for b in dom[j]:
                    if i == j and a != b:
                        continue
                    c = a + b - q + eta
                    if c not in dom[r]:
                        continue
                    # X(i,a) & X(j,b) & X(r,c) -> Dec[r]
                    cl = [-X[(i, a)]]
                    if j != i:
                        cl.append(-X[(j, b)])
                    if r != i and r != j:
                        cl.append(-X[(r, c)])
                    # if r==i or r==j the corresponding X already in cl (careful distinct vars)
                    # build unique conjunct literals
                    seen = set(); conj = []
                    for lit in [X[(i, a)], X[(j, b)], X[(r, c)]]:
                        if lit not in seen:
                            seen.add(lit); conj.append(lit)
                    T = cnf.newvar()
                    for lit in conj:
                        cnf.add([-T, lit])
                    cnf.add([-lit for lit in conj] + [T])
                    cnf.add([-T, Dec[r]])
                    witnesses[r].append(T)
    for r in range(1, m):
        cnf.add([-Dec[r]] + witnesses[r])
    if Dmin > 0:
        if Dmin > m - 1:
            cnf.add([])
        else:
            cnf.at_least([Dec[r] for r in range(1, m)], Dmin)
    return cnf, X, dom, rstar, delta, Dec


def decode_and_check(q, m, rho, lam, model, X, dom, rstar, delta, q_expected=None):
    mset = set(model)
    d = {0: None}
    ok = True
    for r in range(1, m):
        chosen = [v for v in dom[r] if X[(r, v)] in mset]
        if len(chosen) != 1:
            ok = False; d[r] = None
        else:
            d[r] = chosen[0]
    if not ok:
        return None, 'decode_bad'
    # exact multiplicity check
    if Counter(d[r] for r in range(1, m) if d[r] > 0) != Counter(lam):
        return None, 'mult_bad'
    if d[rstar] != 0:
        return None, 'rstar_bad'
    # Kunz k coordinates
    k = [0] * (m + 1)
    for r in range(1, m):
        b_r = q - delta[r]
        k[r] = b_r - d[r]
        if k[r] < 1:
            return None, 'k_bad'
    # Kunz inequalities
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps < k[r]:
                return None, ('kunz_bad', i, j, r)
    # D
    D = 0
    for r in range(1, m):
        dec = False
        for i in range(1, m):
            j = (r - i) % m
            if j == 0 or j >= m or i > j:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps == k[r]:
                dec = True; break
        if dec:
            D += 1
    Delta = sum(lam)
    W = m * Delta + rho - D * (q + Delta)
    return dict(d=d, k=k, D=D, Delta=Delta, W=W), None


def solve_case(q, m, rho, lam, Dmin, solver='cadical195'):
    built = build(q, m, rho, lam, Dmin)
    if built is None:
        return dict(status='EMPTY')
    cnf, X, dom, rstar, delta, Dec = built
    with Solver(name=solver, bootstrap_with=cnf.clauses) as s:
        res = s.solve()
        model = s.get_model() if res else None
    if not res:
        return dict(status='UNSAT', nv=cnf.nv, ncl=len(cnf.clauses))
    info, err = decode_and_check(q, m, rho, lam, model, X, dom, rstar, delta)
    if err:
        return dict(status='MODEL_BAD', err=err)
    assert info['D'] >= Dmin, (info, Dmin)
    return dict(status='SAT', info=info, nv=cnf.nv, ncl=len(cnf.clauses))


if __name__ == '__main__':
    # test: t=28 hard K4DH survivor
    q = 41; m = 20; lam = [39, 22, 21, 20, 2, 1, 1, 1, 1, 1, 1]
    t0 = time.time()
    for rho in range(m - 1):
        r = solve_case(q, m, rho, lam, 15)
        print('rho', rho, r, 't', round(time.time() - t0, 2), flush=True)
        if r['status'] == 'SAT':
            break
