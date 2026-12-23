#!/usr/bin/env python3
"""Exact optimized CNF engine for q=9, p_q=1 calls (m4, swarm smxz9scs6).

Base CNF: same X/one-hot, level-multiplicity, carry-form Kunz and exact
primitive-count constraints as prior m2 sat_exist.py, with the decomposability
encoding replaced by the exactly equivalent primitive-witness (PT) encoding:
  for each equality triple (r,s,u,v,w) with t=(r+s)%m, w=u+v+kappa in dom[t], w>=2:
      T_n -> X[r,u], X[s,v], X[t,w]                 (3 clauses)
      (-P[t,w], -X[r,u], -X[s,v], -X[t,w])          (P blocks equality; 1 clause)
  for each (t,w) with w>=2:
      (-X[t,w], P[t,w], OR_{n targeting (t,w)} T_n) (witness; 1 clause)
  P[t,w] -> X[t,w]
  exactly rem P among 2<=w<=q-1; exactly pq P among w=q.
All arithmetic integer; SAT via PySAT. No floating point in any assertion.

Allocation-refined gates: one shared full-equivalence unary counter per
(level v, H-literals) with selector-gated equality at the counter outputs
(equisatisfiable with prior m2 sat_alloc.solve_call_single per-allocation
gated sequential-counter CNF, verified exhaustively on small instances).

Vendor files in ../vendor are unmodified copies of the prior m2 package
(see vendor/SHA256SUMS).
"""
import os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
VENDOR = HERE
if VENDOR not in sys.path:
    sys.path.insert(0, VENDOR)
import sat_realise as sr
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

class CNFFast:
    __slots__ = ('nv', 'clauses')
    def __init__(self):
        self.nv = 0
        self.clauses = []
    def newvar(self):
        self.nv += 1
        return self.nv
    def add(self, cl):
        self.clauses.append(cl)
    def at_most(self, lits, k):
        if k < 0:
            self.clauses.append([]); return
        if k >= len(lits):
            return
        enc = CardEnc.atmost(lits=lits, bound=k, top_id=self.nv,
                             encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        self.clauses.extend(enc.clauses)
    def at_least(self, lits, k):
        if k <= 0:
            return
        if k > len(lits):
            self.clauses.append([]); return
        enc = CardEnc.atleast(lits=lits, bound=k, top_id=self.nv,
                              encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv)
        self.clauses.extend(enc.clauses)
    def exactly(self, lits, k):
        self.at_most(lits, k); self.at_least(lits, k)


def build_cnf_pt(m, q, rho, lm, n, pq=1):
    """Build the exact PT base CNF. Returns (cnf, X, dom, rstar, eps) or None."""
    rstar, eps = sr.rho_params(m, rho)
    levels = sorted(lm)
    if sum(lm.values()) != m - 1:
        raise ValueError('level counts sum')
    p1ap = lm.get(1, 0)
    rem = n - (p1ap + 1)
    cnf = CNFFast()
    X = {}; dom = {}; Xrow = {}; dombit = {}
    for r in range(1, m):
        minlev = 1 + eps[r]
        d = [v for v in levels if minlev <= v <= q]
        if r == rstar:
            d = [v for v in d if v == q]
        if not d:
            return None
        dom[r] = d
        row = [0] * (q + 1)
        for v in d:
            cnf.nv += 1
            X[(r, v)] = cnf.nv
            row[v] = cnf.nv
        Xrow[r] = row
        bits = [False] * (q + 1)
        for v in d:
            bits[v] = True
        dombit[r] = bits
        lits = [row[v] for v in d]
        cnf.at_least(lits, 1)
        cnf.at_most(lits, 1)
    for v in levels:
        lits = [X[(r, v)] for r in range(1, m) if dombit[r][v]]
        if len(lits) < lm[v]:
            return None
        cnf.exactly(lits, lm[v])
    # pairs (r<=s) with target t != 0
    pairs = []
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0:
                continue
            delta = 1 if r + s >= m else 0
            kap = eps[t] + delta - eps[r] - eps[s]
            pairs.append((r, s, t, kap))
    clauses = cnf.clauses
    # P variables (for w>=2): P -> X
    P = {}
    for t in range(1, m):
        row = Xrow[t]
        for w in dom[t]:
            if w >= 2:
                cnf.nv += 1
                P[(t, w)] = cnf.nv
                clauses.append([-P[(t, w)], row[w]])
    # Kunz clauses + equality triples in one pass
    terms = {(t, w): [] for (t, w) in P}
    for r, s, t, kap in pairs:
        dr = dom[r]; dt = dom[t]; dtlast = dt[-1]
        Xr = Xrow[r]; rowt = Xrow[t]; bitt = dombit[t]
        if r == s:
            for u in dr:
                lim = u + u + kap
                Xru = Xr[u]
                if lim < dtlast:
                    for w in dt:
                        if w > lim:
                            clauses.append([-Xru, -rowt[w]])
                if lim <= q and lim >= 2 and bitt[lim]:
                    Xtw = rowt[lim]
                    cnf.nv += 1
                    T = cnf.nv
                    terms[(t, lim)].append(T)
                    clauses.append([-T, Xru])
                    clauses.append([-T, Xtw])
                    clauses.append([-P[(t, lim)], -Xru, -Xtw])
        else:
            ds = dom[s]; Xs = Xrow[s]
            dsmin = ds[0]
            for u in dr:
                lim0 = u + kap
                Xru = Xr[u]
                do_kunz = (lim0 + dsmin < dtlast)
                for v in ds:
                    lim = lim0 + v
                    if do_kunz and lim < dtlast:
                        Xsv = Xs[v]
                        for w in dt:
                            if w > lim:
                                clauses.append([-Xru, -Xsv, -rowt[w]])
                    if 2 <= lim <= q and bitt[lim]:
                        Xsv = Xs[v]
                        Xtw = rowt[lim]
                        cnf.nv += 1
                        T = cnf.nv
                        terms[(t, lim)].append(T)
                        clauses.append([-T, Xru])
                        clauses.append([-T, Xsv])
                        clauses.append([-T, Xtw])
                        clauses.append([-P[(t, lim)], -Xru, -Xsv, -Xtw])
    # witness clauses
    for (t, w), ps in terms.items():
        clauses.append([-Xrow[t][w], P[(t, w)]] + ps)
    mid = [P[(t, w)] for (t, w) in P if 2 <= w <= q - 1]
    ql = [P[(t, w)] for (t, w) in P if w == q]
    if rem < 0 or rem > len(mid):
        return None
    cnf.exactly(mid, rem)
    if pq < 0 or pq > len(ql):
        return None
    cnf.exactly(ql, pq)
    return cnf, X, dom, rstar, eps


def unary_counter(clauses, lits, Kmax, nv):
    """Full-equivalence unary counter S[i][j] <=> (>=j of first i lits)."""
    n = len(lits)
    K = min(Kmax, n)
    S = {}
    if K <= 0:
        return S, nv
    S[(1, 1)] = lits[0]
    for i in range(2, n + 1):
        xi = lits[i - 1]
        for j in range(1, min(i, K) + 1):
            A = S.get((i - 1, j))
            B = True if j == 1 else S.get((i - 1, j - 1))
            nv += 1
            C = nv
            S[(i, j)] = C
            cl = [-C, xi]
            if A is not None:
                cl.append(A)
            clauses.append(cl)
            if B is not True:
                cl = [-C, B]
                if A is not None:
                    cl.append(A)
                clauses.append(cl)
            cl = [-xi, C]
            if B is not True:
                cl.append(-B)
            clauses.append(cl)
            if A is not None:
                clauses.append([-A, C])
    return S, nv


def add_shared_alloc_gates(clauses, X, lm, rstar, m, allocs, nv):
    """Shared unary counters + selector-gated exact H-level counts."""
    levels = sorted(lm)
    sels = []
    Hlits = {}
    for v in levels:
        Hlits[v] = [X[(r, v)] for r in range(rstar + 1, m) if (r, v) in X]
    for hd in allocs:
        nv += 1
        sels.append(nv)
    for v in levels:
        lits = Hlits[v]
        vals = set(hd.get(v, 0) for hd in allocs)
        if len(vals) == 1:
            need = next(iter(vals))
            if need < 0 or need > len(lits):
                clauses.append([])
                continue
            if need > 0:
                enc = CardEnc.atleast(lits=lits, bound=need, top_id=nv,
                                      encoding=EncType.seqcounter)
                nv = max(nv, enc.nv)
                clauses.extend(enc.clauses)
            if need < len(lits):
                enc = CardEnc.atmost(lits=lits, bound=need, top_id=nv,
                                     encoding=EncType.seqcounter)
                nv = max(nv, enc.nv)
                clauses.extend(enc.clauses)
        else:
            maxh = max(vals)
            needmax = max((h + 1 if h < len(lits) else h) for h in vals)
            K = min(max(needmax, maxh), len(lits))
            if K <= 0:
                for x in lits:
                    clauses.append([-x])
                continue
            S, nv = unary_counter(clauses, lits, K, nv)
            for hd, sel in zip(allocs, sels):
                h = hd.get(v, 0)
                if h < 0 or h > len(lits):
                    clauses.append([-sel]); continue
                if h > 0:
                    if (len(lits), h) in S:
                        clauses.append([-sel, S[(len(lits), h)]])
                    else:
                        clauses.append([-sel])
                if h < len(lits):
                    j = h + 1
                    if (len(lits), j) in S:
                        clauses.append([-sel, -S[(len(lits), j)]])
    if sels:
        clauses.append(list(sels))
    return sels, nv


def build_call_clauses(m, q, rho, lm, n, aq, allocs):
    """Return (clauses, built, nv) or None if base CNF empty."""
    built = build_cnf_pt(m, q, rho, lm, n, pq=1)
    if built is None:
        return None
    cnf, X = built[0], built[1]
    clauses = cnf.clauses
    nv = cnf.nv
    rstar = m - 1 - rho
    sels, nv = add_shared_alloc_gates(clauses, X, lm, rstar, m, allocs, nv)
    return clauses, built, nv


def solve_call(m, q, rho, lm, n, aq, allocs, solver_name='glucose42'):
    """Exact solve. Returns ('empty',None,0,0) | ('unsat',None,nc,nv) |
    ('sat_model', (model, built, allocs), nc, nv)."""
    built_clauses = build_call_clauses(m, q, rho, lm, n, aq, allocs)
    if built_clauses is None:
        return 'empty', None, 0, 0
    clauses, built, nv = built_clauses
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        sat = s.solve()
        if sat:
            model = s.get_model()
            return 'sat_model', (model, built, allocs), len(clauses), nv
    return 'unsat', None, len(clauses), nv
