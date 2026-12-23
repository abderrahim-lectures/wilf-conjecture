#!/usr/bin/env python3
"""Exact allocation-refined incremental solver for q=9 p_q=1 calls.

For fixed (m,rho,level multiplicities,n,pq=1):
1. Enumerate admissible allocations h_u=|R_u cap H| (u=2..9) satisfying the
   sound necessary conditions
     (a) region target-capacity bound regionbound.allocation_ok, and
     (b) old capped pair bound P(h) >= alpha_q (every decomposable level-9
         residue needs a distinct potential pair).
   If no allocation survives, the call is killed without SAT.
2. Build the exact carry-form CNF once (slackk for slack<=slack_max,
   sat_exist otherwise).  Add, for each surviving allocation h, a fresh
   selector s_h and gated exact-cardinality constraints fixing
   |{r in H : l_r = u}| = h_u for u=2..9.
3. Solve the base formula with assumption s_h for each h in turn using an
   incremental solver; learned clauses are reused.  All h partitions the
   possible solution space, so UNSAT under every assumption proves UNSAT.

Every assertion uses exact integers; SAT models are decoded and checked by
sat_realise.check_semigroup before acceptance.
"""
import itertools
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import pairbound as pb
import regionbound as rb
import sat_exist as se
import sat_slackk as sk
import sat_realise as sr


def get_allocations(n, m, rho, aq, caps=None, region_kdc=False):
    """Return list of h dicts satisfying sound necessary conditions."""
    if caps is None:
        caps = rb.region_caps_split(m, rho)
    n9 = n[9]
    rstar = m - 1 - rho
    A_lo, A_hi, B_lo, B_hi = pb.region_caps(rstar, rho)
    allocs = []
    for hs in itertools.product(*[range(n[u] + 1) for u in range(2, 9)]):
        s = sum(hs)
        h9 = rho - s
        if h9 < 0 or h9 > n9 - 1:
            continue
        hd = {1: 0, 2: hs[0], 3: hs[1], 4: hs[2], 5: hs[3],
              6: hs[4], 7: hs[5], 8: hs[6], 9: h9}
        if not rb.allocation_ok(n, hd, caps, n9):
            continue
        l, LL8, LL9, LH9, HH9, HH10 = rb.raw_components(n, hd)
        Pcaps = (min(LL8, A_hi) + min(LL9, A_lo) + LH9
                 + min(HH9, B_hi) + min(HH10, B_lo))
        if Pcaps < aq:
            continue
        allocs.append(hd)
    return allocs


def _add_exactly_gated(clauses, lits, need, sel, nv):
    if need < 0 or need > len(lits):
        clauses.append([-sel]); return nv
    if need < len(lits):
        enc = CardEnc.atmost(lits=lits, bound=need, top_id=nv,
                             encoding=EncType.seqcounter)
        nv = enc.nv
        for cl in enc.clauses:
            clauses.append([-sel] + list(cl))
    if need > 0:
        enc = CardEnc.atleast(lits=lits, bound=need, top_id=nv,
                              encoding=EncType.seqcounter)
        nv = enc.nv
        for cl in enc.clauses:
            clauses.append([-sel] + list(cl))
    return nv


def solve_call_allocs(m, q, rho, lm, n, pq, aq, slack, allocs,
                      solver_name='cadical195', slack_max=4):
    """Return ('empty'|'lib'|'unsat'|'sat_model', info).

    'lib' means base CNF build returned None (pre-SAT empty).
    'sat_model' returns (model, built, alloc).
    """
    if slack <= slack_max:
        built = sk.build_cnf_slackk(m, q, rho, lm, n, pq=pq, slack=slack)
    else:
        built = se.build_cnf_exist(m, q, rho, lm, n, pq=pq)
    if built is None:
        return 'empty', None
    cnf, X = built[0], built[1]
    clauses = list(cnf.clauses)
    nv = cnf.nv
    rstar = m - 1 - rho
    sels = []
    for hd in allocs:
        sel = nv + 1; nv += 1; sels.append(sel)
        for v in sorted(lm):
            lits = [X[(r, v)] for r in range(rstar + 1, m) if (r, v) in X]
            need = hd.get(v, 0)
            nv = _add_exactly_gated(clauses, lits, need, sel, nv)
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        sat_models = []
        for hd, sel in zip(allocs, sels):
            if s.solve(assumptions=[sel]):
                model = s.get_model()
                return 'sat_model', (model, built, hd)
        return 'unsat', None


def solve_call_single(m, q, rho, lm, n, pq, aq, slack, allocs,
                      solver_name='cadical195', slack_max=4):
    """Single-selector exact CNF: add selector s_h -> exact H-level counts
    h_u, and the clause (OR_h s_h).  Equisatisfiable with the full CNF
    restricted to surviving allocations; returns ('empty'|'unsat'|'sat_model', info)."""
    if slack <= slack_max:
        built = sk.build_cnf_slackk(m, q, rho, lm, n, pq=pq, slack=slack)
    else:
        built = se.build_cnf_exist(m, q, rho, lm, n, pq=pq)
    if built is None:
        return 'empty', None
    cnf, X = built[0], built[1]
    clauses = list(cnf.clauses)
    nv = cnf.nv
    rstar = m - 1 - rho
    sels = []
    for hd in allocs:
        sel = nv + 1; nv += 1; sels.append(sel)
        for v in sorted(lm):
            lits = [X[(r, v)] for r in range(rstar + 1, m) if (r, v) in X]
            nv = _add_exactly_gated(clauses, lits, hd.get(v, 0), sel, nv)
    clauses.append(list(sels))
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        if s.solve():
            model = s.get_model()
            return 'sat_model', (model, built, allocs)
        return 'unsat', None
