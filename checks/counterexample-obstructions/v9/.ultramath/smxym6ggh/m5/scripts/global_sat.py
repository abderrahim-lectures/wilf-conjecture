#!/usr/bin/env python3
"""Independent GLOBAL adversarial SAT search for a Wilf counterexample.

Searches ALL numerical semigroups with given multiplicity m, depth q=9,
residue rho, Delta=9? no Delta=|L|-q = 41, p_q=1, and W<0, without using the
formal partition/hit classification.

Exact integer CNF encoded via pysat/cadical195.
Levels l_r = k_r + eps_r in [1+eps_r, q]; deficits d_r = q - l_r >= 0;
sum d_r = Delta; carry-form Kunz inequalities; primitive = not decomposable.
"""
from collections import Counter
import sys, time, json
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

Q = 9

class CNF:
    def __init__(self):
        self.nv = 0; self.clauses = []
    def newvar(self):
        self.nv += 1; return self.nv
    def add(self, cl):
        s = set(cl)
        for x in list(s):
            if -x in s: return
        self.clauses.append(sorted(s, key=abs))
    def at_most(self, lits, k):
        if k < 0: self.add([]); return
        if k >= len(lits): return
        enc = CardEnc.atmost(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv); self.clauses.extend(enc.clauses)
    def at_least(self, lits, k):
        if k <= 0: return
        if k > len(lits): self.add([]); return
        enc = CardEnc.atleast(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, enc.nv); self.clauses.extend(enc.clauses)
    def exactly(self, lits, k):
        self.at_most(lits, k); self.at_least(lits, k)

def rho_params(m, rho):
    rstar = m - 1 - rho
    eps = [0]*m
    for r in range(1, m):
        eps[r] = 1 if r > rstar else 0
    return rstar, eps

def kappa(r, s, eps):
    m = len(eps); t = (r + s) % m
    delta = 1 if r + s >= m else 0
    return eps[t] + delta - eps[r] - eps[s]

def build_global_cnf(m, rho, Delta=41, pq=1, max_e=None, q=Q):
    """SAT formula for valid Kunz vector with depth q, rho, sum deficits=Delta,
       p_q=pq and #primitive nonzero Apery <= max_e-1 (i.e. e<=max_e)."""
    rstar, eps = rho_params = (lambda mm, rr: (mm-1-rr, [0]+[1 if r>mm-1-rr else 0 for r in range(1,mm)]))(m, rho)
    cnf = CNF()
    X = {}; dom = {}
    for r in range(1, m):
        minlev = 1 + eps[r]
        dom[r] = list(range(minlev, q+1))
        for v in dom[r]:
            X[(r,v)] = cnf.newvar()
        lits = [X[(r,v)] for v in dom[r]]
        cnf.at_least(lits, 1); cnf.at_most(lits, 1)
    # force rstar level q
    if q not in dom[rstar]: return None
    cnf.add([X[(rstar,q)]])
    # sum deficits = Delta: d_r = q - l_r. Encode weighted sum via DP sequential.
    # states S[i][s] = prefix deficits sum = s (i residues processed)
    S = {}
    S[0] = {0: None}
    # simpler: use variable for each (i,s) reachable
    prev = {0: None}
    for i, r in enumerate(range(1, m)):
        cur = {}
        for s in prev:
            for v in dom[r]:
                s2 = s + (q - v)
                if s2 <= Delta and s2 not in cur:
                    cur[s2] = cnf.newvar()
        S[i+1] = cur
        # clauses: X[r,v] & S[i,s] -> S[i+1,s+d]
        for s in prev:
            outs = []
            for v in dom[r]:
                s2 = s + (q - v)
                lits = []
                if prev[s] is not None: lits.append(-prev[s])
                lits.append(-X[(r,v)])
                if s2 <= Delta:
                    lits.append(S[i+1][s2])
                    outs.append(S[i+1][s2])
                cnf.add(lits)
            if prev[s] is not None:
                if outs: cnf.add([-prev[s]] + outs)
                else: cnf.add([-prev[s]])
        prev = S[i+1]
    if Delta not in prev: return None
    # enforce final sum = Delta (all other states false)
    for s, var in prev.items():
        if s == Delta: cnf.add([var])
        else: cnf.add([-var])
    # carry-form Kunz inequalities
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0: continue
            kap = kappa(r, s, eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u > v: continue
                    w = u + v + kap
                    if w < 1: continue
                    # forbid l_t > w: for each W in dom[t] with W > w
                    for W in dom[t]:
                        if W > w:
                            lits = [-X[(r,u)]]
                            if s != r: lits.append(-X[(s,v)])
                            else:
                                if u != v: lits.append(-X[(s,v)])
                            lits.append(-X[(t,W)])
                            cnf.add(lits)
    # decomposition indicators
    Dec = {t: cnf.newvar() for t in range(1, m)}
    terms_for = {t: [] for t in range(1, m)}
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0: continue
            kap = kappa(r, s, eps)
            for u in dom[r]:
                for v in dom[s]:
                    if r == s and u > v: continue
                    w = u + v + kap
                    if w not in dom[t]: continue
                    lits = [X[(r,u)]]
                    if s != r: lits.append(X[(s,v)])
                    elif u != v: lits.append(X[(s,v)])
                    if t != r and t != s: lits.append(X[(t,w)])
                    seen=set(); conj=[]
                    for lit in lits:
                        if lit not in seen: seen.add(lit); conj.append(lit)
                    T = cnf.newvar(); terms_for[t].append(T)
                    for lit in conj: cnf.add([-T, lit])
                    cnf.add([-lit for lit in conj]+[T])
                    cnf.add([-T, Dec[t]])
    for t in range(1, m):
        cnf.add([-Dec[t]]+terms_for[t])
    Z = {}
    for r in range(1, m):
        z = cnf.newvar(); Z[r] = z
        cnf.add([-z, -Dec[r]])
        cnf.add([z, Dec[r]])
    prim = [Z[r] for r in range(1, m)]
    if max_e is not None:
        nprim_max = max_e - 1
        if nprim_max < 0: return None
        cnf.at_most(prim, nprim_max)
    # p_q = pq: among residues with level q, exactly pq are primitive
    Pl = {}
    for r in range(1, m):
        if q in dom[r]:
            p = cnf.newvar(); Pl[r] = p
            x = X[(r,q)]
            cnf.add([-p, x]); cnf.add([-p, Z[r]]); cnf.add([p, -x, -Z[r]])
        else:
            if pq > 0 and False: pass
    # Note: if q not in dom[r], p_q contribution 0; Pl absent
    plits = list(Pl.values())
    cnf.exactly(plits, pq)
    return cnf, X, dom, rstar, eps, Z

def decode_levels(model, X, dom, m):
    pos = set(x for x in model if x > 0)
    lev = {}
    for r in range(1, m):
        hits = [v for v in dom[r] if X[(r,v)] in pos]
        if len(hits) != 1: raise AssertionError((r, hits))
        lev[r] = hits[0]
    lev[0] = 0
    return lev

def raw_verify(m, rho, lev, q=Q, Delta=41):
    """Independent exact verification from level function; returns dict or raises."""
    rstar, eps = rho_params_simple(m, rho)
    assert lev[0] == 0
    assert 1 <= lev[rstar] <= q and lev[rstar] == q, "rstar level"
    k = [0]*m
    for r in range(1, m):
        assert 1 + eps[r] <= lev[r] <= q
        k[r] = lev[r] - eps[r]
        assert k[r] >= 1
    # Kunz inequalities in k coordinates: k_t <= k_r + k_s + delta
    for r in range(1, m):
        for s in range(r, m):
            t = (r + s) % m
            if t == 0: continue
            delta = 1 if r + s >= m else 0
            assert k[t] <= k[r] + k[s] + delta, (r,s,t,k)
    # deficits and Delta
    d = [0]*m
    for r in range(1, m):
        b = q - eps[r]
        d[r] = b - k[r]
        assert d[r] >= 0
    assert sum(d) == Delta, ("Delta", sum(d))
    # Apéry elements w_r = r + m k_r; conductor
    w = [0]*m
    for r in range(1, m):
        w[r] = r + m * k[r]
    c = max(w[r]-m for r in range(1, m)) + 1
    assert c == q*m - rho, ("conductor", c, q*m - rho)
    assert (c + m - 1)//m == q
    # genus = sum k_r ; ell = c - g
    g = sum(k[1:])
    ell = c - g
    assert ell == q + Delta, ("ell", ell)
    # decomposability / primitives
    prim = set()
    dec_cnt = 0
    for t in range(1, m):
        dec = False
        for r in range(1, m):
            for s in range(r, m):
                if (r+s) % m != t: continue
                if w[r] + w[s] == w[t]:
                    dec = True; break
            if dec: break
        if dec: dec_cnt += 1
        else: prim.add(t)
    e = 1 + len(prim)
    pq = sum(1 for t in prim if lev[t] == q)
    W = e * ell - c
    W2 = m * Delta + rho - (m - e) * (q + Delta)
    assert W == W2, (W, W2)
    return dict(m=m, rho=rho, lev=[lev[r] for r in range(m)], k=k[1:], w=w[1:],
                c=c, g=g, ell=ell, e=e, D=m-e, pq=pq, prim=sorted(prim), W=W,
                Delta=sum(d))

def rho_params_simple(m, rho):
    rstar = m - 1 - rho
    eps = [0]*m
    for r in range(1, m):
        eps[r] = 1 if r > rstar else 0
    return rstar, eps

if __name__ == '__main__':
    m = int(sys.argv[1]); rho = int(sys.argv[2])
    q = Q; Delta = 41
    emax = None if len(sys.argv)>3 and sys.argv[3]=='any' else (9*m - rho - 1)//50
    print(f"m={m} rho={rho} e_max={emax}", flush=True)
    if emax is not None and emax < 1: print("no W<0 possible"); sys.exit(0)
    t0=time.time()
    built = build_global_cnf(m, rho, Delta=Delta, pq=1, max_e=emax)
    if built is None: print("pre-SAT None"); sys.exit(0)
    cnf, X, dom, rstar, eps, Z = built
    tb=time.time()
    print(f"built vars={cnf.nv} clauses={len(cnf.clauses)} build={tb-t0:.2f}s", flush=True)
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat = s.solve(); model = s.get_model() if sat else None
    ts=time.time()
    print(f"solve={ts-tb:.2f}s sat={sat}", flush=True)
    if sat:
        lev = decode_levels(model, X, dom, m)
        res = raw_verify(m, rho, lev)
        print("COUNTEREXAMPLE", json.dumps({k:v for k,v in res.items() if k not in ('lev','k','w')}))
        print("lev", lev)
    else:
        print("UNSAT")
