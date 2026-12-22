"""Exact CNF encoding of feasible deficit vectors (Kunz coordinates) for a fixed
(q, lambda, m, rho).  All arithmetic Python integers.

Variables x_{r,v}: residue r in 1..m-1 has deficit v in {0} U supp(lambda).
Allowed v: v=0, or 1<=v<=b_r-1 where b_r=q if r<=r* else q-1 (k_r=b_r-d_r>=1).
Constraints:
  exactly one value per residue; d_{r*}=0;
  exact positive multiplicities mult(v);
  all Kunz inequalities k_i+k_j+eps >= k_r, equivalently
  d_r >= d_i+d_j-q+eta (eta=delta_i+delta_j-delta_r-eps).
No occurrences of floating point.
"""
from collections import Counter
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def build_cnf(q, lam, m, rho, encode='seqcounter', top_id=0):
    mult = Counter(lam)
    supp = sorted(mult)
    vals = [0] + supp
    h = len(lam)
    rstar = m - 1 - rho
    vid = {}
    nv = top_id
    for r in range(1, m):
        b = q if r <= rstar else q - 1
        for v in vals:
            if v > 0 and v > b - 1:
                continue
            nv += 1
            vid[(r, v)] = nv
    cls = []
    # exactly one value per residue
    for r in range(1, m):
        lits = [vid[(r, v)] for v in vals if (r, v) in vid]
        if not lits:
            return False, nv, cls  # pre-SAT empty (should not happen)
        cls.append(lits)
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                cls.append([-lits[i], -lits[j]])
    # d_{r*} = 0
    if (rstar, 0) not in vid:
        return False, nv, cls
    cls.append([vid[(rstar, 0)]])
    # exact positive multiplicities
    for v in supp:
        lits = [vid[(r, v)] for r in range(1, m) if (r, v) in vid]
        if len(lits) < mult[v]:
            return False, nv, cls  # pre-SAT empty: not enough residues can carry v
        if mult[v] == len(lits):
            for lit in lits:
                cls.append([lit])
        else:
            cnf = CardEnc.equals(lits=lits, bound=mult[v], top_id=nv, encoding=EncType.seqcounter)
            nv = max(nv, cnf.nv)
            cls.extend(cnf.clauses)
    # Kunz inequalities
    delta = {r: (1 if r > rstar else 0) for r in range(1, m)}
    for i in range(1, m):
        Vi = [v for v in vals if (i, v) in vid]
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = (i + j) // m
            eta = delta[i] + delta[j] - delta[r] - eps
            Vj = [v for v in vals if (j, v) in vid]
            Vr = [v for v in vals if (r, v) in vid]
            for a in Vi:
                for b in Vj:
                    rhs = a + b - q + eta
                    if rhs <= 0:
                        continue  # automatic (d_r >= 0)
                    good = [v for v in Vr if v >= rhs]
                    if i == j and a == b:
                        lits = [-vid[(i, a)]]
                    else:
                        lits = [-vid[(i, a)], -vid[(j, b)]]
                    if not good:
                        cls.append(lits)
                    else:
                        cls.append(lits + [vid[(r, v)] for v in good])
    return True, nv, cls

def solve_feasible(q, lam, m, rho, solver_name='cadical195', return_model=True):
    ok, nv, cls = build_cnf(q, lam, m, rho)
    if not ok:
        return False, None, (nv, len(cls), 'preSAT-empty')
    with Solver(name=solver_name, bootstrap_with=cls) as s:
        sat = s.solve()
        model = s.get_model() if (sat and return_model) else None
    if not sat:
        return False, None, (nv, len(cls), 'UNSAT')
    if not return_model:
        return True, None, (nv, len(cls), 'SAT')
    pos = set(l for l in model if l > 0)
    assign = {}
    # rebuild vid to decode
    mult = Counter(lam); supp = sorted(mult); vals = [0] + supp
    rstar = m - 1 - rho
    vid = {}
    idx = 0
    for r in range(1, m):
        b = q if r <= rstar else q - 1
        for v in vals:
            if v > 0 and v > b - 1: continue
            idx += 1
            vid[(r, v)] = idx
    for r in range(1, m):
        for v in vals:
            if (r, v) in vid and vid[(r, v)] in pos:
                assign[r] = v; break
    # verify assignment multiplicities
    assert sum(1 for v in assign.values() if v > 0) == len(lam)
    assert Counter(v for v in assign.values() if v > 0) == Counter(lam)
    # compute D directly from Apéry sums
    D = 0
    for r in range(1, m):
        kr = (q if r <= rstar else q - 1) - assign[r]
        dec = False
        for i in range(1, m):
            j = (r - i) % m
            if j == 0: continue
            ki = (q if i <= rstar else q - 1) - assign[i]
            kj = (q if j <= rstar else q - 1) - assign[j]
            eps = (i + j) // m
            if ki + kj + eps == kr:
                dec = True; break
        if dec: D += 1
    return True, (assign, D), (nv, len(cls), 'SAT')

def cnf_sha256(q, lam, m, rho):
    import hashlib
    ok, nv, cls = build_cnf(q, lam, m, rho)
    lines = [f"p cnf {nv} {len(cls)}\n"]
    for c in cls:
        lines.append(' '.join(map(str, c)) + ' 0\n')
    return hashlib.sha256(''.join(lines).encode()).hexdigest(), nv, len(cls), ok

if __name__ == '__main__':
    import sys, time
    q=41; lam=[39,22,21,20,2,1,1,1,1,1,1]; m=20
    for rho in range(3):
        t0=time.time()
        ok,nv,cls=build_cnf(q,lam,m,rho)
        sat,res,info=solve_feasible(q,lam,m,rho)
        print(rho,"vars",nv,"clauses",len(cls),"sat",sat,"info",info,"time",round(time.time()-t0,2))
