"""Check necessity (floor formula) on all enumerated concentrated semigroups."""
import sys
from fractions import Fraction
from math import comb
sys.path.insert(0,'work')
from ns_enum import gen_kunz, invariants

def beta_from_inv(inv):
    """Compute beta_{j,r} directly from invariants dict (with x Kunz tuple)."""
    m = inv['m']; x = inv['x']; w = list(inv['w']); c = inv['c']; q = inv['q']; rho = inv['rho']
    P = set(inv['P']); B = [p for p in P if p < c and p != m]
    maxw = max(w)
    INF = 10**9
    best = [INF]*(maxw+1); best[0] = 0
    for b in B:
        for s in range(b, maxw+1):
            if best[s-b] + 1 < best[s]: best[s] = best[s-b] + 1
    from collections import Counter
    beta = Counter()
    for u in w:
        if u == 0 or u in P: continue
        r = best[u]
        assert r >= 2
        j = (u + rho)//m
        beta[(j,r)] += 1
    return beta, B

def saturated_check(inv):
    q = inv['q']; n = inv['n']; rho = inv['rho']; m = inv['m']
    if q < 2 or n < 2: return 0, 0, []
    beta, B = beta_from_inv(inv)
    if not B: return 0,0,[]
    ymin = Fraction(min(B) - m, m)
    b0 = Fraction(rho, m)
    sat = []
    # For each r, check if beta has a single (j,r) entry equal to B_r
    for r in range(2, q+1):
        entries = [(j,v) for (j,rr),v in beta.items() if rr == r]
        Br = comb(n + r - 2, r)
        for j,v in entries:
            if v == Br:
                sat.append((r, j))
    failures = 0
    for (r,j) in sat:
        A = j - r
        fl = (r*ymin + b0).__floor__()
        if fl != A: failures += 1
    return len(sat), failures, sat

def main():
    total_sem = 0; conc = 0; with_sat = 0; sat_entries = 0; failures = 0; examples = []
    for m in range(3, 10):
        for x in gen_kunz(m, 4):
            inv = invariants(m, x); total_sem += 1
            if inv['q'] < 2: continue
            if inv['n'] < 2: continue
            if all(inv['p'][j] == 0 for j in range(1, len(inv['p'])-1)):
                conc += 1
                ns, f, sat = saturated_check(inv)
                failures += f
                if sat:
                    with_sat += 1; sat_entries += ns
                    if len(examples) < 5: examples.append((m, inv['q'], inv['n'], inv['rho'], sat))
    print("enumerated semigroups m<=9:", total_sem)
    print("concentrated with n>=2, q>=2:", conc)
    print("with at least one saturated r:", with_sat, "total saturated entries:", sat_entries, "failures:", failures)
    print("examples:", examples)

if __name__ == '__main__':
    main()
