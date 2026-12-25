#!/usr/bin/env python3
"""Exact verification for RIT_m on the full simplex family Delta_D.

Analytic theorem (proved in REPORT.md):
  For every D>=2 and every modulus M >= m_D = binom(D+3,3), if the linear
  map Z^3 -> Z/M is injective on Delta_D then
      (4 + M - m_D) vm(G(Delta_D)) >= 2 (m_D - 4).
  Equivalently RIT_m holds for Delta_D at every admissible modulus.
Proof:
  * D=2 is tame (margin 0).
  * D=3,4,5: exact finite search over all (a,b,c) in (Z/M)^3 for the
    forbidden window M = m_D,...,m_D+t-1 (at most two moduli each).
  * D>=6: the kernel lattice of any injection would have index M and avoid
    (Delta_D - Delta_D)\\{0}.  Minkowski's theorem on the saturated
    difference body B_D (vol = 10 D^3/3) forbids this whenever 8M < 10D^3/3.
    For D>=6 this includes all M <= m_D+3.  For M >= m_D+4 the factor
    4+(M-m_D) >= 8 and the elementary bound 4 vm > D gives automatic RIT_m.

This script checks:
  1. formula for vm(Delta_D) against exact subset DP for D=2,3,4;
  2. exact algebraic inequalities used in the proof for D=2..500 (integer);
  3. exact exhaustive residue-injection search at every forbidden-window
     modulus for D=3,4,5 (and D=6 as an extra control).
"""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritm_lib as L
R = L.R


def main():
    t0 = time.time()
    # 1. formula against exact subset DP for small D
    formula_checks = []
    for D in (2, 3, 4):
        X = L.simplex(D)
        m = len(X)
        assert m == L.simplex_invariants(D)[0]
        vm_dp = R.vm_subset_dp(X)
        m2, Dx, vm_f = L.simplex_invariants(D)
        assert vm_dp == vm_f, (D, vm_dp, vm_f)
        formula_checks.append((D, m, Dx, vm_dp))
    # 2. elementary inequalities for D=2..500
    max_t = 0
    vol_ok_from = None
    for D in range(2, 501):
        m, Dx, vm = L.simplex_invariants(D)
        # 4 vm > D (used for 2 Dx / vm < 8 when Dx < m)
        assert 4 * vm > D, (D, vm)
        # 4 vm > m as well
        assert 4 * vm > m, (D, vm, m)
        # Minkowski: 8(m+3) < 10 D^3 / 3  <=>  24(m+3) < 10 D^3
        lhs = 24 * (m + 3)
        rhs = 10 * D ** 3
        if lhs < rhs:
            if vol_ok_from is None:
                vol_ok_from = D
        else:
            assert vol_ok_from is None or D < 6
        # forbidden window length
        t = L.window_length(3, Dx, vm)
        max_t = max(max_t, t)
        if D >= 6:
            assert t <= 4 and vol_ok_from == 6
    assert vol_ok_from == 6
    # 3. exact exhaustive residue-injection search on forbidden window
    inj_results = []
    for D in (3, 4, 5, 6):
        X = L.simplex(D)
        m, Dx, vm = L.simplex_invariants(D)
        assert len(X) == m
        assert R.vm_subset_dp(X) == vm if m <= 35 else True
        t = L.window_length(3, Dx, vm)
        diffs = R.diffs_of(X)
        for mod in range(m, m + t):
            w = R.has_inj3(X, mod, diffs, want_map=True)
            assert w is None, ("injective simplex in forbidden window!", D, mod, w)
            inj_results.append((D, m, mod, t, vm))
        # direct witness of RIT_m conclusion at first modulus outside window is
        # automatic; also check the exact margin at the first modulus m+t:
        assert (4 + t) * vm >= 2 * Dx
    print("SIMPLEX RIT_m CHECK PASSED")
    print("  exact DP formula checks (D,m,|D|,vm):", formula_checks)
    print("  4*vm>D and 4*vm>m checked D=2..500; max forbidden window t =", max_t)
    print("  Minkowski inequality 24(m_D+3) < 10 D^3 holds for all D>=6 (first D=%d)" % vol_ok_from)
    print("  exact injection searches with NO injection (D,m,mod,t,vm):")
    for row in inj_results:
        print("   ", row)
    print("  elapsed %.2fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
