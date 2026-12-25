#!/usr/bin/env python3
"""Exact helper library for RIT_m (slack) analysis.

All arithmetic is exact Python integer arithmetic.  Shapes are finite
divisor-closed subsets of N^3 represented as frozensets of exponent triples.
"""
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[3]
RITDIR = REPO / "research" / "etame-rit-n3"
if str(RITDIR) not in sys.path:
    sys.path.insert(0, str(RITDIR))
import ritlib as R  # exact routines used by the project


def simplex(D):
    """Delta_D = {u in N^3 : |u| <= D}."""
    return frozenset((i, j, k)
                     for i in range(D + 1)
                     for j in range(D + 1)
                     for k in range(D + 1)
                     if i + j + k <= D)


def simplex_invariants(D):
    """Return exact (m, |D(X)|, vm) for Delta_D, computed from the proved
    matching formula of results/etame-rit-n3.md m4 section 2.1 (checked
    against exact DP by the verifier for small D)."""
    m = (D + 1) * (D + 2) * (D + 3) // 6
    Dx = m - 4
    h = D // 2
    L = (h + 1) * (h + 2) * (h + 3) // 6 - 1
    if D % 2 == 0:
        vm = 2 * L - (h + 1) * (h + 2) // 2
    else:
        vm = 2 * L
    return m, Dx, vm


def window_length(n1, D, vm):
    """Number t >= 0 of consecutive moduli m = k, k+1, ..., k+t-1 on which
    the RIT_m conclusion can possibly fail, for a shape with |X_1|=n1,
    |D(X)|=D and matching number vm.  c0 = n1+1.

    RIT_m at modulus m=k+s requires (c0+s)*vm >= 2D.  Failure can only
    happen while (c0+s)*vm < 2D.
    """
    if vm == 0:
        return 0 if D == 0 else None  # None = automatic failure if injective ever
    c0 = n1 + 1
    t = 0
    while (c0 + t) * vm < 2 * D:
        t += 1
    return t


def window_moduli(m, n1, D, vm, horizon=60):
    """Moduli m, ..., m+t-1 in the forbidden window (clipped? no)."""
    t = window_length(n1, D, vm)
    if t is None:
        return list(range(m, m + horizon))
    return list(range(m, m + t))


def check_shape_record(seq):
    """Rebuild X from slice sequence and recompute exact invariants."""
    X = R.shape_from_slices([tuple(s) for s in seq])
    assert R.is_divset(X)
    m = len(X)
    n1 = R.n1_of(X)
    D = sum(1 for u in X if sum(u) >= 2)
    V, loops, edges = R.graph_data(X)
    vm = R.vm_subset_dp(X)
    return X, dict(m=m, n1=n1, D=D, V=len(V), loops=len(loops),
                   edges=len(edges), vm=vm, margin=(n1 + 1) * vm - 2 * D,
                   corners=len(R.corners_of(X)))


def has_injection_window(X, m, n1, D, vm, diffs=None):
    """Exact search for a linear injection on X at any modulus in the
    forbidden window.  Returns list of (mod, witness or None) for every
    modulus checked."""
    if diffs is None:
        diffs = R.diffs_of(X)
    out = []
    for mod in window_moduli(m, n1, D, vm):
        w = R.has_inj3(X, mod, diffs, want_map=True)
        out.append((mod, w))
    return out
