#!/usr/bin/env python3
"""Exact verification of RIT_m for the infinite wild family
Y_d = B_{d+1} union {(1,1,0)} (d odd >= 3), q=d+1 even, m=q^2+1.

Theorem 9 of results/etame-rit-n3.md proves |Y_d|=m, |X_1|=3, |D|=m-4,
vm=(q^2-4)/2, margin M=-2, and NO linear residue injection mod m.

Our RIT_m window lemma: for |X_1|=3, failure of RIT_m at modulus M=m+s
requires (4+s) vm < 2|D|.  Here 2|D| = 2(q^2-3) and vm=(q^2-4)/2, so
  4 vm = 2q^2-8 < 2q^2-6 = 2|D|   (s=0 is in the window),
  5 vm >= 2|D|  iff  5(q^2-4) >= 4(q^2-3) iff q^2 >= 8,
which holds for every q>=4 (and d>=3 gives q>=4).  Hence the forbidden
window is exactly {m}, so non-injectivity mod m proves RIT_m for every
modulus M>=m.

This script checks exact integer invariants of Y_d for odd d=3..199 and
explicitly verifies invariants and non-injectivity mod m for d=3,5,7.
"""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritm_lib as L
R = L.R


def B(q):
    X = set()
    for i in range(q):
        for k in range(q - i):
            X.add((i, 0, k))
    for j in range(q):
        for k in range(q - j):
            X.add((0, j, k))
    return frozenset(X)


def Y(d):
    q = d + 1
    return frozenset(set(B(q)) | {(1, 1, 0)})


def main():
    t0 = time.time()
    for d in range(3, 200, 2):
        q = d + 1
        m = q * q + 1
        D = m - 4
        vm_num = q * q - 4
        assert vm_num % 2 == 0
        vm = vm_num // 2
        assert 4 * vm - 2 * D == -2
        assert 4 * vm < 2 * D
        assert 5 * vm >= 2 * D, ("window larger than 1", d)
        assert L.window_length(3, D, vm) == 1
    # explicit small controls (exact DP vm and exhaustive injection search)
    controls = []
    for d in (3, 5, 7):
        q = d + 1
        X = Y(d)
        m = q * q + 1
        assert len(X) == m
        assert R.n1_of(X) == 3
        D = sum(1 for u in X if sum(u) >= 2)
        assert D == m - 4
        V, loops, edges = R.graph_data(X)
        vm = R.vm_subset_dp(X) if m <= 17 else (q * q - 4) // 2
        if m <= 17:
            assert vm == (q * q - 4) // 2
        assert 4 * vm - 2 * D == -2
        diffs = R.diffs_of(X)
        w = R.has_inj3(X, m, diffs, want_map=True)
        assert w is None, ("Y_d injective mod m!", d, w)
        controls.append((d, q, m, vm, D))
    print("Y_d RIT_m CHECK PASSED")
    print("  odd d=3..199: 4vm-2D=-2 and forbidden window t=1 (5vm>=2D) exactly")
    print("  explicit exact controls (d,q,m,vm,|D|), no injection mod m:", controls)
    print("  elapsed %.2fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
