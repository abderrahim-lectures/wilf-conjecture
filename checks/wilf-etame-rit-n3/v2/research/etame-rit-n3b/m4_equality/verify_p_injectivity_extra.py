#!/usr/bin/env python3
"""Extra exact checks on residue injectivity of P_p beyond min(p)=1.

Records:
  * all-even p tested: (2,2,2), (2,2,4), (2,2,6), (2,2,8), (2,4,4)
    have NO linear residue injection mod 4*prod(p);
  * odd controls (2,2,3), (2,2,5), (2,2,7) have explicit verified injections.
All checks use exact bitmask search and direct verify_map3.
"""
import itertools
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "research" / "etame-rit-n3"))
import ritlib as R  # noqa: E402


def P_from_p(p):
    d = tuple(x - 1 for x in p)
    corners = [
        tuple((2 * d[i] + 1 if i == k else d[i]) for i in range(3))
        for k in range(3)
    ]
    X = set()
    for w in corners:
        for u in itertools.product(*(range(c + 1) for c in w)):
            X.add(u)
    return frozenset(X)


def main():
    t0 = time.time()
    negative = [(2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 2, 8), (2, 4, 4)]
    positive = [(2, 2, 3), (2, 2, 5), (2, 2, 7), (2, 3, 6), (2, 5, 6),
                (3, 3, 5), (3, 3, 7), (3, 5, 5)]
    for p in negative:
        X = P_from_p(p)
        m = len(X)
        assert m == 4 * p[0] * p[1] * p[2]
        assert not R.has_inj3(X, m, R.diffs_of(X)), ("unexpected injective", p)
        print(f"NEG p={p} m={m}: no injection")
    for p in positive:
        X = P_from_p(p)
        m = len(X)
        mp = R.has_inj3(X, m, R.diffs_of(X), want_map=True)
        assert mp is not None, ("unexpected non-injective", p)
        assert R.verify_map3(X, m, *mp)
        print(f"POS p={p} m={m}: injection {mp}")
    print("EVEN-P INJECTIVITY CHECKS PASSED (elapsed %.2fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
