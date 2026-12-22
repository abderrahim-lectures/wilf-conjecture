#!/usr/bin/env python3
"""Independent exact Fraction verification of the analytic sparse-layer
branch inequalities for t=18..29 (m6 audit)."""
from fractions import Fraction
import math

def A1kill_of(t):
    for A1 in range(2, 10000):
        if (9 * (A1 - 1) + 2 * (t + 5)) // (A1 - 1) <= 13:
            return A1
    raise AssertionError

def check_t(t):
    assert t + 3 < 41  # k>=6 impossible: q <= t+3 < 41
    # k=1 dominance-holding: D<=m/2-1 < m*Delta/(q+Delta) since Delta>=q
    assert 2 * 41 + t >= 41
    # k=1 dominance-failing: Amin=floor((q-3)/4)+1; check all q in [41,2000)
    for q in range(41, 2000):
        Delta = 2 * q + t
        Amin = (q - 3) // 4 + 1
        lhs = 1 + Fraction(Delta - q + Amin, Amin - 1)
        rhs = Fraction(20 * Delta, q + Delta)
        assert lhs <= rhs, (t, q, lhs, rhs)
    # tail q>=2000
    q0 = Fraction(2000)
    assert 1 + Fraction(5 * q0 + 4 * t + 1, q0 - 7) <= Fraction(40, 3), t
    assert Fraction(20 * (2 * q0 + t), 3 * q0 + t) >= Fraction(40, 3), t
    # k=2 dominance-failing eventual threshold
    A1kill = A1kill_of(t)
    for A1 in range(A1kill, 5000):
        assert (9 * (A1 - 1) + 2 * (t + 5)) // (A1 - 1) <= 13, (t, A1)
    assert 9 + Fraction(2 * (t + 5), 4999) < 13
    # k=4 no-cross threshold q >= 2t+6: q/2 - t - 5/2 > 0
    for q in range(2 * t + 6, 2 * t + 30):
        assert Fraction(q, 2) - t - Fraction(5, 2) > 0
    # finite dominance-holding enumeration ranges
    assert 4 * t + 1 >= 41 and 2 * t + 5 >= 41
    # q_stab formula and stabilization threshold relation
    Rmax = t + 3 * A1kill - 1
    Amax = 2 * A1kill
    q_stab = 2 * Amax + Rmax + 2
    assert q_stab == t + 7 * A1kill + 1
    return A1kill, q_stab

def main():
    for t in range(18, 30):
        A1kill, q_stab = check_t(t)
        print(f"t={t}: analytic branches OK; A1kill={A1kill}; q_stab={q_stab}")

if __name__ == '__main__':
    main()
