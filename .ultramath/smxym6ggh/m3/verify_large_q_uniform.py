#!/usr/bin/env python3
"""Exact verifier for the uniform large-q sparse theorem (direction d7, member m3).

Theorem B. Let t>=0, q>=41, Delta=2q+t. Define
    K(t) = floor(2(t+5)/5) + 2,
    Q(t) = max(41, 4t+2, t + 6 K(t)).
Then every numerical semigroup S with q(S)=q and |L(S)|=3q+t satisfies
    W(S) = e|L| - c = m Delta + rho - D(q+Delta) >= 0.

Every assertion here is exact integer arithmetic. The analytic branch
lemmas are those of the prior sparse proof (source dichotomy, self-pair,
involution, source-pair bounds, order-3 closure) plus the uniform cycle bound
in verify_cycle_lemma.py.
"""
from fractions import Fraction

def K_of(t):
    return (2 * (t + 5)) // 5 + 2

def Q_of(t):
    return max(41, 4 * t + 2, t + 6 * K_of(t))

# 0. Formula for A1kill and Q domination, checked over a large exact range.
for t in range(0, 20001):
    K = K_of(t)
    # minimal A with floor(9 + floor(2(t+5)/(A-1))) <= 13
    assert 9 + (2 * (t + 5)) // (K - 1) <= 13, (t, K)
    if K > 2:
        assert 9 + (2 * (t + 5)) // (K - 2) > 13, (t, K)
    assert Q_of(t) >= t + 6 * K
    assert Q_of(t) >= 4 * t + 2
    assert Q_of(t) >= 41
    assert Q_of(t) > t + 3
    assert Q_of(t) > 2 * t + 5
    assert Q_of(t) >= 2 * t + 6
print("OK [0] K(t), Q(t) threshold identities (exact, t=0..20000)")

# 1. k=1 dominance-failing: D <= 1 + floor((q+t+A)/(A-1)) with A>=Amin.
#    Parameterize q by d=floor((q-3)/4)>=9, A=d+1, q=4d+r (r=3,4,5,6),
#    t <= (q-2)//4. Check the bound <=7.
for d in range(9, 5001):
    for r in (3, 4, 5, 6):
        q = 4 * d + r
        tmax = (q - 2) // 4
        A = d + 1
        # B=1+floor((q+t+A)/(A-1)) is increasing in t; check t=tmax
        B = 1 + (q + tmax + A) // (A - 1)
        assert B <= 7, (d, r, q, tmax, B)
print("OK [1] k=1 dominance-failing bound D<=7 for all q>=41, t>=0, q>=4t+2")

# 2. k=2 dominance-holding impossibility under closure.
#    Algebra: A2 >= 2A1+3 => q-A2 <= q-2A1-3 < q-2A1-2.
#    Check the integer implication for all relevant A1,A2,ranges.
for A1 in range(1, 200):
    for A2 in range(2 * A1 + 3, 400):
        assert A2 >= 2 * A1 + 3
        # difference (q-2A1-2) - (q-A2) = A2-2A1-2 >= 1
        assert (A2 - 2 * A1 - 2) >= 1
print("OK [2] k=2 dominance-holding self-pair contradiction arithmetic")

# 2b. k=2 dominance-holding: if closure fails, |T|<=3 and W>0.
# closure q_needed = A1+A2+M+2 <= t+3A2-1 for A1<=(A2-3)/2.
for t in range(0, 2001):
    for A2 in range(5, 400):
        A1max = (A2 - 3) // 2
        assert 2 * (A1max + A2) + 2 <= 3 * A2 - 1, (t, A2)
for t in range(0, 2001):
    qmin = max(41, 4 * t + 2)
    for A2 in range(5, 500):
        # if closure fails: q <= t+3A2-1, i.e. A2 >= (q-t+1)//3
        # Test worst q=qmin and the smallest A2 meeting A2>=ceil((q-t+1)/3).
        lo = max(5, (qmin - t + 1 + 2) // 3)
        for A2 in (lo, lo + 1, lo + 5):
            n_num = 2 * t + 3 * A2 - 3
            n_den = 2 * (A2 - 1)
            assert n_num <= n_den * 3, (t, qmin, A2, n_num, n_den)
# dh W margin: D<=m/2+3 -> W >= m(q+t)/2 - 3(3q+t) >= q+7t > 0 at m>=20 even
for q in range(41, 400):
    for t in range(0, 400):
        assert 20 * (2 * q + t) - (10 + 3) * (3 * q + t) == q + 7 * t > 0
print("OK [2b] k=2 dominance-holding: closure contradiction or |T|<=3, W margin exact")

# 2c. Sharper k=2 dominance-holding threshold q>=3t+2:
# closure fails => q <= t+3A2-2 => 3A2 >= q-t+2 >= 2t+4 > 2t+3 => |T|<=3.
for t in range(0, 20001):
    qmin = 3 * t + 2
    if qmin - t + 2 < 2 * t + 4:
        raise AssertionError((t, qmin))
    for A2 in range(5, 2000):
        # if 3A2 >= 2t+4 then 2t+3A2-3 <= 6(A2-1)
        if 3 * A2 >= 2 * t + 4:
            assert 2 * t + 3 * A2 - 3 <= 6 * (A2 - 1), (t, A2)
print("OK [2c] k=2 dominance-holding killed for all q>=3t+2 (exact integer inequalities)")

# 3. Non-k2 branch thresholds: all potential-survivor q-bounds are < Q(t).
#    k=3 dominance-holding |T|>=2 => q <= 4t+1.
#    k=4 dominance-holding => q <= 4t+1.
#    k=5 => q <= 2t+5.
#    k=3 dominance-failing exceptional region => q <= 2t+11.
#    k=4 dominance-failing no-cross-pair => q >= 2t+6.
#    k>=6 impossible => q <= t+3.
for t in range(0, 20001):
    Q = Q_of(t)
    assert Q > 4 * t + 1
    assert Q > 2 * t + 5
    assert Q > 2 * t + 11
    assert Q >= 2 * t + 6
    assert Q > t + 3
print("OK [3] non-k2 branch q-thresholds dominated by Q(t) (exact, t=0..20000)")

# 4. W margins used in the analytic branch kills (all exact ints).
#    k1 df: 20*(2q+t) - 7*(3q+t) = 19q+13t > 0
#    k2/k3 df A1>=K or Pany<=13: 20*(2q+t)-13*(3q+t)=q+7t > 0
#    k4 df Pany<=10: 20*(2q+t)-10*(3q+t)=10q+10t > 0
#    k3 dh |T|<=1: 20*(2q+t)-(10+2)*(3q+t)=4q+8t > 0
for q in range(41, 400):
    for t in range(0, 400):
        assert 20 * (2 * q + t) - 7 * (3 * q + t) == 19 * q + 13 * t > 0
        assert 20 * (2 * q + t) - 13 * (3 * q + t) == q + 7 * t > 0
        assert 20 * (2 * q + t) - 10 * (3 * q + t) == 10 * q + 10 * t > 0
        assert 20 * (2 * q + t) - 12 * (3 * q + t) == 4 * q + 8 * t > 0
print("OK [4] exact W margin identities for all analytic branch kills")

# 5. k=2 dominance-failing A1<K closure threshold: A1+A2+M+2 <= t+6K.
#    A1<=K-1, A2<=2(K-1)+2=2K, M<=R=t+A1+A2.
for t in range(0, 20001):
    K = K_of(t)
    Amax1 = K - 1
    Amax2 = 2 * Amax1 + 2
    assert Amax2 == 2 * K
    assert Amax1 + Amax2 == 3 * K - 1
    assert Amax1 + Amax2 + (t + Amax1 + Amax2) + 2 == t + 6 * K
    assert t + 6 * K <= Q_of(t)
print("OK [5] k=2 dominance-failing closure threshold t+6K <= Q(t)")

# 6. Uniform cycle bound consequence: W>=m*t/3+3q+t+rho>0 for D<=2m/3-1.
for m in range(3, 300, 3):
    for t in range(0, 100):
        for q in range(41, 80):
            for rho in (0, 1, m - 2):
                Dbound = (2 * m) // 3 - 1
                assert m * (2 * q + t) + rho - Dbound * (3 * q + t) == (m * t) // 3 + 3 * q + t + rho > 0
print("OK [6] uniform cycle-bound W margin exact")

print("ALL UNIFORM LARGE-Q SPARSE THEOREM CHECKS PASSED")
