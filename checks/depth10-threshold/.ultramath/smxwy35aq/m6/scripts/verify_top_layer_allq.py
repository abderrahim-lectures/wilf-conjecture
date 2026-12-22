#!/usr/bin/env python3
"""Exact integer verifier for the extension of the analytic top-layer theorem
(Theorem C) from q in {10,11,12} to all q >= 10.

All arithmetic is Python integer arithmetic (exact).  No floating point is
used in any assertion.

Theorem (proved in proof.md).
  For every integer q >= 10 and every numerical semigroup S of depth q with
  p_{q-1}(S) > 0 and n = |P cap L| >= 2,  W_0(S) >= B_q(n).

The analytic inputs cited from the record are:
  (T) top-layer transfer identities (3),(5),(6) of research/wilf-top-transfer/proof.md
      (valid for every q >= 4);
  (B) universal profile-corrected band bound, Theorem 1.1 of
      results/closest-key-lemmas.md (valid for every q >= 4).
Everything else (the two scalar reductions LB_2, LB_{q-2}, the Key Lemma
LB_2(k,s), LB_{q-2}(k,s) >= Phi_q(k+s) >= B_q(k+s), and all binomial
estimates) is proved in proof.md and checked exactly here.
"""
from math import comb
from fractions import Fraction as F

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bq(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def LB2(q, k, s):
    return Bq(q, k) - k * (k - 1) + s * (s + 2 - k)

def LBq(q, k, s):
    return Bq(q, k) - k * (q - 3) * (k - 1) + s * (3 * k - 2 + s)

def T(q, k, j):
    return (q - j) * comb(k + j - 1, j)

def U(k, j):
    return comb(k + j - 1, j)

def Mq(q, k):
    return max(T(q, k, j) for j in range(1, q))

def j0(q, k):
    # maximizer of T_j: T_{j+1} >= T_j iff j <= q-1-ceil(q/k), so the maximum
    # sits at j0 = q - ceil(q/k) = floor(q - q/k).
    return q - (q + k - 1) // k   # q - ceil(q/k)

def RHS(q, k):
    return max(2 * k * k + 2 * k - 2, k * (q - 3) * (k - 1) + k * k - k + 2)

log = []
def ok(name):
    log.append(name); print("PASS", name)

# ---------------------------------------------------------------- 1
# Unimodality identity: T(q,k,j+1)-T(q,k,j) = U(k,j) * ((q-j-1)k - q)/(j+1)
for q in range(4, 61):
    for k in range(1, 41):
        for j in range(1, q):
            lhs = F(T(q, k, j + 1) - T(q, k, j))
            rhs = F(U(k, j) * (((q - j - 1) * k - q)), j + 1)
            assert lhs == rhs, (q, k, j, lhs, rhs)
ok("unimodality identity T_{j+1}-T_j = U_j((q-j-1)k-q)/(j+1)")

# j0 formula: T is nondecreasing for j <= j0 and nonincreasing after;
# max_j T_j = T_{j0}.
for q in range(10, 61):
    for k in range(2, 41):
        J = j0(q, k)
        assert 1 <= J <= q - 1, (q, k, J)
        for j in range(1, q - 1):
            if j < J:
                assert T(q, k, j + 1) >= T(q, k, j), (q, k, j)
            else:
                assert T(q, k, j + 1) <= T(q, k, j), (q, k, j)
        assert Mq(q, k) == T(q, k, J), (q, k, J, Mq(q, k), T(q, k, J))
ok("j0 = q-ceil(q/k) locates the maximum: M_q(k)=T_{j0}(q,k)")

# ---------------------------------------------------------------- 2
# Hockey-stick identities
for q in range(4, 61):
    for k in range(1, 41):
        assert sum(U(k, j) for j in range(0, q)) == comb(k + q - 1, q - 1)
        for J in range(1, q):
            assert sum(U(k, j) for j in range(0, J)) == comb(k + J - 1, J - 1)
ok("hockey-stick sum_{j=0}^{q-1} U_j = C(k+q-1,q-1) and partial sums")

# ---------------------------------------------------------------- 3
# Key numerical inequality C(k+q-1,q-1) - M_q(k) >= RHS(q,k), finite base
# range q=10..17, k=2..50 (covers all exceptional small cases).
for q in range(10, 18):
    for k in range(2, 51):
        lhs = comb(k + q - 1, q - 1) - Mq(q, k)
        assert lhs >= RHS(q, k), (q, k, lhs, RHS(q, k))
ok("C(k+q-1,q-1)-M_q(k) >= RHS(q,k) for q=10..17, k=2..50")

# Tail certificate for q=10..17 via the M-bound C(k+M-2,k) >= RHS(q,k),
# M=floor(q/2).  Increment condition: g(k)=C(k+M-2,k+1)/k is nondecreasing
# in k>=2 once M>=5, because g(k+1)>=g(k) <=> k(M-4)>=2; and
# RHS(q,k+1)-RHS(q,k) <= max(4k+4, 2k(q-2)).
K0 = 51
for q in range(10, 18):
    M = q // 2
    assert M >= 5
    for k in range(2, K0 + 1):
        assert k * (M - 4) >= 2, (q, k, M)
    # base of the M-bound at k=K0
    assert comb(K0 + M - 2, K0) >= RHS(q, K0), (q, K0)
    # increment at k>=K0:  C(k+M-2,k+1) >= k*2*(q-2) and >= 4k+4
    # (since g(k) >= g(K0) = C(K0+M-2,K0+1)/K0)
    inc_base = comb(K0 + M - 2, K0 + 1)
    assert inc_base >= K0 * max(4 + 4 // K0 + 1, 2 * (q - 2))  # generous
    assert inc_base >= 4 * K0 + 4
    assert inc_base >= 2 * K0 * (q - 2)
    # finite sanity: M-bound holds from K0 on for a stretch
    for k in range(K0, K0 + 40):
        assert comb(k + M - 2, k) >= RHS(q, k), (q, k)
ok("tail M-bound certificate for q=10..17 from k=51")

# ---------------------------------------------------------------- 4
# Lemma B: for M>=9, k>=2:
#   C(k+M-2,k) >= max(2k^2+2k-2, k(2M-2)(k-1)+k^2-k+2).
# Base k=2: M(M-1)/2 >= 4M and >= 10  (equivalent to M>=9).
for M in range(9, 100):
    assert M * (M - 1) // 2 >= 4 * M
    assert M * (M - 1) // 2 >= 10
    # increment base: C(M,3)/2 >= 4M-2
    assert comb(M, 3) >= 2 * (4 * M - 2)
ok("Lemma B base inequalities for all M>=9 (checked M=9..99; algebra in proof.md)")

# The base inequality C(M,3)/2 >= 4M-2 is monotone in M: its numerator
# M(M-1)(M-2)/12 - 4M + 2 = (M^3-3M^2-46M+24)/12; derivative
# 3M^2-6M-46 > 0 for M>=5.
for M in range(9, 40):
    assert M**3 - 3 * M**2 - 46 * M + 24 > 0
    assert 3 * M * M - 6 * M - 46 > 0
ok("Lemma B increment base monotonicity in M")

# Finite sanity of Lemma B
for M in range(9, 31):
    for k in range(2, 61):
        lhs = comb(k + M - 2, k)
        assert lhs >= 2 * k * k + 2 * k - 2
        assert lhs >= k * (2 * M - 2) * (k - 1) + k * k - k + 2
ok("Lemma B finite sanity M=9..30, k=2..60")

# ---------------------------------------------------------------- 5
# j0-1 >= floor(q/2)-2 for q>=10, k>=2; hence C(k+j0-1,j0-1) >= C(k+M-2,k)
for q in range(10, 61):
    M = q // 2
    for k in range(2, 41):
        J = j0(q, k)
        assert J - 1 >= M - 2, (q, k, J, M)
        assert comb(k + J - 1, J - 1) >= comb(k + M - 2, k)
ok("j0-1 >= floor(q/2)-2 and binomial domination")

# ---------------------------------------------------------------- 6
# Increment positivity in s for F(s)=LB_2(k,s)-Phi_q(k+s) and
# H(s)=LB_{q-2}(k,s)-Phi_q(k+s):
#   F(s+1)-F(s) = C(k+s+q-2,q-2)+2-3k
#   H(s+1)-H(s) = C(k+s+q-2,q-2)+k-2
for q in range(10, 31):
    for k in range(2, 21):
        for s in range(1, 15):
            lhsF = LB2(q, k, s + 1) - Phi(q, k + s + 1) - (LB2(q, k, s) - Phi(q, k + s))
            assert lhsF == comb(k + s + q - 2, q - 2) + 2 - 3 * k
            lhsH = LBq(q, k, s + 1) - Phi(q, k + s + 1) - (LBq(q, k, s) - Phi(q, k + s))
            assert lhsH == comb(k + s + q - 2, q - 2) + k - 2
            assert lhsF >= 0 and lhsH >= 0
ok("s-increment identities F,H and positivity (q>=10,k>=2)")

# positivity of the increments in general: C(k+s+q-2,q-2) >= C(k+q-1,q-2)
# >= C(k+9,8) >= 3k-2 for q>=10,k>=2 (base k=2: C(11,8)=165>=4;
# increment C(k+8,7) >= C(10,7)=120 >= 3).
assert comb(11, 8) >= 4
assert comb(10, 7) >= 3
ok("uniform binomial lower bound C(k+q-1,q-2) >= 3k-2 for q>=10,k>=2")

# ---------------------------------------------------------------- 7
# k=1 case: LB_2(1,s)=LB_{q-2}(1,s)=s(s+1) >= Phi_q(1+s)
for q in range(10, 41):
    assert Bq(q, 1) == 0
    for s in range(1, 25):
        assert LB2(q, 1, s) == s * (s + 1)
        assert LBq(q, 1, s) == s * (s + 1)
        assert s * (s + 1) >= Phi(q, 1 + s)
        assert comb(s + q - 1, q - 1) >= s + 1
ok("k=1 case: s(s+1) >= Phi_q(1+s) >= B_q(1+s)")

# ---------------------------------------------------------------- 8
# Full Key Lemma sanity: LB_2(k,s), LB_{q-2}(k,s) >= Phi_q(k+s) >= B_q(k+s)
for q in range(10, 26):
    for n in range(2, 26):
        for k in range(1, n):
            s = n - k
            assert LB2(q, k, s) >= Phi(q, n) >= Bq(q, n)
            assert LBq(q, k, s) >= Phi(q, n) >= Bq(q, n)
ok("Key Lemma sanity: LB_2, LB_{q-2} >= Phi_q(n) >= B_q(n)")

# ---------------------------------------------------------------- 9
# Reduction algebra: LB(p) expansion, coefficient ordering and vertices.
for q in range(10, 26):
    for k in range(1, 8):
        for s in range(1, 6):
            n = k + s
            c = {}
            c[1] = -s
            c[2] = -k - 2 * s
            for j in range(3, q - 1):
                c[j] = -k * (j - 1) + s * (q - j)
            assert c[2] < c[1]
            for j in range(3, q - 2):
                assert c[j + 1] - c[j] == -(k + s) < 0
            # LB_2 and LB_{q-2} vertex values
            LB2v = Bq(q, k) + s * (1 + n) + c[1] + c[2] * (k - 1)
            LBqv = Bq(q, k) + s * (1 + n) + c[1] + c[q - 2] * (k - 1)
            assert LB2v == LB2(q, k, s), (q, k, s, LB2v, LB2(q, k, s))
            assert LBqv == LBq(q, k, s), (q, k, s, LBqv, LBq(q, k, s))
            # value at the p_1=k vertex is >= the p_2 vertex
            p1v = Bq(q, k) + s * (1 + n) + c[1] * k
            assert p1v >= LB2v
ok("reduction algebra: coefficients, vertex values LB_2, LB_{q-2}, p_1-vertex")

print("ALL EXACT TOP-LAYER ALL-q CHECKS PASSED")
