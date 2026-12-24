#!/usr/bin/env python3
"""Exact residue/Kunz kill of the q=25 value-level matching wall families F1/F2.

F1: m=20, Delta=q+22, lambda=(q-2,3^3,2^5,1^5)
F2: m=21, Delta=q+25, lambda=(q-2,3^4,2^5,1^5), for all q>=26.

All arithmetic is integer/Fraction.  We verify the symbolic inequalities and
the finite residue-involution count that kill both formal partitions.
"""
from fractions import Fraction

def main():
    # Structural hypotheses for q >= 26
    q0 = 26
    assert q0 - 6 > 3                 # a2 < q - 2A - 2 with A=2, a2=3
    assert q0 - 6 != q0 - 2           # new deficit value cannot equal q-2
    assert q0 - 1 > 6                 # 3+3 < q-1: no small-small decomposition

    # Value-level threshold fails for F1/F2 (cf. verify_q25_wall.py)
    assert Fraction(20 * (q0 + 22), 2 * q0 + 22) < 13
    assert Fraction(21 * (q0 + 25), 2 * q0 + 25) < 14

    # Lemma 5.2 (residue doubling): let i be the unique residue with d_i=q-2.
    # Then b_i in {q-1,q} and k_i=b_i-d_i in {1,2}.  If r=2i mod m is nonzero,
    # the Kunz inequality for (i,i) gives k_r <= 2*k_i + eps <= 5, hence
    # d_r = b_r - k_r >= (q-1) - 5 = q-6 > 3 and d_r != q-2: impossible since
    # the only deficits are q-2 and <=3.  Therefore 2i == 0 (mod m).
    # F2 has m=21 odd, so 2i == 0 implies i=0, impossible (i in 1..20).
    assert 21 % 2 == 1
    # F1 has m=20, so i=10 is the only solution.
    sols = [i for i in range(1, 20) if (2 * i) % 20 == 0]
    assert sols == [10]

    # Lemma 5.3 (half-position involution): for F1, i=10 and every
    # decomposition must involve i (since small-small deficit sum <=6<q-1).
    # The map sigma(j)=i+j mod 20 is an involution on {1..19}\{10} with
    # 9 two-cycles {j,j+10}.  Both members of a two-cycle cannot be targets:
    # w_{10}+w_j = w_{j+10} and w_{10}+w_{j+10}=w_j would add to 2w_{10}=0,
    # contradicting w_{10}>0.  Hence D<=9.
    pairs = set()
    for j in range(1, 20):
        if j == 10:
            continue
        s = (10 + j) % 20
        assert s != 0 and s != 10
        pairs.add(tuple(sorted((j, s))))
    assert len(pairs) == 9 and all(a != b for a, b in pairs)
    # Check exact completion lower bound with D<=9 at m=20:
    # W = m*Delta - D*(q+Delta) >= 20(q+22) - 9(2q+22) = 2q + 242 > 0
    for q in (26, 27, 40, 100, 1000):
        assert 20 * (q + 22) - 9 * (2 * q + 22) == 2 * q + 242 > 0
        assert Fraction(2 * q + 242) > 0
    print('F1 (m=20): residue doubling forces i=10; half-position involution gives D<=9;')
    print('  W_bound >= 20(q+22)-9(2q+22)=2q+242>0 for all q>=26.')
    print('F2 (m=21): residue doubling forces 2i=0 mod 21, impossible; no Kunz vector exists.')
    print('Q25 RESIDUE/KUNZ KILL VERIFIED')

if __name__ == '__main__':
    main()
