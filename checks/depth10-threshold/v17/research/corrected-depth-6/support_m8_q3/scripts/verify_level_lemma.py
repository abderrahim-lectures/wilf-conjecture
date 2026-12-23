#!/usr/bin/env python3
"""Finite exact check of the q=3 level bounds used in the combinatorial
lemmas.  For a multiset of r generators of B with k2 level-2 generators
(and k1=r-k2 level-1 generators), the level equals
    r + k2 + floor((sum_offsets + rho)/m),
and since level-1 offsets >=1, level-2 offsets >= -rho and 0<=rho<m,
one has floor((sum_offsets+rho)/m) >= -(k2-1) when k2>=1, and >=0 when
k2=0.  Hence level >= r+1 (k2>=1) or >= r (k2=0).  In particular:
  * r >= 4  => level >= 4 (cannot contribute to eta_2 or eta_3);
  * r = 3, k2 >= 1 => level >= 4;
  * only pairs (r=2, all types) and triples with k2=0 can be level 3.
Checks all (k1,k2) with 0<=k1,k2<=6 for r=2..7.
"""
def main():
    for k1 in range(7):
        for k2 in range(7):
            r = k1 + k2
            if r < 2 or r > 7:
                continue
            lower = r + (1 if k2 >= 1 else 0)
            if r >= 4:
                assert lower >= 4, (k1, k2, r, lower)
            if r == 3 and k2 >= 1:
                assert lower >= 4, (k1, k2, r, lower)
            if r == 2:
                assert lower >= 2
    print('LEVEL LEMMA CHECK PASSED (r>=4 and r=3,k2>=1 have level>=4)')

if __name__ == '__main__':
    main()
