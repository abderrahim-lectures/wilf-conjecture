#!/usr/bin/env python3
"""Mechanical check of the assembly inequalities from the exact LP dual
bounds, the CAD query certificate, and the finite-enumeration targets.
Uses exact Fraction arithmetic only."""
import json, os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
# (Q, prof, M, Mp) ; expected attained and finite minimum
EXPECT = [
    (4, 0, 18, -1),
    (4, 1, 18,  2),
    (4, 2, 18,  0),
    (5, 0, 49, -1),
    (5, 1, 49,  3),
    (5, 2, 49,  0),
    (6, 0, 47, -3),
    (6, 1, 47,  2),
    (6, 2, 47, -1),
    (7, 0, 90, -3),
    (7, 1, 90,  5),
    (7, 2, 90, -1),
]

def main():
    certs = json.load(open(os.path.join(HERE, 'cad_q57_cert.json')))
    assert len(certs) == 12
    for (Q, prof, M, Mp), c in zip(EXPECT, certs):
        assert (c['Q'], c['prof'], c['M'], c['Mp']) == (Q, prof, M, Mp)
        LB = F(*c['LB'])
        Rmax = c['Rmax']
        assert Rmax == (Mp - 1 - LB).numerator // (Mp - 1 - LB).denominator
        if Rmax < 0:
            # LP bound alone covers every rho >= 0
            assert LB >= Mp, (Q, prof, LB, Mp)
            assert c['query_vals'] == []
            vals = []
        else:
            # (i) rho >= Rmax+1: LP bound alone forces W0 >= Mp
            assert LB + (Rmax + 1) > Mp - 1
            # (ii) rho <= Rmax and m >= M+1: alpha = rho/m <= rho/(M+1) <= 1/3
            assert M + 1 >= 3*Rmax
            vals = c['query_vals']
            assert len(vals) == Rmax + 1
            for rho, cv in enumerate(vals):
                assert F(cv) + rho >= Mp, (Q, prof, rho, cv, Mp)
        # (iii) finite enumeration m <= M covers the rest; its asserted
        # minima equal Mp and witnesses in witness_check_q57.py attain Mp.
        # Rmax<0 means only the LP branch applies (asserted above).
        print(f'ASSEMBLY PASS Q={Q} prof={prof} M={M} Mp={Mp} LB={LB} '
              f'Rmax={Rmax} (LB+Rmax+1={LB+Rmax+1} > {Mp-1})')
    print('ASSEMBLY ARITHMETIC PASSED')

if __name__ == '__main__':
    main()
