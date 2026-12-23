#!/usr/bin/env python3
"""Mechanical exact assembly check for q=8 n=3 from LP duals, CAD query
certificates, and finite enumeration.  Exact Fraction arithmetic only."""
import json, os
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPECT = [(0, 120, -6, F(-29)), (1, 120, 1, F(-38)), (2, 120, -3, F(-44))]

def main():
    for prof, M, Mp, LB in EXPECT:
        c = json.load(open(os.path.join(HERE, 'work', f'cad_q8_p{prof}.json')))
        assert (c['Q'], c['prof'], c['M'], c['Mp']) == (8, prof, M, Mp)
        assert F(*c['LB']) == LB
        Rmax = c['Rmax']
        assert Rmax == (Mp - 1 - LB).numerator // (Mp - 1 - LB).denominator
        # (i) rho >= Rmax+1: LP bound alone forces W0 >= Mp
        assert LB + (Rmax + 1) > Mp - 1
        # (ii) rho <= Rmax, m >= M+1: alpha <= rho/(M+1) <= 1/3
        assert M + 1 >= 3 * Rmax
        vals = c['query_vals']
        assert len(vals) == Rmax + 1
        assert c['query_fracs'] == [str(F(rho, M + 1)) for rho in range(Rmax + 1)]
        for rho, cv in enumerate(vals):
            assert F(cv) + rho >= Mp, (prof, rho, cv, Mp)
        print(f'ASSEMBLY PASS q=8 prof={prof} M={M} Mp={Mp} LB={LB} Rmax={Rmax} '
              f'(LB+Rmax+1={LB+Rmax+1} > {Mp-1})')
    print('ASSEMBLY ARITHMETIC PASSED (q=8 n=3)')

if __name__ == '__main__':
    main()
