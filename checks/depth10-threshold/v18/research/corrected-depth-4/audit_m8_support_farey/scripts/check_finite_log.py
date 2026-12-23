#!/usr/bin/env python3
"""Check the exact C++ finite-enumeration output for q=8 n=3, M=120
(coprime-generator configuration filter gcd(m,b0,b1)=1)."""
import sys
log = open(sys.argv[1]).read()
need = [
 "q=8 n=3 exhaustive over coprime-generator gcd(m,b0,b1)=1 support-{1,2} configurations with m <= 120",
 "prof0 count=5251502 min_W0=-6 m=34 rho=0 u=26 v=27",
 "prof1 count=17249197 min_W0=1 m=39 rho=10 u=27 v=-10",
 "prof2 count=18266319 min_W0=-3 m=30 rho=9 u=-9 v=-8",
 "global_min_W0=-6",
 "FINITE SUPPORT CHECK PASSED",
]
for s in need:
    assert s in log, ('missing', s)
print('FINITE ENUMERATION OUTPUT CHECK PASSED (q=8 n=3, m<=120, gcd filter)')
