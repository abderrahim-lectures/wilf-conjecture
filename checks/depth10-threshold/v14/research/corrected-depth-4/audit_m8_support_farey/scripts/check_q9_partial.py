#!/usr/bin/env python3
"""Verify the partial q=9 n=3 support-{1,2} extension: exact minima
W0=0 (profile (2,1,0^6)) and W0=-1 (profile (1,2,0^6)) over all m;
profile (3,0^6) is not certified (M=182 assembly fails at rho=5).
Checks saved LP duals, CAD query tables, finite log (M=182) and
from-definitions witnesses."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from witness_eval import eval_semigroup_gens
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def main():
    # witnesses from definitions
    wit = [(61, 9, 0, [86, 87], [3,0,0,0,0,0,0,0], -9),
           (37, 9, 15, [57, 59], [2,1,0,0,0,0,0,0], 0),
           (19, 9, 5, [45, 46], [1,2,0,0,0,0,0,0], -1)]
    for m, q, rho, gens, eprof, eW in wit:
        r = eval_semigroup_gens(m, q, rho, gens)
        assert r is not None and r['prof'][1:q] == eprof and r['W0'] == eW
        print(f'Q9 WITNESS PASS m={m} rho={rho} gens={gens} p={eprof} W0={eW}')
    # finite log
    log = open(os.path.join(HERE, 'logs', 'finite_q9_n3_M182_coprime.log')).read()
    for s in ['q=9 n=3 exhaustive over coprime-generator gcd(m,b0,b1)=1 support-{1,2} configurations with m <= 182',
              'prof0 count=29738026 min_W0=-9 m=61 rho=0 u=25 v=26',
              'prof1 count=96053473 min_W0=0 m=37 rho=15 u=20 v=-15',
              'prof2 count=100446533 min_W0=-1 m=19 rho=5 u=7 v=8',
              'FINITE SUPPORT CHECK PASSED']:
        assert s in log, ('missing q9 log line', s)
    print('Q9 FINITE LOG CHECK PASSED (m<=182, gcd filter)')
    # assembly for profiles 1,2 (profile 0 fails at rho=5 with M=182)
    for prof, Mp, LB in [(1, 0, F(-55)), (2, -1, F(-63))]:
        c = json.load(open(os.path.join(HERE, 'work', f'cad_q9_p{prof}.json')))
        assert (c['Q'], c['prof'], c['M'], c['Mp']) == (9, prof, 182, Mp)
        assert F(*c['LB']) == LB
        Rmax = (Mp - 1 - LB).numerator // (Mp - 1 - LB).denominator
        assert c['Rmax'] == Rmax and 183 >= 3*Rmax
        assert LB + (Rmax + 1) > Mp - 1
        vals = c['query_vals']; assert len(vals) == Rmax + 1
        for rho, cv in enumerate(vals):
            assert F(cv) + rho >= Mp
        print(f'Q9 ASSEMBLY PASS prof={prof} M=182 Mp={Mp} LB={LB} Rmax={Rmax}')
    # profile 0: saved CAD log shows query -15 at rho=5 (M=182 fails assembly)
    import re
    txt = open(os.path.join(HERE, 'logs', 'cad_q9_p0.out')).read()
    m = re.search(r"CADRES 9 3 0 \d+ \d+ -?\d+ .*queries (\[.*\])", txt)
    assert m
    qs = eval(m.group(1))
    assert qs[5][0] == '5/183' and qs[5][1] == -15 and -15 + 5 < -9
    print('Q9 PARTIAL VERIFICATION PASSED (profiles 1,2 exact; profile 0 open)')

if __name__ == '__main__':
    main()
