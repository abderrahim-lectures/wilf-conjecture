#!/usr/bin/env python3
"""Exact CAD certificate verifier for support-{1,2}, n=3, q=4,5,6,7.

For each (Q, profile) it runs the exact cylindrical decomposition of
cad_support.py on 0 <= alpha <= 1/3 and checks:
  * the global minimum of C=W_0-rho on the closure (recorded);
  * for every rho in 0..Rmax, min{C : alpha <= rho/(M+1)} + rho >= M_p,
    where Rmax = floor(M_p-1 - LB_LP) from the exact LP dual bound LB_LP
    (verified separately by verify_lp.py), and M is the finite-enumeration
    bound (finite_support.cpp).  Since M+1 >= 3*Rmax, every m>M with
    rho<=Rmax has alpha=rho/m <= rho/(M+1) <= 1/3.
All arithmetic is exact Fraction/integer.
"""
import sys, os, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cad_support as CAD

# (Q, prof, M, M_p, LB_LP, expected_global_minC)
CASES = [
    (4, 0, 18, -1, F(-1),      None),
    (4, 1, 18,  2, F(-4),      1),
    (4, 2, 18,  0, F(-7),      0),
    (5, 0, 49, -1, F(-6),      -6),
    (5, 1, 49,  3, F(-9),      -1),
    (5, 2, 49,  0, F(-12),     -8),
    (6, 0, 47, -3, F(-12),     -3),
    (6, 1, 47,  2, F(-15),     0),
    (6, 2, 47, -1, F(-18),     0),
    (7, 0, 90, -3, F(-19),     -10),
    (7, 1, 90,  5, F(-76,3),   -2),
    (7, 2, 90, -1, F(-30),     -15),
]

def main():
    import json
    certs = []
    for Q, prof, M, Mp, LB, expmin in CASES:
        Rmax = (Mp - 1 - LB).numerator // (Mp - 1 - LB).denominator
        assert Mp - 1 - LB >= Rmax and Mp - 1 - LB < Rmax + 1
        assert M + 1 >= 3*Rmax, (Q, prof, M, Rmax)
        if Rmax < 0:
            # LP bound alone covers every rho >= 0
            assert LB >= Mp, (Q, prof, LB, Mp)
            print(f'CAD SKIP (LP-only) Q={Q} prof={prof} M={M} Mp={Mp} LB={LB} Rmax={Rmax}')
            certs.append(dict(Q=Q, prof=prof, M=M, Mp=Mp, LB=[LB.numerator, LB.denominator],
                              Rmax=Rmax, global_minC=None, cells=0, samples=0, query_vals=[]))
            continue
        t0 = time.time()
        setup, run = CAD.make_cad(Q, 3)
        qs = [F(rho, M+1) for rho in range(Rmax + 1)]
        res = run(prof, qs)
        assert res['minC'] == expmin, (Q, prof, res['minC'], expmin)
        vals = [v for _, v in res['queries']]
        assert len(vals) == Rmax + 1
        for rho, c in enumerate(vals):
            assert c + rho >= Mp, ('CAD small-alpha bound failed', Q, prof, rho, c, Mp)
        print(f'CAD PASS Q={Q} prof={prof} M={M} Mp={Mp} LB={LB} Rmax={Rmax} '
              f'global_minC={res["minC"]} cells={res["cells"]} samples={res["samples"]} '
              f'time={round(time.time()-t0,2)}s')
        print('  rho:c(t) bounds:', ' '.join(f'{r}:{c}' for r, c in enumerate(vals)))
        certs.append(dict(Q=Q, prof=prof, M=M, Mp=Mp, LB=[LB.numerator, LB.denominator],
                          Rmax=Rmax, global_minC=res['minC'], cells=res['cells'],
                          samples=res['samples'], query_vals=vals))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cad_q57_cert.json'), 'w') as f:
        json.dump(certs, f, indent=1)
    print('EXACT Q4..Q7 N3 CAD VERIFICATION PASSED')

if __name__ == '__main__':
    main()
