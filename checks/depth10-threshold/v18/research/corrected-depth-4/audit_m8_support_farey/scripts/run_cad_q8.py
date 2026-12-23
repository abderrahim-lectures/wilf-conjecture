#!/usr/bin/env python3
"""Exact CAD (alpha<=1/3) with queries for q=8 n=3 support-{1,2} profiles.
Single profile per process; writes work/cad_q8_p{prof}.json."""
import sys, os, time, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cad_support as CAD
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
Q = 8; M = 120
Mp = {0: -6, 1: 1, 2: -3}
LB = {0: F(-29), 1: F(-38), 2: F(-44)}
prof = int(sys.argv[1])
Rmax = (Mp[prof] - 1 - LB[prof]).numerator // (Mp[prof] - 1 - LB[prof]).denominator
assert Mp[prof] - 1 - LB[prof] >= Rmax and Mp[prof] - 1 - LB[prof] < Rmax + 1
assert M + 1 >= 3 * Rmax, (prof, Rmax)
t0 = time.time()
setup, run = CAD.make_cad(Q, 3)
qs = [F(rho, M + 1) for rho in range(Rmax + 1)]
res = run(prof, qs)
vals = [v for _, v in res['queries']]
assert len(vals) == Rmax + 1
for rho, c in enumerate(vals):
    assert c + rho >= Mp[prof], ('CAD small-alpha bound failed', prof, rho, c, Mp[prof])
out = dict(Q=Q, prof=prof, M=M, Mp=Mp[prof], LB=[LB[prof].numerator, LB[prof].denominator],
           Rmax=Rmax, global_minC=res['minC'], cells=res['cells'], samples=res['samples'],
           query_vals=vals, query_fracs=[str(t) for t in qs], elapsed=round(time.time()-t0, 2))
json.dump(out, open(os.path.join(HERE, 'work', f'cad_q8_p{prof}.json'), 'w'), indent=1)
print(f'CAD PASS Q={Q} prof={prof} M={M} Mp={Mp[prof]} LB={LB[prof]} Rmax={Rmax} '
      f'global_minC={res["minC"]} cells={res["cells"]} samples={res["samples"]} time={round(time.time()-t0,2)}s')
print('  rho:c(t) bounds:', ' '.join(f'{r}:{c}' for r, c in enumerate(vals)))
