#!/usr/bin/env python3
"""Exact verifier for certs/cellwise_extra_certs.json.
For each of the 14 profiles it checks that the certificate contains one
exact dual per Farey cell of order q (all cells of typewindow.cells(q)),
that every dual is feasible on every variable with y<=0, and that its
lower bound satisfies lb > H-1; hence W0-rho >= H for all semigroups of
each profile.  Exact Fraction arithmetic only."""
import sys, os, json
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model, cells
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def main():
    recs = json.load(open(os.path.join(HERE, 'certs', 'cellwise_extra_certs.json')))
    profs = sorted(set((r['q'], r['n'], tuple(r['p'])) for r in recs))
    assert len(profs) == 14, len(profs)
    byp = {}
    for r in recs:
        byp.setdefault((r['q'], r['n'], tuple(r['p'])), []).append(r)
    total = 0
    for (q, n, p), rr in sorted(byp.items()):
        cl = cells(q)
        expect = set((str(l), str(m), bool(o)) for (l, m, o) in cl)
        got = set()
        for r in rr:
            lam = F(*r['lam']); mu = F(*r['mu']); op = bool(r['is_open'])
            key = (str(lam), str(mu), op)
            assert key in expect, (key, 'not a cell')
            assert key not in got, ('duplicate cell', key)
            got.add(key)
            assert r['n'] == n and r['q'] == q and tuple(r['p']) == p
            H = r['H']
            m = model(p, q, lam, mu, op)
            assert m['N'] == r['N'] and len(m['rows']) == r['nrows']
            acc = [F(0)] * m['N']; dobj = F(0); seen = set()
            for ri, num, den in r['y']:
                assert isinstance(ri, int) and 0 <= ri < len(m['rows']) and ri not in seen
                seen.add(ri)
                yi = F(num, den)
                assert yi <= 0
                d, ub = m['rows'][ri]
                dobj += yi * F(ub)
                for k, a in d.items():
                    acc[k] += yi * F(a)
            for k in range(m['N']):
                assert acc[k] <= m['c'][k], ('infeasible', p, key, k)
            lb = m['const'] + dobj
            assert lb == F(*r['lb']), (p, key, lb, r['lb'])
            assert lb > F(H) - 1, (p, key, lb, H)
            total += 1
        assert got == expect, (p, len(got), len(expect))
        print(f'CELLWISE PASS q={q} n={n} p={p}: {len(rr)} cells, all lb > H-1={F(rr[0]["H"])-1}')
    print(f'ALL {total} CELL-WISE DUAL CERTIFICATES VERIFIED EXACTLY (14 profiles)')

if __name__ == '__main__':
    main()
