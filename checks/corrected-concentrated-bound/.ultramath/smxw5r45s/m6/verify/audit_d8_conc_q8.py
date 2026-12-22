#!/usr/bin/env python3
"""Independent exact verification of the m3 (d8) concentrated q=8 LP duals.

Reconstructs the relaxation (T_r caps, condensed Macaulay bands, scaling
inequality (SC)) solely from the mathematical definitions and checks every
rational dual certificate in conc_q8_certs.json with fractions.Fraction.
"""
from fractions import Fraction as F
from math import comb
import json, os


def B(n, r):
    return comb(n + r - 2, r)


def K(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def build(n):
    q = 8
    vs = [(j, r) for r in range(2, q + 1) for j in range(r, min(q, 2 * r - 1) + 1)]
    idx = {v: i for i, v in enumerate(vs)}
    N = len(vs)
    c = [F(n * (q - j) - q) for (j, r) in vs]
    rows = []
    # T_r <= B(n,r)
    for r in range(2, q + 1):
        d = {idx[(j, r)]: 1 for j in range(r, min(q, 2 * r - 1) + 1)}
        rows.append((('T', r), d, F(B(n, r))))
    # condensed Macaulay: r h_r^(w) <= (n+r-2) h_{r-1}^(w), h_1^(w)=n-1
    h1 = n - 1
    for r in range(2, q + 1):
        for w in range(1, q - r + 2):
            d = {}
            for j in range(r, min(q, r + w - 1) + 1):
                if (j, r) in idx:
                    d[idx[(j, r)]] = d.get(idx[(j, r)], 0) + r
            if r == 2:
                if d:
                    rows.append((('M', r, w), d, F((h1 + 1) * h1)))
            else:
                for j in range(r - 1, min(q, r + w - 2) + 1):
                    if (j, r - 1) in idx:
                        d[idx[(j, r - 1)]] = d.get(idx[(j, r - 1)], 0) - (h1 + r - 1)
                if d:
                    rows.append((('M', r, w), d, F(0)))
    # scaling inequality (SC): beta_{5,3} + T_6 <= B(n,6)
    d = {idx[(5, 3)]: 1}
    for j in range(6, min(q, 2 * 6 - 1) + 1):
        if (j, 6) in idx:
            d[idx[(j, 6)]] = d.get(idx[(j, 6)], 0) + 1
    rows.append((('SC',), d, F(B(n, 6))))
    return vs, idx, c, rows


def main():
    root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
    data = json.load(open(os.path.join(root, '.ultramath/smxw5r45s/m3/conc_q8_certs.json')))
    assert data['q'] == 8
    certs = data['certs']
    assert set(certs.keys()) == {str(n) for n in range(3, 9)}
    for n in range(3, 9):
        cert = certs[str(n)]
        vs, idx, c, rows = build(n)
        lab_to_i = {row[0]: i for i, row in enumerate(rows)}
        y = [F(0)] * len(rows)
        for lab, val in cert['dual']:
            lab_t = tuple(lab)
            if lab_t not in lab_to_i:
                raise AssertionError(('unknown row label', lab))
            y[lab_to_i[lab_t]] += F(val)
        assert all(yi <= 0 for yi in y), ('dual sign', n)
        acc = [F(0)] * len(vs)
        for i, yi in enumerate(y):
            if yi:
                for k, v in rows[i][1].items():
                    acc[k] += F(v) * yi
        for k in range(len(vs)):
            assert acc[k] <= c[k], ('dual infeasible', n, vs[k], acc[k], c[k])
        dualobj = sum(F(rows[i][2]) * y[i] for i in range(len(rows)))
        lb = F(K(8, n)) + dualobj
        assert lb == F(cert['lb']), (n, lb, cert['lb'])
        assert lb == 0, (n, lb)
        print(f"n={n}: dual feasible exactly; lower bound on strong gap = {lb}")
    print("d8 concentrated q=8 certificates independently verified (all lb=0).")


if __name__ == '__main__':
    main()
