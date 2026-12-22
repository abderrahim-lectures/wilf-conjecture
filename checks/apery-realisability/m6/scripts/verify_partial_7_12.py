#!/usr/bin/env python3
"""Exact verifier for certs/q7_12_partial_certs.jsonl.gz (q=7..9 full n<q
ranges as listed, q=10,11,12 n=2..5).  Rebuilds every model, checks every
dual in Fraction, coverage, and prints exception counts per (q,n)."""
import sys, os, json, gzip
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model
from h_farey import H_cell

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RANGES = [(7, 6), (8, 7), (9, 8), (10, 5), (11, 5), (12, 5)]

def profiles(q, n):
    res = []
    def rec(i, rem, cur):
        if i == q - 2:
            res.append(tuple(cur + [rem])); return
        for k in range(rem + 1):
            rec(i + 1, rem - k, cur + [k])
    rec(0, n, [])
    return res

def main():
    path = os.path.join(HERE, 'certs', 'q7_12_partial_certs.jsonl.gz')
    recs = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            recs.append(json.loads(line))
    Hcache = {}
    def Hval(q, n):
        if (q, n) not in Hcache:
            Hcache[(q, n)] = H_cell(q, n)[0]
        return Hcache[(q, n)]
    expected = {}
    for q, nmax in RANGES:
        for n in range(2, nmax + 1):
            expected[(q, n)] = set(p for p in profiles(q, n)
                                   if p[0] >= 1 and sum((j - 1) * p[j - 1] for j in range(1, q)) >= 1)
    got = {}
    exc_by = {}
    proved = 0
    for rec in recs:
        q, n, p = rec['q'], rec['n'], tuple(rec['p'])
        got.setdefault((q, n), set()).add(p)
        H = Hval(q, n)
        assert rec['H'] == H
        Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
        assert rec['Lp'] == Lp and Lp >= 1
        m = model(p, q, cellfree=True)
        acc = [F(0)] * m['N']; dobj = F(0); seen = set()
        for ri, num, den in rec['y']:
            assert 0 <= ri < len(m['rows']) and ri not in seen
            seen.add(ri); yi = F(num, den); assert yi <= 0
            d, ub = m['rows'][ri]; dobj += yi * F(ub)
            for k, a in d.items(): acc[k] += yi * F(a)
        for k in range(m['N']):
            assert acc[k] <= m['c'][k]
        lb = m['const'] + dobj
        assert lb == F(rec['lb'][0], rec['lb'][1])
        if lb > F(H) - 1:
            assert rec['proved_H'] is True; proved += 1
        else:
            assert rec['proved_H'] is False
            exc_by[(q, n)] = exc_by.get((q, n), 0) + 1
    assert got == expected, "coverage mismatch"
    assert sum(len(v) for v in expected.values()) == len(recs)
    print(f"VERIFIED {len(recs)} exact dual certificates (q=7..12 partial grid)")
    print(f"proved_H={proved}, exceptions={sum(exc_by.values())}")
    for k in sorted(exc_by):
        print(f"  exceptions q={k[0]} n={k[1]}: {exc_by[k]}")
    print("ALL Q7-12 PARTIAL CERTIFICATES VERIFIED EXACTLY")

if __name__ == '__main__':
    main()
