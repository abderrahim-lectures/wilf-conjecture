#!/usr/bin/env python3
"""Exact verifier for certs/q456_certs.jsonl.gz: for every non-concentrated
profile p at q in {4,5,6}, 2<=n<=q-1, checks in fractions.Fraction that the
stored rational dual y<=0 satisfies A^T y <= c on every variable and
const + b^T y >= H(q,n) = B_q(n)-n(n-1).  This proves
W_0(S)-rho(S) >= H(q,n) for those profiles via the type-window bound C_T.
No floating point is used."""
import sys, os, json, gzip
from fractions import Fraction as F
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from typewindow import model

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def profiles(q, n):
    res = []
    def rec(i, rem, cur):
        if i == q - 2:
            res.append(tuple(cur + [rem])); return
        for k in range(rem + 1):
            rec(i + 1, rem - k, cur + [k])
    rec(0, n, [])
    return res

def Bval(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def verify_record(rec):
    q, n, p = rec['q'], rec['n'], tuple(rec['p'])
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    H = Bval(q, n) - n * (n - 1)
    assert rec['Lp'] == Lp and rec['H'] == H
    assert len(p) == q - 1 and sum(p) == n and p[0] >= 1 and Lp >= 1
    m = model(p, q, cellfree=True)
    N = m['N']
    acc = [F(0)] * N
    dobj = F(0)
    seen = set()
    for ri, num, den in rec['y']:
        assert 0 <= ri < len(m['rows']) and ri not in seen
        seen.add(ri)
        yi = F(num, den)
        assert yi <= 0
        d, ub = m['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] += yi * F(a)
    for k in range(N):
        assert acc[k] <= m['c'][k], (q, p, k, acc[k], m['c'][k])
    lb = m['const'] + dobj
    assert lb >= F(H), (q, p, lb, H)
    assert lb == F(rec['lb'][0], rec['lb'][1])
    return lb

def main():
    path = os.path.join(HERE, 'certs', 'q456_certs.jsonl.gz')
    recs = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            recs.append(json.loads(line))
    by = {}
    for r in recs:
        by.setdefault((r['q'], r['n']), []).append(r)
    expected = {}
    for q in (4, 5, 6):
        for n in range(2, q):
            profs = [p for p in profiles(q, n)
                     if p[0] >= 1 and sum((j - 1) * p[j - 1] for j in range(1, q)) >= 1]
            expected[(q, n)] = set(profs)
    got = {k: set(tuple(r['p']) for r in v) for k, v in by.items()}
    assert got == expected, ({k: (len(got.get(k, set())), len(expected[k])) for k in expected})
    total = 0
    minmargin = None
    for r in recs:
        lb = verify_record(r)
        total += 1
        margin = lb - F(r['H'])
        minmargin = margin if minmargin is None or margin < minmargin else minmargin
    print(f"VERIFIED {total} exact dual certificates for q in {{4,5,6}}")
    for k in sorted(expected):
        print(f"  q={k[0]} n={k[1]}: {len(expected[k])} profiles, all C_T >= H")
    print(f"minimum exact margin above H: {minmargin}")
    print("ALL Q456 NON-CONCENTRATED PROFILE CERTIFICATES VERIFIED EXACTLY")

if __name__ == '__main__':
    main()
