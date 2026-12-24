#!/usr/bin/env python3
"""Convert the inherited reduce_nonforced.py outputs into search-ready K=8 case
and allowed files with exact dmax = MAXA - min(g) and category 'nonforced'.

Input files (produced by src/inherited/reduce_nonforced.py 8 --d3 exact --write):
  data/k8_nonforced_cases_reduced.txt   : nonforced a a3 a4 de rho p4 nallow
  data/k8_nonforced_allowed_reduced.txt : a a3 a4 rho p4 nonforced U V W
Outputs:
  data/k8_189_cases.txt   : cat a a3 a4 de rho p4 dmax nallow  (sorted sig,rho,p4)
  data/k8_189_allowed.txt : a a3 a4 rho p4 cat U V W (ordered by case then g,V,W)
Exact integers only.
"""
import os, sys, hashlib
from collections import defaultdict, Counter

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(PKG, "data")
K = 8
MAXA = 36

def sha(fn):
    return hashlib.sha256(open(fn, "rb").read()).hexdigest()

def main():
    allowed = defaultdict(list)
    for line in open(os.path.join(DATA, "k8_nonforced_allowed_reduced.txt")):
        p = line.split()
        if not p: continue
        a, a3, a4, rho, p4 = map(int, p[:5])
        cat = p[5]; U, V, W = map(int, p[6:9])
        assert cat == "nonforced"
        allowed[(a, a3, a4, rho, p4)].append((U, V, W))
    cases = []
    for line in open(os.path.join(DATA, "k8_nonforced_cases_reduced.txt")):
        p = line.split()
        if not p: continue
        cat = p[0]; a, a3, a4, de, rho, p4, nallow = map(int, p[1:])
        assert cat == "nonforced"
        key = (a, a3, a4, rho, p4)
        key2 = (a, a3, a4, p4, rho)
        al = allowed.pop(key, None)
        if al is None:
            # fall through to key2 for cross-check
            al = allowed.pop(key2, None)
        assert al is not None, key
        assert len(al) == nallow, (key, len(al), nallow)
        assert len(set(al)) == len(al)
        ming = min(a + U for (U, V, W) in al)
        dmax = MAXA - ming
        assert 0 <= dmax <= MAXA
        cases.append((a, a3, a4, de, rho, p4, dmax, nallow, al))
    assert not allowed, "unused allowed keys: %d" % len(allowed)
    assert len(cases) == len(set((c[0], c[1], c[2], c[4], c[5]) for c in cases))
    cases.sort(key=lambda c: (c[0], c[1], c[2], c[4], c[5]))
    with open(os.path.join(DATA, "k8_189_cases.txt"), "w") as f:
        for a, a3, a4, de, rho, p4, dmax, nallow, al in cases:
            f.write("nonforced %d %d %d %d %d %d %d %d\n" % (a, a3, a4, de, rho, p4, dmax, nallow))
    with open(os.path.join(DATA, "k8_189_allowed.txt"), "w") as f:
        for a, a3, a4, de, rho, p4, dmax, nallow, al in cases:
            for U, V, W in sorted(al, key=lambda t: (a + t[0], t[1], t[2])):
                f.write("%d %d %d %d %d nonforced %d %d %d\n" % (a, a3, a4, rho, p4, U, V, W))
    p4c = Counter(c[5] for c in cases)
    dmaxc = Counter(c[6] for c in cases)
    print("cases", len(cases), "p4", dict(p4c), "max nallow", max(c[7] for c in cases),
          "min/max dmax", min(dmaxc), max(dmaxc))
    print("total allowed rows", sum(c[7] for c in cases))
    print("sha cases", sha(os.path.join(DATA, "k8_189_cases.txt")))
    print("sha allowed", sha(os.path.join(DATA, "k8_189_allowed.txt")))
    print("dmax histogram (top):", sorted(dmaxc.items())[:10], "...", sorted(dmaxc.items())[-5:])
    return 0

if __name__ == "__main__":
    sys.exit(main())
