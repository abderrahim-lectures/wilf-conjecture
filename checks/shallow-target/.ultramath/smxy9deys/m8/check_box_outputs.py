#!/usr/bin/env python3
"""Verify the deterministic outputs of the three exact box_scan segments."""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
files = [("out_2_10_k8.txt", 9778404),
         ("out_11_14_k5.txt", 66198583),
         ("out_15_k4.txt", 16152049)]
total = 0
for fn, expected in files:
    txt = open(os.path.join(HERE, fn)).read()
    m = re.search(r"^SEGMENT .* total=(\d+)$", txt, re.M)
    assert m and int(m.group(1)) == expected, (fn, m.group(1) if m else None)
    assert "VIOLATIONS T=0 C1=0 C2a=0 C2s=0 W=0" in txt, fn
    lm = re.search(r"^LEMMA .* checked=(\d+) violations=0$", txt, re.M)
    sm = re.search(r"^SUFFICIENT .* checked=(\d+) violations=0$", txt, re.M)
    assert lm and sm, fn
    assert "D_alpha vs s: less=" in txt, fn
    total += expected
assert total == 92129036, total
print("BOX SCAN OUTPUT CHECK PASSED: 3 disjoint segments, 92,129,036 valid q>=4 semigroups")
print("  violations all zero for T, C1, C2(D_alpha), C2(D=m-e), W>=0")
print("  lemma and sufficient-condition checks: 0 violations")
