#!/usr/bin/env python3
"""Exact verifier for the K=10 partial reduction and 11-case partial search.
Re-runs the K=10 auxiliary enumeration stream through the independent
validator/reducer analyze_k10, checks all data-file hashes, and re-runs the
11-case partial exact search. Exact integer arithmetic only.
"""
import os, sys, hashlib, subprocess, re
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.dirname(HERE)
DAT=os.path.join(PKG,"data"); OUT=os.path.join(PKG,"outputs")
def sha(fn):
    h=hashlib.sha256()
    with open(fn,"rb") as f:
        for ch in iter(lambda:f.read(1<<20),b""): h.update(ch)
    return h.hexdigest()
EXPECT={
 os.path.join(DAT,"k10_signatures_all.txt"):"c8c4ce370c59940f46ed1f3bad805767fb1b01ccec61cd1c3ca4bd9861ebdfaa",
 os.path.join(DAT,"k10_forced.txt"):"5f53c38873ef99dcb84828644b74e17133cb7a73e28c1fe2bc33526b2c5cc5de",
 os.path.join(DAT,"k10_survD3.txt"):"06cf8ac8f2d0c77ab15647532492266ed18953730122d3a0a82df7d20f48a2b5",
 os.path.join(DAT,"k10_cases_full.txt"):"88027c0f2045ca82abf02439b1be23cf95fdb280563df35d650572e1df5efc41",
 os.path.join(DAT,"k10_allowed_full.txt"):"5d145dc364a5481d68adf71cbdc86c04cf869da9333fea910c1591ebeb3212e0",
 os.path.join(OUT,"k10_partial_search.txt"):"5841252446ca6f38c2c549b4f1a191f26c5f98f8494c3e9283fdc233ca0e184b",
 os.path.join(HERE,"enum_abstract_inherited.cpp"):"97ea93e2a52825b9fe1e675b2f1cedf79a27ae1c495633c64273590a8b0d5c01",
 os.path.join(HERE,"analyze_k10.cpp"):"5a3ca9aee9f6c69da5cf268785fde4bc45411fbe48fca9a4b9244ce596762243",
 os.path.join(OUT,"analyze_k10"):"6df59c2c6960475c3036b114ef2b205e99cf286f5c0e9403fa3b5a38179bb58d",
 os.path.join(OUT,"enum_abstract"):"32c3ca7accf401482ce650560ac7aae2a4a6d64a3de5e1895f894507a5c11bc8",
}
for fn,h in EXPECT.items():
    assert os.path.exists(fn),fn
    assert sha(fn)==h,(fn,sha(fn),h)
print("[1] K10 saved-data and inherited-source SHA-256 hashes match")

cmd = "./outputs/enum_abstract 10 1 | ./outputs/analyze_k10"
p = subprocess.run(["bash","-c",cmd], cwd=PKG, capture_output=True, text=True)
assert p.returncode==0, p.stdout+p.stderr
expected_out = ("VALIDATED nsol=13144005 signatures=2043\n"
                "FORCED 775 NONFORCED 1268\n"
                "BOUNDA kills=102 leaves=673\n"
                "D3 kills=16 leaves_sigs=657 cases_p4zero=15680 total_cases=15680 pmax1_sigs=52\n")
assert p.stdout==expected_out, p.stdout
assert sha(os.path.join(DAT,"k10_cases_full.txt"))==EXPECT[os.path.join(DAT,"k10_cases_full.txt")]
assert sha(os.path.join(DAT,"k10_allowed_full.txt"))==EXPECT[os.path.join(DAT,"k10_allowed_full.txt")]
print("[2] K10 enumeration re-validated: 13,144,005 aux solutions, 2043 signatures; forced 775; boundA kills 102; sharp D3 kills 16 leaving 657 signatures / 15680 p4=0 cases")

# structure of reduction files
forced=[tuple(map(int,l.split())) for l in open(os.path.join(DAT,"k10_forced.txt"))]
surv=[tuple(map(int,l.split())) for l in open(os.path.join(DAT,"k10_survD3.txt"))]
assert len(forced)==775 and len(surv)==657 and set(surv)<=set(forced)
cases=[]
for l in open(os.path.join(DAT,"k10_cases_full.txt")):
    p=l.split(); assert p[0]=="forced" and len(p)==8 and p[6]=="0"
    cases.append((int(p[1]),int(p[2]),int(p[3]),int(p[4]),int(p[5]),int(p[6]),int(p[7])))
assert len(cases)==15680 and len(set((c[0],c[1],c[2]) for c in cases))==657
ac=Counter()
for l in open(os.path.join(DAT,"k10_allowed_full.txt")):
    p=l.split(); assert len(p)==9 and p[5]=="forced"
    a2,a3,a4,rho,p4=map(int,[p[0],p[1],p[2],p[3],p[4]])
    U,V,W=map(int,[p[6],p[7],p[8]])
    assert U==55-a2
    ac[(a2,a3,a4,rho,p4)]+=1
for c in cases: assert ac[(c[0],c[1],c[2],c[4],c[5])]==c[6]

# partial search rerun (11 cases)
r=subprocess.run([sys.executable, os.path.join(HERE,"run_k10_partial.py")], cwd=PKG, capture_output=True, text=True)
assert r.returncode==0, r.stdout+r.stderr
assert "K10 PARTIAL SEARCH: 11/15680 cases, 11/657 signatures; nodes=98740, leaves=0, found=0" in r.stdout
assert sha(os.path.join(OUT,"k10_partial_search.txt"))==EXPECT[os.path.join(OUT,"k10_partial_search.txt")]
lines=open(os.path.join(OUT,"k10_partial_search.txt")).read().strip().split("\n")
assert len(lines)==11
pat=re.compile(r"^CASE10 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\]$")
tot=0
for l in lines:
    m=pat.match(l); assert m,l
    assert int(m.group(8))==0 and int(m.group(9))==0
    tot+=int(m.group(7))
assert tot==98740
print("[3] K10 partial search re-verified: 11 signatures/cases, nodes=98740, leaves=0, found=0")
print("VERIFY K10 PARTIAL PASSED")
