#!/usr/bin/env python3
"""Feasible exact partial search at K=10.
Selects all forced-both K=10 signatures with exactly one surviving (sig,rho)
case and alpha_2 in {2,3,6,7,8,9,13} (11 signatures / 11 rho-cases), runs the
exact search_k9_fast binary in K=10 mode, and writes canonical results.
This is a partial result only: 648 signatures / 15669 cases remain unsearched.
"""
import os, subprocess, re, hashlib
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.dirname(HERE)
FAST=os.path.join(PKG,"outputs/search_k9_fast")
ALLOW=os.path.join(PKG,"data/k10_allowed_full.txt")
CASES=os.path.join(PKG,"data/k10_cases_full.txt")
OUT=os.path.join(PKG,"outputs/k10_partial_search.txt")
cases=[]
for l in open(CASES):
    p=l.split(); cases.append((p[0],*map(int,p[1:])))
assert len(cases)==15680
cnt=Counter((c[1],c[2],c[3]) for c in cases)
sel=[c for c in cases if cnt[(c[1],c[2],c[3])]==1 and c[1] in {2,3,6,7,8,9,13}]
assert len(sel)==11, len(sel)
lines=[]; tot=0
for c in sorted(sel,key=lambda x:(x[1],x[2],x[3],x[5])):
    cat,a2,a3,a4,de,rho,p4,n=c
    args=[FAST,"10",str(a2),str(a3),str(a4),str(de),str(rho),str(rho),str(p4),"1","0","-1",ALLOW]
    r=subprocess.run(args,capture_output=True,text=True)
    assert r.returncode==0, r.stdout+r.stderr
    m=re.search(r"CASE m=\d+ rho=\d+ nodes=(\d+) leaves=(\d+) found=(\d+) (CAPPED )?D=\[([0-9,]+)\]",r.stdout)
    assert m, r.stdout
    assert not m.group(4)
    nodes,leaves,found=int(m.group(1)),int(m.group(2)),int(m.group(3))
    assert leaves==0 and found==0
    tot+=nodes
    lines.append(f"CASE10 {a2} {a3} {a4} {de} {rho} {p4} nodes={nodes} leaves={leaves} found={found} D=[{m.group(5)}]\n")
    print(f"searched K10 sig=({a2},{a3},{a4}) rho={rho} nodes={nodes} leaves=0 found=0")
with open(OUT,"w") as f: f.writelines(lines)
print(f"K10 PARTIAL SEARCH: 11/15680 cases, 11/657 signatures; nodes={tot}, leaves=0, found=0")
print("sha256", hashlib.sha256(open(OUT,"rb").read()).hexdigest())
