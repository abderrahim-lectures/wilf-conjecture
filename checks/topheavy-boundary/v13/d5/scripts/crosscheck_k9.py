#!/usr/bin/env python3
"""Independent cross-checks for the K=9 forced-both search:
 (a) positive controls: actual concentrated depth-4 p4=0 forced-both
     semigroups found by the inherited search_k.cpp and by search_k9_fast;
 (b) deterministic sample of K=9 cases run through the inherited,
     independently compiled search_k.cpp; found counts must match (all 0).
"""
import os, subprocess, sys, re, random
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.dirname(HERE)
FAST=os.path.join(PKG,"outputs/search_k9_fast")
INH=os.path.join(PKG,"outputs/search_k_inherited")
ALLOW=os.path.join(PKG,"data/k9_allowed_full.txt")
CASES=os.path.join(PKG,"data/k9_cases_full.txt")
CAN=os.path.join(PKG,"outputs/search_canonical.txt")

# (a) positive controls (script prints ALL OK and exits 0)
p=subprocess.run([sys.executable, os.path.join(HERE,"gen_pos_controls.py")],
                 capture_output=True,text=True)
assert p.returncode==0 and "ALL OK" in p.stdout, p.stdout[-2000:]+p.stderr[-500:]
print("[a] positive controls: fast and inherited search both find all actual semigroups")

# (b) inherited cross-check on deterministic small K=9 cases
can={}
for line in open(CAN):
    m=re.match(r"CASE9 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) nodes=(\d+) leaves=(\d+) found=(\d+)",line)
    assert m,line
    k=tuple(map(int,m.groups()[:6])); can[k]=(int(m.group(7)),int(m.group(8)),int(m.group(9)))
cases=[]
for line in open(CASES):
    p=line.split(); a2,a3,a4,de,rho,p4=map(int,[p[1],p[2],p[3],p[4],p[5],p[6]])
    key=(a2,a3,a4,de,rho,p4)
    n=can[key][0]
    cases.append((key,n))
# pick 60 smallest-node cases (deterministic sort by key), plus 10 cases with 1000<=nodes<=20000 spread
small=[k for k,n in sorted(cases) if n<=100][:60]
mid=sorted([k for k,n in cases if 1000<=n<=20000])[:10]
selected=small+mid
assert len(selected)>=60, len(selected)
def run_one(key):
    a2,a3,a4,de,rho,p4=key
    args=[INH,"9",str(a2),str(a3),str(a4),str(de),str(rho),str(rho),str(p4),"1","0","-1",ALLOW]
    try:
        out=subprocess.run(args,capture_output=True,text=True,timeout=20)
        if out.returncode!=0: return (key,"ERR",out.stdout[:80]+out.stderr[:80])
        m=re.search(r"CASE .*nodes=(\d+) leaves=(\d+) found=(\d+)",out.stdout)
        if not m: return (key,"NOPARSE",out.stdout[:80])
        return (key,int(m.group(3)),(int(m.group(1)),int(m.group(2))))
    except subprocess.TimeoutExpired:
        return (key,"TIMEOUT",None)
with ThreadPoolExecutor(max_workers=2) as ex:
    res=list(ex.map(run_one,selected))
tim= [r for r in res if r[1]=="TIMEOUT" or r[1]=="ERR" or r[1]=="NOPARSE"]
assert not tim, tim[:5]
for key,found,extra in res:
    assert found==can[key][2]==0, (key,found,can[key],extra)
print(f"[b] inherited search_k.cpp cross-check passed on {len(res)} deterministic K=9 cases (found=0 matches)")
print("CROSSCHECK K9 PASSED")
