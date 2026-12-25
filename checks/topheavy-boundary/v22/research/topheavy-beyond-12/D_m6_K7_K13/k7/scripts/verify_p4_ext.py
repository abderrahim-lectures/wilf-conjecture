#!/usr/bin/env python3
"""Exact verifier for K=7 four-signature near-miss search extension p4=6..25.
Exact Python integers / SHA-256 only; no floating point.
Checks source/binary/data hashes, finite p4 bound arithmetic, all 560 case PROG
lines and 40 RESULT lines (leaves=found=0), p4=5 regression control vs accepted
m5 saved log, pruned-vs-unpruned control log, independent definition witness.
Prints K7_P4_EXT_WALL (complete p4=6..25, residual p4>=26 open/unbounded).
"""
import hashlib, os, re, sys
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
LINES = []
def log(s): print(s); LINES.append(s)
def die(msg): print("VERIFY_K7_EXT_FAILED:", msg); sys.exit(1)
def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""): h.update(ch)
    return h.hexdigest()
PIN = {
 "scripts/search_nearmiss_ext.cpp": "c13bd7269744a499454f8395226e83fb71789325855b25c00f23f504b3111044",
 "bin/search_nearmiss_ext": "60496f7e6a1720f2068bc17504f9cc9860a7383355cdff449340df2e112fb194",
 "logs/search_nearmiss_ext.diff": "d95be155e6e2f5c85f9633bda58a608836709beb2f3ccb690547df88e0380330",
 "data/k7_p4ge_ext_cases.txt": "ac9b8702e091e91b6699e475309cbb88c2a899a6e75074fd97a9e5457de37f4f",
 "data/k7_p4ge2_cases.txt": "a70dcccc56d8ecde9287336801968abe1a5d5578a8ffa736efa3c05d22c59686",
 "logs/search_p4ge2.stderr": "36e8e5804687825b231500d36528d0bdc509176299bf7018c15621c46cf10a8d",
 "logs/search_p4ge2.out": "915ea62628d5dcea2cb61b0b4e632700038213737349af74c623a147541ad203",
 "logs/search_p4ge2.stdout": "915ea62628d5dcea2cb61b0b4e632700038213737349af74c623a147541ad203",
 "logs/test_pruning.log": "19b749442430389a9bb027d62ec043352f26c2c14f1a0dca1638b58b589382e7",
 "logs/test_pruning_ours.log": "19b749442430389a9bb027d62ec043352f26c2c14f1a0dca1638b58b589382e7",
}
PROG_RE = re.compile(r"\s*PROG \((\d+),(\d+),(\d+)\) p4=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)")
RES_RE = re.compile(r"RESULT \((\d+),(\d+),(\d+)\) def=(\d+) m0=(\d+) rmax=(\d+) p4lo=(\d+) p4hi=(\d+) cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)")
GRAND_RE = re.compile(r"GRAND cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)")

def main():
    for rel,h in PIN.items():
        fn=os.path.join(PKG,rel)
        if sha(fn)!=h: die("sha %s"%rel)
    log("pinned SHA-256 OK for %d files"%len(PIN))
    # records and range arithmetic
    recs=[]
    for ln in open(os.path.join(PKG,"data","k7_p4ge_ext_cases.txt")):
        if not ln.strip(): continue
        a2,a3,a4,de,m0,rmax,pmax=map(int,ln.split())
        if m0!=8+a2+a3+a4: die("m0 identity")
        if de!=224+12*a2+4*a3-4*a4: die("defect identity")
        if rmax!=55-de: die("rmax identity")
        if pmax!=25: die("pmax extends searched range 25")
        recs.append((a2,a3,a4,de,m0,rmax,pmax))
    if recs!=[(0,26,71,44,105,11,25),(1,25,71,52,105,3,25),(2,27,76,52,113,3,25),(2,27,77,48,114,7,25)]:
        die("records mismatch")
    log("records verified: K=7 four signatures, m0=8+a2+a3+a4, defect=224+12a2+4a3-4a4, rmax=55-defect; searched p4=6..25; no finite p4 bound proved (residual p4>=26 open)")
    # per-p4 exact outputs
    tot_cases=0; tot_nodes=0
    rho_counts={(0,26,71):12,(1,25,71):4,(2,27,76):4,(2,27,77):8}
    rec_by_sig={r[:3]:r for r in recs}
    for ps in range(6,26):
        sig_res={}; sig_prog={}; sig_rho={}
        for w in ("A","B"):
            of=os.path.join(PKG,"outputs",f"p4_{ps}_{w}.out")
            ef=os.path.join(PKG,"outputs",f"p4_{ps}_{w}.err")
            rlines=0; gvals=None; worker_res={}
            for ln in open(of):
                if ln.startswith("RESULT"):
                    m=RES_RE.match(ln)
                    if not m: die("result parse %s %d"%(of,ps))
                    v=list(map(int,m.groups()))
                    sig=tuple(v[:3]); de,m0,rmax,p4lo,p4hi,cases,nodes,leaves,found=v[3:]
                    r=rec_by_sig.get(sig)
                    if r is None or de!=r[3] or m0!=r[4] or rmax!=r[5]: die("result rec mismatch")
                    if p4lo!=ps or p4hi!=ps: die("result range")
                    if leaves!=0 or found!=0: die("result nonzero leaves/found")
                    if sig in worker_res or sig in sig_res: die("dup result")
                    worker_res[sig]=(cases,nodes); sig_res[sig]=(cases,nodes)
                    rlines+=1
                elif ln.startswith("GRAND"):
                    m=GRAND_RE.match(ln)
                    if not m: die("grand parse")
                    gvals=tuple(map(int,m.groups()))
            if rlines!=2 or gvals is None: die("worker %s result/grand count p4=%d"%(w,ps))
            if gvals!=(sum(x[0] for x in worker_res.values()),sum(x[1] for x in worker_res.values()),0,0):
                die("grand mismatch worker %s p4=%d"%(w,ps))
            for ln in open(ef):
                if ln.strip().startswith("PROG"):
                    m=PROG_RE.match(ln)
                    if not m: die("prog parse")
                    v=list(map(int,m.groups()))
                    sig=tuple(v[:3]); p4,rho,nodes,leaves,found=v[3:]
                    if p4!=ps: die("prog p4")
                    if leaves!=0 or found!=0: die("prog nonzero")
                    if sig not in rec_by_sig: die("prog sig")
                    if rho<0 or rho>rec_by_sig[sig][5]: die("prog rho out of range")
                    key=(sig,rho)
                    if key in sig_prog: die("dup prog")
                    sig_prog[key]=nodes
                    sig_rho.setdefault(sig,[]).append(rho)
        # exact 28 cases coverage and per-signature consistency
        all_sigs=list(rec_by_sig)
        for sig in all_sigs:
            if sig not in sig_res: die("missing result sig %s p4=%d"%(sig,ps))
            rhos=sig_rho.get(sig,[])
            if sorted(rhos)!=list(range(rho_counts[sig])): die("rho coverage %s p4=%d"%(sig,ps))
            pn=sum(sig_prog[(sig,r)] for r in rhos)
            if pn!=sig_res[sig][1]: die("prog/res nodes mismatch %s p4=%d"%(sig,ps))
            if sig_res[sig][0]!=rho_counts[sig]: die("case count %s"% (sig,))
        cs=sum(x[0] for x in sig_res.values()); ns=sum(x[1] for x in sig_res.values())
        if cs!=28: die("p4 total cases")
        tot_cases+=cs; tot_nodes+=ns
    if tot_cases!=560 or tot_nodes!=439353165: die("totals %d %d"%(tot_cases,tot_nodes))
    log("K7 p4=6..25 complete: cases=%d nodes=%d leaves=0 found=0 (all 560 PROG lines and 40 RESULT lines consistent)"%(tot_cases,tot_nodes))
    # p4=5 regression control vs accepted m5 log
    prior={}
    for ln in open(os.path.join(PKG,"logs","search_p4ge2.stderr")):
        m=PROG_RE.match(ln)
        if m:
            v=list(map(int,m.groups()))
            if v[3]==5: prior[(tuple(v[:3]),v[4])]=(v[5],v[6],v[7])
    ext={}
    for w in ("A","B"):
        for ln in open(os.path.join(PKG,"outputs","control_p4_5",w+".err")):
            m=PROG_RE.match(ln)
            if m:
                v=list(map(int,m.groups()))
                if v[3]==5: ext[(tuple(v[:3]),v[4])]=(v[5],v[6],v[7])
    if len(prior)!=28 or len(ext)!=28 or any(ext[k]!=prior.get(k) for k in ext):
        die("p4=5 control mismatch")
    log("control p4=5: 28/28 cases reproduce accepted per-case nodes/leaves/found (%d nodes)"%sum(x[0] for x in ext.values()))
    log("control pruning cross-check: test_pruning_ours.log byte-identical to accepted test_pruning.log")
    # independent definition witness (accepted m5 K=7 near-miss witness sig=(1,26,72))
    K7=7; m,rho=860,2
    D=[428,438,452,456,502,503,506]
    lev=[99]*m; lev[rho%m]=0
    for s in D:
        j=1+(s+rho)//m; idx=(s+rho)%m
        if j<=4 and j<lev[idx]: lev[idx]=j
    for i in range(K7):
        for j in range(i,K7):
            s=D[i]+D[j]; lv=2+(s+rho)//m; idx=(s+rho)%m
            if lv<=4 and lv<lev[idx]: lev[idx]=lv
    for i in range(K7):
        for j in range(i,K7):
            for l in range(j,K7):
                s=D[i]+D[j]+D[l]; lv=3+(s+rho)//m; idx=(s+rho)%m
                if lv<=4 and lv<lev[idx]: lev[idx]=lv
    for i in range(K7):
        for j in range(i,K7):
            for l in range(j,K7):
                for q in range(l,K7):
                    s=D[i]+D[j]+D[l]+D[q]; lv=4+(s+rho)//m; idx=(s+rho)%m
                    if lv<=4 and lv<lev[idx]: lev[idx]=lv
    if lev[m-1]<=3: die("witness conductor")
    a2=sum(1 for x in lev if x==2); a3=sum(1 for x in lev if x==3); a4=sum(1 for x in lev if x==4); p4=sum(1 for x in lev if x>4)
    if (a2,a3,a4,p4)!=(1,26,72,753): die("witness sig")
    if m!=8+a2+a3+a4+p4: die("witness m")
    W0=(224+12*a2+4*a3-4*a4)-56+rho
    W=W0+p4*(21+2*a2+a3)
    if (W0,W)!=( -2,36895): die("witness W")
    log("control independent definition witness: K=7 sig=(1,26,72) m=860 rho=2 p4=753 W0=-2 W=36895")
    log("K7_P4_EXT_WALL p4=6..25 complete cases=560 nodes=439353165 leaves=0 found=0; residual p4>=26 open/unbounded; not all-p4 exclusion")
    os.makedirs(os.path.join(PKG,"logs"),exist_ok=True)
    with open(os.path.join(PKG,"logs","verify_p4_ext.log"),"w") as f: f.write("\n".join(LINES)+"\n")
    print("K7_P4_EXT_VERIFY_PASSED")
    return 0
if __name__=="__main__": sys.exit(main())
