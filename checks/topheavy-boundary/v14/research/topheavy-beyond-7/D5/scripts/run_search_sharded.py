#!/usr/bin/env python3
"""Deterministic resumable sharded driver for the K=10 forced-both exact search.

Runs `search_k10_batch --batch10 cases allow shard_out shard_idx num_shards cap`
for shards 0..num_shards-1 (resumable: each shard file keeps completed CASE10 lines),
then merges by the canonical case-file order into `outfile` and checks full coverage.
Exact integer arithmetic only.
"""
import os, sys, subprocess, hashlib
from concurrent.futures import ThreadPoolExecutor

def sha(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda:f.read(1<<20),b''): h.update(ch)
    return h.hexdigest()

def key_of_case(line):
    p=line.split()
    # forced a2 a3 a4 def rho p4 cnt
    return (int(p[1]),int(p[2]),int(p[3]),int(p[4]),int(p[5]),int(p[6]))

def key_of_out(line):
    p=line.split()
    # CASE10 a2 a3 a4 def rho p4 nodes=...
    return (int(p[1]),int(p[2]),int(p[3]),int(p[4]),int(p[5]),int(p[6]))

def main():
    if len(sys.argv)<5:
        print("usage: run_search_sharded.py casesfile allowfile outfile num_shards [nodecap]"); sys.exit(2)
    cases,allow,outfile=sys.argv[1:4]; nsh=int(sys.argv[4]); cap=sys.argv[5] if len(sys.argv)>5 else "-1"
    here=os.path.dirname(os.path.abspath(__file__)); pkg=os.path.dirname(here)
    binary=os.path.join(pkg,"outputs","search_k10_batch")
    shdir=os.path.join(pkg,"outputs","shards"); os.makedirs(shdir,exist_ok=True)
    outs=[os.path.join(shdir,f"shard_{i}of{nsh}.txt") for i in range(nsh)]
    def run(i):
        cmd=[binary,"--batch10",cases,allow,outs[i],str(i),str(nsh),cap]
        with open(os.path.join(pkg,"logs",f"search_shard{i}of{nsh}.log"),"a") as lg:
            lg.write("CMD "+" ".join(cmd)+"\n"); lg.flush()
            r=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=lg)
        if r.returncode!=0:
            raise SystemExit(f"shard {i} failed rc={r.returncode}")
    with ThreadPoolExecutor(max_workers=nsh) as ex:
        list(ex.map(run,range(nsh)))
    # merge: map key -> line, require complete coverage and no CAPPED for cap -1
    allm={}
    for i,fn in enumerate(outs):
        if not os.path.exists(fn): continue
        for line in open(fn):
            if not line.startswith("CASE10 "): continue
            if "CAPPED" in line:
                if cap=="-1": raise SystemExit(f"CAPPED line in final output shard {i}")
                continue
            k=key_of_out(line)
            if k in allm and allm[k]!=line:
                raise SystemExit(f"conflicting duplicate key {k}")
            allm[k]=line
    lines=[]; seen=set()
    for line in open(cases):
        if not line.strip(): continue
        k=key_of_case(line)
        if k in seen: raise SystemExit(f"duplicate case key {k}")
        seen.add(k)
        if k not in allm: raise SystemExit(f"missing case {k}")
        lines.append(allm[k])
    if len(lines)!=len(seen): raise SystemExit("case count mismatch")
    extra=set(allm)-seen
    if extra: raise SystemExit(f"extra output keys {len(extra)}")
    tmp=outfile+".tmp"
    with open(tmp,"w") as f: f.writelines(lines)
    os.replace(tmp,outfile)
    nodes=0
    for l in lines:
        for tok in l.split():
            if tok.startswith("nodes="): nodes+=int(tok.split("=")[1])
    print(f"MERGED {len(lines)} cases -> {outfile} SHA256 {sha(outfile)} total_nodes {nodes}")

if __name__=="__main__": main()
