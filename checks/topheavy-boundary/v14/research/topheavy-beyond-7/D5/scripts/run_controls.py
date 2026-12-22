#!/usr/bin/env python3
"""Positive controls for the slot-bound-pruned K=10 search.

For every stored actual concentrated depth-4 p4=0 forced-both semigroup control
(K=4,5,6; 139 controls: 13 accepted prior controls + 126 generated with the
accepted gen_pos_controls construction), run both the new pruned search binary
(search_k10_batch, single-case mode) and the baseline accepted search binary
(search_k9_fast_ref, identical search model without the new Golomb/slot
pruning) with the control's own allowed (U,V,W) row.  Require every control to
be found by both and require the exact same found count.
Exact integer arithmetic only.
"""
import os, sys, subprocess, re

HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.dirname(HERE)
NEW=os.path.join(PKG,"outputs","search_k10_batch")
REF=os.path.join(PKG,"outputs","search_k9_fast_ref")
MAN=os.path.join(PKG,"data","pos_manifest.txt")

def run_one(binary,K,a2,a3,a4,rho,p4,fn):
    args=[binary,str(K),str(a2),str(a3),str(a4),"0",str(rho),str(rho),str(p4),"1","0","-1",fn]
    p=subprocess.run(args,capture_output=True,text=True)
    assert p.returncode==0,(binary,fn,p.returncode,p.stdout,p.stderr)
    m=re.search(r"CASE m=\d+ rho=\d+ nodes=(\d+) leaves=(\d+) found=(\d+)( CAPPED)? D=\[([0-9,]+)\]",p.stdout)
    assert m,(binary,fn,p.stdout)
    assert not m.group(4)
    return int(m.group(1)),int(m.group(2)),int(m.group(3))

rows=[]
for line in open(MAN):
    p=line.split(); rows.append((p[0],*map(int,p[1:10])))
assert len(rows)==139,len(rows)
ok=0; new_nodes=0; ref_nodes=0
byK={}
for fn,K,a2,a3,a4,rho,p4,U,V,W in rows:
    absfn=os.path.join(PKG,fn) if not os.path.isabs(fn) else fn
    assert os.path.exists(absfn),absfn
    n1,l1,f1=run_one(NEW,K,a2,a3,a4,rho,p4,absfn)
    n2,l2,f2=run_one(REF,K,a2,a3,a4,rho,p4,absfn)
    assert f1>=1 and f1==f2,(fn,K,(a2,a3,a4),rho,f1,f2)
    assert l1>=f1 and l2>=f2
    ok+=1; new_nodes+=n1; ref_nodes+=n2
    byK[K]=byK.get(K,0)+1
print(f"POSITIVE CONTROLS PASSED: {ok} actual semigroups (by K: {dict(sorted(byK.items()))}); new-pruned nodes={new_nodes}; baseline nodes={ref_nodes}; pruned vs baseline found counts equal on every control")
