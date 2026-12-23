#!/usr/bin/env python3
"""Build alive_input.tsv for Delta=44 residual calls from m2 presat certs."""
import os,sys,json
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
ROOT=os.path.dirname(os.path.dirname(BASE))
sys.path.insert(0,os.path.join(BASE,'lib'))
import scan_pq1_hits as sph, pairbound as pb
cnt,hits=sph.partition_hits(9,44)
assert cnt==15761 and len(hits)==33947
presat=os.path.join(ROOT,'.ultramath','smxz9scs6','m2','certs','delta44_presat.jsonl')
recs={}
for line in open(presat):
    if line.strip():
        r=json.loads(line); recs[r['idx']]=r
assert len(recs)==len(hits)
out=os.path.join(BASE,'delta44','alive_input.tsv')
nrows=0; tot=Counter()
with open(out,'w') as f:
    f.write('#idx\trho\tm\tn1\tn2\tn3\tn4\tn5\tn6\tn7\tn8\tn9\taq\trem\n')
    for idx,h in enumerate(hits):
        r=recs[idx]; assert r['calls']==len(r['status']); tot.update(r['status'])
        n=pb.level_counts(h['lam'],h['alpha_q']); rem=h['n']-n[1]-1
        for j,ch in enumerate(r['status']):
            if ch=='R':
                rho=r['rho_lo']+j
                f.write(f"{idx}\t{rho}\t{h['m']}\t"+"\t".join(str(n[u]) for u in range(1,10))+f"\t{h['alpha_q']}\t{rem}\n")
                nrows+=1
print('presat totals',dict(tot),'residual rows',nrows)
assert nrows==223530 and tot['B']==526835 and tot['K']==139644 and tot['A']==11713
