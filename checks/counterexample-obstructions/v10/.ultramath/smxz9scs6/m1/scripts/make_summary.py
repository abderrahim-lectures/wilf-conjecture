#!/usr/bin/env python3
import json,hashlib,os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def sha(rel):
    p=os.path.join(ROOT,rel); h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20), b''): h.update(b)
    return h.hexdigest()
kill=os.path.join(ROOT,'certs/arith_kill_delta43.jsonl')
surv=os.path.join(ROOT,'certs/arith_surv_delta43.jsonl')
kp=kr=0; nk=0
for line in open(kill):
    if not line.strip(): continue
    nk+=1
    if '"status":"P"' in line: kp+=1
    elif '"status":"PR"' in line: kr+=1
ns=sum(1 for line in open(surv) if line.strip())
summ=dict(Delta=43, rows=nk+ns, kill=nk, kill_P=kp, kill_PR=kr,
          survivors=ns, kill_fraction=f"{nk}/{nk+ns}",
          partition_scan=dict(partitions=14008,hits=26460),
          input_baseline=dict(B=368680,K=96519,A=8016,residual=152280,
             source=".ultramath/smxym6ggh/m2/certs/delta43_presat_summary.json"),
          filter="exact per-target-level/region potential-pair capacity primitive lower bound + reflection duality",
          sha256={})
for rel in ['certs/arith_kill_delta43.jsonl','certs/arith_surv_delta43.jsonl',
            'work/alive_input.tsv','logs/filter_scan.log']:
    summ['sha256'][rel]=sha(rel)
out=os.path.join(ROOT,'certs/filter_summary.json')
with open(out,'w') as f: json.dump(summ,f,indent=1,sort_keys=True)
print(summ['rows'],summ['kill'],summ['kill_P'],summ['kill_PR'],summ['survivors'])
