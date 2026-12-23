#!/usr/bin/env python3
"""Deterministic balanced shards of the Delta=43 filter survivors (allocations from surv_allocs.jsonl)."""
import json,sys,os
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
# actual repo root is 3 levels up from research/counterexample-construction-6/scripts? scripts->cc6->research->repo yes
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
def main():
    src=os.path.join(HERE,'..','work','surv_allocs.jsonl')
    # fallback to scratch if not copied yet
    if not os.path.exists(src):
        src=os.path.join(ROOT,'.scratch','cc6','surv_allocs.jsonl')
    nsh=int(sys.argv[1]) if len(sys.argv)>1 else 3
    recs=[]
    for line in open(src):
        if line.strip(): recs.append(json.loads(line))
    # weight by allocation count to balance CNF size
    recs.sort(key=lambda r: (len(r['allocs']), -r['idx'], -r['rho']))
    bins=[[] for _ in range(nsh)]; loads=[0]*nsh
    for r in recs:
        j=min(range(nsh), key=lambda k: loads[k])
        bins[j].append(r); loads[j]+=len(r['allocs'])+1
    for j in range(nsh):
        p=os.path.join(HERE,'..','work',f'shard43_{j}.jsonl')
        with open(p,'w') as f:
            for r in sorted(bins[j], key=lambda x:(x['idx'],x['rho'])):
                f.write(json.dumps(r,separators=(',',':'))+'\n')
        print(j,len(bins[j]),loads[j],p)
if __name__=='__main__': main()
