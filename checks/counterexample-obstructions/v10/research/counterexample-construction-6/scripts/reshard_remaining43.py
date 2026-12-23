#!/usr/bin/env python3
import os,glob,json,sys
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
done=set()
for p in glob.glob(os.path.join(BASE,'work','cert43_s*.jsonl')):
    for line in open(p):
        if line.strip():
            r=json.loads(line); done.add((r['idx'],r['rho']))
recs=[]
for p in sorted(glob.glob(os.path.join(BASE,'work','shard43_*.jsonl'))):
    for line in open(p):
        if line.strip():
            r=json.loads(line)
            if (r['idx'],r['rho']) not in done: recs.append(r)
nsh=int(sys.argv[1]) if len(sys.argv)>1 else 8
recs.sort(key=lambda r:(len(r['allocs']),-r['idx'],-r['rho']))
bins=[[] for _ in range(nsh)]; loads=[0]*nsh
for r in recs:
    j=min(range(nsh),key=lambda k:loads[k]); bins[j].append(r); loads[j]+=len(r['allocs'])+1
for j in range(nsh):
    p=os.path.join(BASE,'work',f'rem43_{j}.jsonl')
    with open(p,'w') as f:
        for r in sorted(bins[j],key=lambda x:(x['idx'],x['rho'])): f.write(json.dumps(r,separators=(',',':'))+'\n')
    print(j,len(bins[j]),loads[j],p)
print('done_already',len(done),'remaining',len(recs))
