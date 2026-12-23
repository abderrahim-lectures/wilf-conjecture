#!/usr/bin/env python3
import os,sys,json,glob
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
def clean(p):
    data=open(p,'rb').read(); good=[]
    for ln in data.split(b'\n'):
        if not ln.strip(): continue
        try: json.loads(ln); good.append(ln)
        except Exception: pass
    out=b''.join(x+b'\n' for x in good)
    if out!=data: open(p,'wb').write(out)
for delta,nsh in [(43,14),(44,30)]:
    done=set()
    for f in glob.glob(os.path.join(BASE,'certs_correct',f'cert{delta}_c*.jsonl')):
        clean(f)
        for line in open(f):
            if line.strip():
                r=json.loads(line); done.add((int(r['idx']),int(r['rho'])))
    calls=[]
    for f in sorted(glob.glob(os.path.join(BASE,'work',f'corr{delta}_*.jsonl'))):
        for line in open(f):
            if line.strip(): calls.append(json.loads(line))
    # dedupe by key
    byk={}
    for r in calls:
        k=(int(r['idx']),int(r['rho']))
        if k not in byk: byk[k]=r
    rem=[r for k,r in byk.items() if k not in done]
    rem.sort(key=lambda r:(len(r['allocs']),-int(r['idx']),-int(r['rho'])))
    bins=[[] for _ in range(nsh)]; loads=[0]*nsh
    for r in rem:
        j=min(range(nsh),key=lambda x:(loads[x],x))
        bins[j].append(r); loads[j]+=len(r['allocs'])+1
    for j in range(nsh):
        p=os.path.join(BASE,'work',f'corr2{delta}_{j}.jsonl')
        with open(p,'w') as f:
            for r in sorted(bins[j],key=lambda x:(int(x['idx']),int(x['rho']))):
                f.write(json.dumps(r,separators=(',',':'))+'\n')
    print(f'delta={delta} calls={len(byk)} done_corrected={len(done)} rem={len(rem)} shards={nsh} loads={min(loads)}..{max(loads)}')
