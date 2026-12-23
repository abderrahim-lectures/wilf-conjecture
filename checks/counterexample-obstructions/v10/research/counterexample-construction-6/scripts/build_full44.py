#!/usr/bin/env python3
"""Merge Delta=44 statuses into canonical certificate (if sweep completes)."""
import os,sys,json,glob,time
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
ROOT=os.path.dirname(os.path.dirname(BASE))
sys.path.insert(0,os.path.join(BASE,'lib'))
import scan_pq1_hits as sph
def load_sweep():
    res={}
    for p in sorted(glob.glob(os.path.join(BASE,'work','cert44_s*.jsonl'))):
        for line in open(p):
            if line.strip():
                r=json.loads(line); res[(r['idx'],r['rho'])]=r
    return res
def main():
    t0=time.time()
    cnt,hits=sph.partition_hits(9,44); assert cnt==15761 and len(hits)==33947
    pres={}
    for line in open(os.path.join(BASE,'delta44','presat.jsonl')):
        if line.strip():
            r=json.loads(line); pres[r['idx']]=r
    assert len(pres)==len(hits)
    kill={}
    for line in open(os.path.join(BASE,'delta44','arith_kill_delta44.jsonl')):
        if line.strip():
            r=json.loads(line); kill[(r['idx'],r['rho'])]=r['status']
    surv=set()
    for line in open(os.path.join(BASE,'delta44','arith_surv_delta44.jsonl')):
        if line.strip():
            r=json.loads(line); surv.add((r['idx'],r['rho']))
    assert len(kill)==149503 and len(surv)==74027 and set(kill).isdisjoint(surv)
    sweep=load_sweep(); print('sweep loaded',len(sweep),flush=True)
    outpath=os.path.join(BASE,'certs','full_delta44.jsonl'); os.makedirs(os.path.dirname(outpath),exist_ok=True)
    tot=Counter(); nrec=0; missing=[]
    with open(outpath,'w') as fout:
        for idx,h in enumerate(hits):
            pr=pres[idx]; lo,hi=h['rho']; sts=[]; by=Counter(); miss=[]
            for j,rho in enumerate(range(lo,hi+1)):
                base=pr['status'][j]
                if base in 'BKA': ch=base
                else:
                    key=(idx,rho)
                    if key in kill:
                        ch='C' if kill[key]=='P' else 'R'
                    else:
                        sr=sweep.get(key)
                        if sr is None: ch='?'; miss.append(rho)
                        else: ch=sr['status']
                sts.append(ch); by[ch]+=1
            if miss: missing.append((idx,miss))
            rec=dict(Delta=44,idx=idx,lam={str(k):v for k,v in sorted(h['lam'].items())},
                     m=h['m'],n=h['n'],alpha_q=h['alpha_q'],rho_lo=lo,rho_hi=hi,
                     bound=pr['bound'],calls=hi-lo+1,status=''.join(sts),
                     by_status=dict(sorted(by.items())),sat=by.get('S',0),witnesses=[],
                     source='m2_delta44_presat+m1_filter+certs/shards44_exact_sweep')
            fout.write(json.dumps(rec,sort_keys=True)+'\n'); tot.update(by); nrec+=1
    print('records',nrec,'totals',dict(sorted(tot.items())),'missing',len(missing),'elapsed',round(time.time()-t0,1))
    json.dump(dict(Delta=44,partitions=15761,hits=33947,calls=901722,
                   B=tot.get('B',0),K=tot.get('K',0),A=tot.get('A',0),
                   C=tot.get('C',0),R=tot.get('R',0),U=tot.get('U',0),
                   E=tot.get('E',0),S=tot.get('S',0),missing=len(missing),
                   survivors=74027,kill_capacity=148792,kill_reflection=711),
              open(os.path.join(BASE,'certs','delta44_summary.json'),'w'),indent=1,sort_keys=True)
if __name__=='__main__': main()
