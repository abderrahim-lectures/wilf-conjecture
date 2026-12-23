#!/usr/bin/env python3
"""Merge exact Delta=43 statuses into canonical 26,460-hit certificate.
Priority: B < K < A < C (capacity, m1 P) < R (reflection, m1 PR) < U/E/S."""
import os,sys,json,pickle,glob,time
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
ROOT=os.path.dirname(os.path.dirname(BASE))
sys.path.insert(0,os.path.join(BASE,'lib'))
import scan_pq1_hits as sph, pairbound as pb, kdc

def load_sweep(paths):
    res={}
    for p in paths:
        if not os.path.exists(p): continue
        for line in open(p):
            if line.strip():
                r=json.loads(line); res[(r['idx'],r['rho'])]=r
    return res

def main():
    t0=time.time(); cnt,hits=sph.partition_hits(9,43)
    assert cnt==14008 and len(hits)==26460
    cache={}
    for line in open(os.path.join(ROOT,'.ultramath','smxym6ggh','m2','bounds_cache_delta43.jsonl')):
        if line.strip():
            r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
    alive=set(pickle.load(open(os.path.join(ROOT,'.ultramath','smxym6ggh','m2','work','delta43_afterAK.pkl'),'rb')))
    m1=os.path.join(ROOT,'.ultramath','smxz9scs6','m1','certs')
    kill={}
    for line in open(os.path.join(m1,'arith_kill_delta43.jsonl')):
        if line.strip():
            r=json.loads(line); kill[(r['idx'],r['rho'])]=r['status']
    surv_keys=set()
    for line in open(os.path.join(m1,'arith_surv_delta43.jsonl')):
        if line.strip():
            r=json.loads(line); surv_keys.add((r['idx'],r['rho']))
    assert len(alive)==152280 and len(kill)+len(surv_keys)==len(alive)
    assert set(kill).isdisjoint(surv_keys) and set(kill)|surv_keys==alive
    sweep=load_sweep(sorted(glob.glob(os.path.join(BASE,'work','cert43_s*.jsonl'))))
    print('sweep records loaded',len(sweep),flush=True)
    outpath=os.path.join(BASE,'certs','full_delta43.jsonl'); os.makedirs(os.path.dirname(outpath),exist_ok=True)
    tot=Counter(); nrec=0; sat_total=0; missing=[]
    with open(outpath,'w') as fout:
        for idx,h in enumerate(hits):
            m=h['m']; aq=h['alpha_q']; lo,hi=h['rho']
            n=pb.level_counts(h['lam'],aq); nvec=tuple(n[u] for u in range(1,10))
            b=cache[(nvec,m)]; S=kdc.level_sizes_from_lam(h['lam'],9)
            sts=[]; witnesses=[]; by=Counter(); miss=[]
            for rho in range(lo,hi+1):
                if b[rho] < aq: ch='B'
                elif kdc.kdc_kill(S,9,m,rho): ch='K'
                elif (idx,rho) not in alive: ch='A'
                elif (idx,rho) in kill:
                    kv=kill[(idx,rho)]; ch='C' if kv=='P' else 'R'
                else:
                    sr=sweep.get((idx,rho))
                    if sr is None: ch='?'; miss.append(rho)
                    else:
                        ch=sr['status']
                        if ch=='S': sat_total+=1; witnesses.append(sr)
                sts.append(ch); by[ch]+=1
            if miss: missing.append((idx,miss))
            rec=dict(Delta=43,idx=idx,lam={str(k):v for k,v in sorted(h['lam'].items())},
                     m=m,n=h['n'],alpha_q=aq,rho_lo=lo,rho_hi=hi,bound=b,
                     calls=hi-lo+1,status=''.join(sts),by_status=dict(sorted(by.items())),
                     sat=by.get('S',0),witnesses=witnesses,
                     source='m1_arith_filter+certs/shards43_exact_sweep')
            fout.write(json.dumps(rec,sort_keys=True)+'\n'); tot.update(by); nrec+=1
    print('records',nrec,'totals',dict(sorted(tot.items())),'missing',len(missing),'sat',sat_total,'elapsed',round(time.time()-t0,1))
    summ=dict(Delta=43,partitions=14008,hits=26460,calls=625495,
              B=tot.get('B',0),K=tot.get('K',0),A=tot.get('A',0),
              C=tot.get('C',0),R=tot.get('R',0),U=tot.get('U',0),
              E=tot.get('E',0),S=tot.get('S',0),missing=len(missing),
              sweep_records=len(sweep),survivors=len(surv_keys),kill_capacity=104927,
              kill_reflection=455,filters='m1 primcap_split+reflection; B/K/A as m2',
              sweep_engine='engine_fast(build_base_fast)+shared unary gates+reflection clauses; glucose42',
              status_priority='B<K<A<C<R<U/E/S')
    json.dump(summ,open(os.path.join(BASE,'certs','delta43_summary.json'),'w'),indent=1,sort_keys=True)
    print('wrote certs/delta43_summary.json')

if __name__=='__main__': main()
