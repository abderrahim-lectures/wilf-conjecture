import json, sys, time, os, math, multiprocessing as mp
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,os.path.join(HERE,'..','m7copy','work'))
sys.path.insert(0,os.path.join(REPO,'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw
from math import comb

OUT=os.path.join(HERE,'screen_indz_worstcell.jsonl')
def workload(q,n,p,H,lam,mu):
    import indz_lp as iz
    m=iz.build_indz(p,q,lam=lam,mu=mu,cellfree=False)
    v,_,_=iz.solve_float(m)
    return v, m['N'], len(m['rows'])

def child(q,n,p,H,lam,mu,queue):
    try:
        v,N,R=workload(q,n,p,H,lam,mu)
        queue.put(('ok',v,N,R))
    except Exception as e:
        queue.put(('err',repr(e)))

def main():
    summ=json.load(open(os.path.join(HERE,'verified_m7_summary.json')))
    rem=[r for r in summ['remaining'] if not (r['q']==7 and r['p']==[1,4,0,0,0,0])]
    cw={ (x['q'],x['n'],tuple(x['p'])):x for x in json.load(open(os.path.join(REPO,'.ultramath/smxyigmus/m8/work/cellwise_148.json'))) }
    done=set()
    if os.path.exists(OUT):
        for line in open(OUT):
            d=json.loads(line); done.add((d['q'],d['n'],tuple(d['p'])))
    rem=[r for r in rem if (r['q'],r['n'],tuple(r['p'])) not in done]
    # sort by estimated multiset count
    rem.sort(key=lambda r: (comb(r['n']-1+r['q']-1, r['n']-1) if r['n']>1 else 0, r['q']))
    to=float(os.environ.get('PTO','90'))
    lim=int(os.environ.get('LIM','999'))
    cnt=0
    for r in rem:
        if cnt>=lim: break
        q,n,p,H=r['q'],r['n'],r['p'],r['H']
        bc=cw[(q,n,tuple(p))]['bestcell']
        lam=F(bc[0]); mu=F(bc[1])
        t0=time.time()
        queue=mp.Queue()
        proc=mp.Process(target=child,args=(q,n,p,H,lam,mu,queue))
        proc.start(); proc.join(to)
        if proc.is_alive():
            proc.terminate(); proc.join()
            res=dict(q=q,n=n,p=p,H=H,bestcell=bc,status='timeout',t=round(time.time()-t0,1))
        else:
            try:
                tag=queue.get_nowait()
            except Exception:
                tag=('crash',)
            if tag[0]=='ok':
                v,N,R=tag[1],tag[2],tag[3]
                res=dict(q=q,n=n,p=p,H=H,bestcell=bc,val=v,N=N,rows=R,
                         ok=(v is not None and v>H-1),t=round(time.time()-t0,1))
            else:
                res=dict(q=q,n=n,p=p,H=H,bestcell=bc,status=tag,t=round(time.time()-t0,1))
        with open(OUT,'a') as f: f.write(json.dumps(res)+'\n')
        print(res.get('q'),res.get('n'),res.get('p')[:5],res.get('status','val'),
              None if 'val' not in res else round(res['val'],3),
              'OK' if res.get('ok') else '', 't',res['t'],flush=True)
        cnt+=1
if __name__=='__main__':
    main()
