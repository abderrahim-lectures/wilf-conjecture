#!/usr/bin/env python3
"""Resume-safe float-oracle scan of one remaining profile over all Farey cells.
Stage 1: aug moment+coarse shadow for every cell.
Stage 2: indz (then optionally comb) on cells where stage 1 <= H-1+1e-5.
Results saved to deep_scan_<tag>.jsonl (one line per cell/model).
"""
import json, sys, os, time, multiprocessing as mp
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,os.path.join(HERE,'..','m7copy','work'))
sys.path.insert(0,os.path.join(REPO,'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw

def work(model,q,p,H,lam,mu,opf):
    if model=='aug':
        import auglp as au
        m=au.build_aug(p,q,lam=lam,mu=mu,is_open=opf,cellfree=False,moment=True,shadow='coarse')
        v,_=au.solve_float(m); N=m['N']; R=len(m['rows'])
    elif model=='indz':
        import indz_lp as iz
        m=iz.build_indz(p,q,lam=lam,mu=mu,cellfree=False)
        v,_,_=iz.solve_float(m); N=m['N']; R=len(m['rows'])
    elif model=='comb':
        import comb_lp as cl
        m=cl.build_comb(p,q,lam=lam,mu=mu,cellfree=False)
        v,_,_=cl.solve_float(m); N=m['N']; R=len(m['rows'])
    else: raise ValueError(model)
    return v,N,R

def child(model,q,p,H,lam,mu,opf,qout):
    try:
        v,N,R=work(model,q,p,H,lam,mu,opf)
        qout.put(('ok',v,N,R))
    except Exception as e:
        qout.put(('err',repr(e)))

def run_one(model,q,p,H,lam,mu,opf,to):
    qout=mp.Queue()
    proc=mp.Process(target=child,args=(model,q,p,H,lam,mu,opf,qout))
    t0=time.time(); proc.start(); proc.join(to)
    if proc.is_alive():
        proc.terminate(); proc.join()
        return dict(status='timeout',t=round(time.time()-t0,2))
    try:
        tag=qout.get_nowait()
    except Exception:
        return dict(status='crash',t=round(time.time()-t0,2))
    if tag[0]=='ok':
        v,N,R=tag[1],tag[2],tag[3]
        return dict(val=v,ok=bool(v is not None and v>H-1),N=N,rows=R,t=round(time.time()-t0,2))
    return dict(status=tag,t=round(time.time()-t0,2))

def main():
    q=int(sys.argv[1]); n=int(sys.argv[2]); p=json.loads(sys.argv[3]); H=int(sys.argv[4])
    stage=sys.argv[5] if len(sys.argv)>5 else 'all'
    outp=os.path.join(HERE,f'deep_scan_q{q}_n{n}_'+'_'.join(map(str,p))+'.jsonl')
    done={}
    if os.path.exists(outp):
        for line in open(outp):
            d=json.loads(line); done[(d['model'],d['lam'],d['mu'],d['open'])]=d
    def save(rec):
        with open(outp,'a') as f: f.write(json.dumps(rec)+'\n')
        done[(rec['model'],rec['lam'],rec['mu'],rec['open'])]=rec
    cells=[(str(l),str(m),bool(o),l,m,o) for l,m,o in tw.cells(q)]
    if stage in ('all','aug'):
        to_aug=float(os.environ.get('TO_AUG','120'))
        for ls,ms,osf,l,m,o in cells:
            key=('aug',ls,ms,osf)
            if key in done: continue
            r=run_one('aug',q,p,H,l,m,o,to_aug)
            rec=dict(model='aug',q=q,n=n,p=p,H=H,lam=ls,mu=ms,open=osf,**r)
            save(rec)
            print('aug',ls,ms,osf,rec.get('status','val'),None if 'val' not in rec else round(rec['val'],2),
                  'OK' if rec.get('ok') else '','t',rec['t'],flush=True)
    if stage in ('all','indz','comb'):
        # map done
        fails_aug=[]
        for ls,ms,osf,l,m,o in cells:
            d=done.get(('aug',ls,ms,osf))
            if d is None:
                fails_aug.append((ls,ms,osf,l,m,o))
            elif not d.get('ok',False):
                fails_aug.append((ls,ms,osf,l,m,o))
        print('cells needing stronger:',len(fails_aug),flush=True)
        models=['indz'] if stage in ('all','indz') else ['comb']
        if stage=='all' and os.environ.get('TRY_COMB','1')=='1':
            models.append('comb')
        for mod in models:
            to=float(os.environ.get('TO_'+mod.upper(),'120'))
            for ls,ms,osf,l,m,o in fails_aug:
                key=(mod,ls,ms,osf)
                if key in done: continue
                # if indz already ok, skip comb
                if mod=='comb' and done.get(('indz',ls,ms,osf),{}).get('ok'):
                    continue
                r=run_one(mod,q,p,H,l,m,o,to)
                rec=dict(model=mod,q=q,n=n,p=p,H=H,lam=ls,mu=ms,open=osf,**r)
                save(rec)
                print(mod,ls,ms,osf,rec.get('status','val'),None if 'val' not in rec else round(rec['val'],2),
                      'OK' if rec.get('ok') else '','t',rec['t'],flush=True)
    # summary
    fails=[]
    for ls,ms,osf,l,m,o in cells:
        d=done.get(('aug',ls,ms,osf))
        if d and d.get('ok'): continue
        di=done.get(('indz',ls,ms,osf)); dc=done.get(('comb',ls,ms,osf))
        if (di and di.get('ok')) or (dc and dc.get('ok')): continue
        fails.append((ls,ms,osf, None if not d else d.get('val'), None if not di else di.get('val'), None if not dc else dc.get('val'),
                      None if not d else d.get('status'), None if not di else di.get('status'), None if not dc else dc.get('status')))
    print('SUMMARY q,n,p,H',q,n,p,H,'cells',len(cells),'unclosed cells',len(fails))
    for f in fails: print('  FAILCELL',f)

if __name__=='__main__':
    main()
