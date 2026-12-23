import json, sys, os, time, multiprocessing as mp
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,os.path.join(HERE,'..','m7copy','work'))
sys.path.insert(0,os.path.join(REPO,'research/corrected-depth-4/audit_m8_support_farey/scripts'))
OUT=os.path.join(HERE,'screen_cellfree.jsonl')

def child(q,p,H,mod,queue):
    try:
        if mod=='indz':
            import indz_lp as iz
            m=iz.build_indz(p,q,cellfree=True); v,_,_=iz.solve_float(m)
        elif mod=='comb':
            import comb_lp as cl
            m=cl.build_comb(p,q,cellfree=True); v,_,_=cl.solve_float(m)
        elif mod=='aug':
            import auglp as au
            m=au.build_aug(p,q,cellfree=True,moment=True,shadow='coarse'); v,_=au.solve_float(m)
        queue.put(('ok',v,m['N'],len(m['rows'])))
    except Exception as e:
        queue.put(('err',repr(e)))

def main():
    summ=json.load(open(os.path.join(HERE,'verified_m7_summary.json')))
    rem=[r for r in summ['remaining'] if not (r['q']==7 and r['p']==[1,4,0,0,0,0])]
    # also exclude profiles already certed in certs_new
    closed_new=set()
    import glob
    for fp in glob.glob(os.path.join(HERE,'..','certs_new','*.json')):
        d=json.load(open(fp)); closed_new.add((d['q'],d['n'],tuple(d['p'])))
    rem=[r for r in rem if (r['q'],r['n'],tuple(r['p'])) not in closed_new]
    mods=sys.argv[1:] or ['indz','comb']
    done=set()
    if os.path.exists(OUT):
        for l in open(OUT):
            d=json.loads(l); done.add((d['model'],d['q'],d['n'],tuple(d['p'])))
    to=float(os.environ.get('PTO','60')); lim=int(os.environ.get('LIM','999')); cnt=0
    for r in sorted(rem,key=lambda r:(r['q'],r['n'])):
        for mod in mods:
            if cnt>=lim: break
            key=(mod,r['q'],r['n'],tuple(r['p']))
            if key in done: continue
            q,p,H=r['q'],r['p'],r['H']
            t0=time.time(); qout=mp.Queue()
            proc=mp.Process(target=child,args=(q,p,H,mod,qout)); proc.start(); proc.join(to)
            if proc.is_alive():
                proc.terminate(); proc.join(); rec=dict(model=mod,q=q,n=r['n'],p=p,H=H,status='timeout',t=round(time.time()-t0,1))
            else:
                try: tag=qout.get_nowait()
                except Exception: tag=('crash',)
                if tag[0]=='ok':
                    v,N,R=tag[1],tag[2],tag[3]
                    rec=dict(model=mod,q=q,n=r['n'],p=p,H=H,val=v,ok=bool(v is not None and v>H-1),N=N,rows=R,t=round(time.time()-t0,1))
                else: rec=dict(model=mod,q=q,n=r['n'],p=p,H=H,status=str(tag)[:200],t=round(time.time()-t0,1))
            with open(OUT,'a') as f: f.write(json.dumps(rec)+'\n')
            if rec.get('ok'): print('OK',mod,q,r['n'],p[:5],round(rec['val'],2),'H',H,'t',rec['t'],flush=True)
            elif rec.get('status')=='timeout': print('TO',mod,q,r['n'],p[:5],flush=True)
            cnt+=1
        if cnt>=lim: break
if __name__=='__main__': main()
