#!/usr/bin/env python3
"""In-process resume-safe float-oracle deep scan of one profile over all Farey cells.
Stage aug: auglp moment+coarse shadow; stage stronger: indz, then comb.
Saves deep_scan_q...jsonl. No timeouts; run under shell timeout with resume.
"""
import json, sys, os, time
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,os.path.join(HERE,'..','m7copy','work'))
sys.path.insert(0,os.path.join(REPO,'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw
import auglp as au, indz_lp as iz, comb_lp as cl

def main():
    q=int(sys.argv[1]); n=int(sys.argv[2]); p=json.loads(sys.argv[3]); H=int(sys.argv[4])
    stages=sys.argv[5] if len(sys.argv)>5 else 'aug,indz,comb'
    outp=os.path.join(HERE,f'deep_scan_q{q}_n{n}_'+'_'.join(map(str,p))+'.jsonl')
    done={}
    if os.path.exists(outp):
        for line in open(outp):
            d=json.loads(line); done[(d['model'],d['lam'],d['mu'],d['open'])]=d
    def save(rec):
        with open(outp,'a') as f: f.write(json.dumps(rec)+'\n')
        done[(rec['model'],rec['lam'],rec['mu'],rec['open'])]=rec
    cells=[(str(l),str(m),bool(o),l,m,o) for l,m,o in tw.cells(q)]
    # figure which cells need which model
    for mod in stages.split(','):
        need=[]
        for ls,ms,osf,l,m,o in cells:
            if (mod,ls,ms,osf) in done: continue
            if mod!='aug':
                # only needed if no earlier model in this run passed on this cell
                passed=False
                for prev in stages.split(','):
                    if prev==mod: break
                    d=done.get((prev,ls,ms,osf))
                    if d and d.get('ok'): passed=True; break
                if passed: continue
            need.append((ls,ms,osf,l,m,o))
        if not need: continue
        print(f'[{mod}] {len(need)} cells to evaluate',flush=True)
        for ls,ms,osf,l,m,o in need:
            t0=time.time()
            try:
                if mod=='aug':
                    mm=au.build_aug(p,q,lam=l,mu=m,is_open=o,cellfree=False,moment=True,shadow='coarse')
                    v,_=au.solve_float(mm)
                elif mod=='indz':
                    mm=iz.build_indz(p,q,lam=l,mu=m,cellfree=False)
                    v,_,_=iz.solve_float(mm)
                elif mod=='comb':
                    mm=cl.build_comb(p,q,lam=l,mu=m,cellfree=False)
                    v,_,_=cl.solve_float(mm)
                else: raise ValueError(mod)
                rec=dict(model=mod,q=q,n=n,p=p,H=H,lam=ls,mu=ms,open=osf,val=v,
                         ok=bool(v is not None and v>H-1),N=mm['N'],rows=len(mm['rows']),
                         t=round(time.time()-t0,2))
            except Exception as e:
                rec=dict(model=mod,q=q,n=n,p=p,H=H,lam=ls,mu=ms,open=osf,status='err:'+repr(e)[:200],t=round(time.time()-t0,2))
            save(rec)
            print(mod,ls,ms,osf,rec.get('status','val'),None if 'val' not in rec else round(rec['val'],3),
                  'OK' if rec.get('ok') else '','t',rec['t'],flush=True)
    # summary
    fails=[]
    for ls,ms,osf,l,m,o in cells:
        ok=False; vals=[]
        for mod in stages.split(','):
            d=done.get((mod,ls,ms,osf))
            if d and d.get('ok'): ok=True
            vals.append((mod, None if d is None else (round(d['val'],2) if 'val' in d else d.get('status'))))
        if not ok: fails.append((ls,ms,osf,vals))
    print(f'SUMMARY q={q} n={n} p={p} H={H} cells={len(cells)} unclosed_cells={len(fails)}')
    for f in fails: print('  FAILCELL',f)
if __name__=='__main__':
    main()
