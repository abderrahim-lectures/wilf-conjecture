#!/usr/bin/env python3
"""Generate an exact mixed aug/indz cellwise certificate for a profile whose
deep_scan jsonl shows every Farey cell closed by aug(moment+coarse shadow) or indz.
Resume-safe: each cell record is appended to a .cells.jsonl checkpoint after
exact verification.  Usage: gen_mixed_cert.py q n '[p...]' H
Writes ../certs_new/cert_q{q}_n{n}_{tag}.json atomically on completion.
Run from a directory containing aug_cellfree_results.json (m7copy/work) for
the dual_recover import path (or ensure module path setup handles it)."""
import json, sys, os, time, hashlib
from fractions import Fraction as F
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,os.path.join(HERE,'..','m7copy','work'))
sys.path.insert(0,os.path.join(REPO,'research/corrected-depth-4/audit_m8_support_farey/scripts'))
import typewindow as tw, exact_certs2 as ec, exact_indz as ei

def main():
    q=int(sys.argv[1]); n=int(sys.argv[2]); p=json.loads(sys.argv[3]); H=int(sys.argv[4])
    tag=f"q{q}_n{n}_"+'_'.join(map(str,p))
    scan=os.path.join(HERE,f'deep_scan_{tag}.jsonl')
    cells=tw.cells(q)
    by={}
    for line in open(scan):
        d=json.loads(line); by[(d['model'],d['lam'],d['mu'],d['open'])]=d
    plan=[]
    for l,m,o in cells:
        ls,ms,osf=str(l),str(m),bool(o)
        chosen=None
        for mod in ('aug','indz'):
            d=by.get((mod,ls,ms,osf))
            if d and d.get('ok'): chosen=mod; break
        if chosen is None: raise RuntimeError(('cell not closed in scan',ls,ms,osf))
        plan.append((chosen,l,m,o))
    outdir=os.path.join(HERE,'..','certs_new'); os.makedirs(outdir,exist_ok=True)
    outp=os.path.join(outdir,f'cert_{tag}.json')
    if os.path.exists(outp): print('exists',outp); return
    ckpt=outp+'.cells.jsonl'
    done={}
    if os.path.exists(ckpt):
        for line in open(ckpt):
            d=json.loads(line)
            done[d['_ci']]=d['rec']
        print(tag,'resume with',len(done),'cells',flush=True)
    r=dict(q=q,n=n,p=p,H=H)
    recs=[None]*len(plan); t0=time.time()
    for ci,(mod,l,m,o) in enumerate(plan):
        if ci in done:
            recs[ci]=done[ci]; continue
        ts=time.time()
        if mod=='aug':
            rec,lb=ec.make_cert(r,cellfree=False,lam=l,mu=m,is_open=o,shadow=True,moment=True)
            rec['model']='aug'; lb2=ec.check_cert(rec)
        else:
            rec,lb=ei.make_cert_indz(r,cellfree=False,lam=l,mu=m,is_open=o)
            lb2=ei.check_cert_indz(rec)
        assert lb==lb2 and lb>H-1, ('exact lb fail',mod,str(l),str(m),o,lb,H)
        recs[ci]=rec
        with open(ckpt,'a') as f: f.write(json.dumps({'_ci':ci,'rec':rec})+'\n')
        print(tag,ci,'/',len(plan),mod,str(l),str(m),o,'lb',round(float(lb),3),'>H-1','t',round(time.time()-ts,1),flush=True)
    lbs=[F(*rec['lb']) for rec in recs]
    worst=min(lbs)
    out=dict(q=q,n=n,p=p,H=H,model='mixed',cells=len(recs),
             worst_lb=[worst.numerator,worst.denominator],certs=recs)
    tmp=outp+'.tmp'; json.dump(out,open(tmp,'w')); os.replace(tmp,outp)
    print('DONE',tag,'cells',len(recs),'worst',worst,'time',round(time.time()-t0,1),
          'sha',hashlib.sha256(open(outp,'rb').read()).hexdigest()[:16],flush=True)
if __name__=='__main__':
    main()
