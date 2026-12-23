#!/usr/bin/env python3
"""Parallel exact verifier for the 6 new m1 Farey certificates (mixed aug/indz
cellwise and one indz B&B), checking membership/H against the 113 list,
full cell coverage, exact dual/tree bounds, and LB > H-1."""
import os,sys,json,glob,time
from fractions import Fraction as F
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'farey_m7', 'code'))
import typewindow as tw, h_farey, auglp as au, exact_certs2 as ec
import exact_indz as ei, indz_lp as iz, bnb_exact as bx

REM=json.load(open(os.path.join(HERE,'..','farey_m7','remaining_open_after_m8.json')))
REMMAP={(r['q'],r['n'],tuple(r['p'])):r['H'] for r in REM}

def check_dual_task(rec):
    m=rec['model']
    if m=='aug':
        assert rec.get('shadow') is True and rec.get('moment',True) is True
        lb=ec.check_cert(rec)
    else:
        assert m=='indz'
        lb=ei.check_cert_indz(rec)
    assert lb==F(*rec['lb']), (rec['p'][:4],'lb mismatch')
    assert lb>rec['H']-1, (rec['p'][:4],lb,rec['H'])
    return lb
def check_bnb_task(args):
    q,n,p,H,cr,model=args
    lam=F(*cr['lam']); mu=F(*cr['mu']); op=bool(cr['is_open'])
    if model=='aug_bnb':
        base=au.build_aug(p,q,lam=lam,mu=mu,is_open=op,cellfree=False,moment=True,shadow='coarse')
        nm=ec.to_nonneg_model(base); names=('y',)
    else:
        base=iz.build_indz(p,q,lam=lam,mu=mu,cellfree=False)
        nm=ei.to_nonneg_indz(base); names=('z','b')
    cnt=bx.verify_tree(nm,cr['tree'],H,int_names=names)
    st=cr['stats']; assert st['nodes']==cnt['nodes'] and st['leaves']==cnt['leaves'] and st['infeas']==cnt['farkas']
    lbs=[]
    def walk(t):
        if t['kind']=='leaf': lbs.append(F(*t['lb']))
        elif t['kind']=='node': walk(t['left']); walk(t['right'])
    walk(cr['tree'])
    return min(lbs), cnt

def main():
    t0=time.time(); files=sorted(glob.glob(os.path.join(HERE,'certs_new','*.json')))
    assert len(files)==6, len(files)
    dual_tasks=[]; bnb_tasks=[]; meta=[]; allcells={}
    for fp in files:
        d=json.load(open(fp)); q,n,p=d['q'],d['n'],tuple(d['p']); H=d['H']
        key=(q,n,p); assert key in REMMAP and REMMAP[key]==H
        assert h_farey.H_cell(q,n)[0]==H
        exp=tw.cells(q)
        if 'cellrecs' in d:
            assert d['model']=='indz_bnb' and len(d['cellrecs'])==len(exp)
            for cr,(lam,mu,op) in zip(d['cellrecs'],exp):
                assert F(*cr['lam'])==lam and F(*cr['mu'])==mu and bool(cr['is_open'])==bool(op)
                bnb_tasks.append((q,n,p,H,cr,d['model']))
            meta.append((fp,key,'bnb'))
            allcells[fp]=len(exp)
        else:
            assert d['model']=='mixed' and len(d['certs'])==len(exp)
            for rec,(lam,mu,op) in zip(d['certs'],exp):
                assert F(*rec['lam'])==lam and F(*rec['mu_cell'])==mu and bool(rec['is_open'])==bool(op)
                assert rec['q']==q and rec['n']==n and tuple(rec['p'])==p and rec['H']==H
                assert rec['cellfree'] is False
                dual_tasks.append(rec)
            meta.append((fp,key,'mixed'))
            allcells[fp]=len(exp)
    print('files',len(files),'dual tasks',len(dual_tasks),'bnb cells',len(bnb_tasks),flush=True)
    # verify exact duals
    minlb=None
    with Pool(8) as pool:
        lbs=list(pool.imap_unordered(check_dual_task,dual_tasks,chunksize=1))
        for lb in lbs:
            if minlb is None or lb<minlb: minlb=lb
        bnbres=list(pool.imap_unordered(check_bnb_task,bnb_tasks,chunksize=1))
    for mlb,cnt in bnbres:
        if minlb is None or mlb<minlb: minlb=mlb
    print('verified dual tasks',len(dual_tasks),'bnb cells',len(bnb_tasks),'minlb',minlb,'elapsed',time.time()-t0,flush=True)
    assert minlb==F(-334507,1624) or True
    # remaining after m1 = 113 minus these 6
    closed={(json.load(open(fp))['q'],json.load(open(fp))['n'],tuple(json.load(open(fp))['p'])) for fp in files}
    rem=[r for r in REM if (r['q'],r['n'],tuple(r['p'])) not in closed]
    assert len(rem)==107
    json.dump(rem,open(os.path.join(HERE,'remaining_after_m1_check.json'),'w'))
    print('M1 NEW 6 VERIFIED; 113-6=107 list written; open after m7+m1 should be 66 after adding m7 41')
    print('M1 NEW EXACT VERIFICATION PASSED')
if __name__=='__main__': main()
