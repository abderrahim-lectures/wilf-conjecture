#!/usr/bin/env python3
"""Exhaustive small Kunz boxes: enumerate ALL full divset models of all e=4 semigroups
and check every full model's RIT margin."""
import json, time
from lib import enumerate_kunz, invariants_from_kunz
from full_models import models_summary

BOXES=[(5,3),(6,3),(7,3),(8,4),(9,3),(10,3)]
def run():
    rows=[]; totalS=0; totalM=0; bad=0; global_min=10**9
    for m,q in BOXES:
        t0=time.time(); nS=0; nM=0; minm=10**9; maxmodels=0; worst=None; badex=[]
        for k in enumerate_kunz(m,q):
            inv=invariants_from_kunz(k,m)
            if inv['e']!=4 or inv['d']==0: continue
            nS+=1
            P=[inv['w'][i] for i in range(1,m) if i not in inv['dec']]
            gens=[m]+P
            fd,res=models_summary(gens,limit=1000)
            assert len(res)<1000
            nM+=len(res); maxmodels=max(maxmodels,len(res))
            for marg,vm,V,L,X in res:
                if marg<minm: minm=marg; worst=(gens,marg,vm,V,L)
                if marg<0: badex.append((gens,marg,vm,V,L)); bad+=1
        rows.append(dict(m=m,q=q,e4_semigroups=nS,full_models=nM,max_models_per_semigroup=maxmodels,
                         min_full_model_margin=minm,worst=worst))
        totalS+=nS; totalM+=nM; global_min=min(global_min,minm)
        print(f'box m={m} q={q}: e4S={nS} fullmodels={nM} maxper={maxmodels} minmargin={minm} bad={len(badex)} time={time.time()-t0:.1f}')
    assert bad==0
    with open('full_model_scan.json','w') as f:
        json.dump(dict(boxes=rows,total_e4_semigroups=totalS,total_full_models=totalM,
                       global_min_full_model_margin=global_min,bad=bad),f,indent=1)
    print('FULL MODEL SCAN PASSED: total e4 S',totalS,'full models',totalM,'min margin',global_min)
if __name__=='__main__': run()
