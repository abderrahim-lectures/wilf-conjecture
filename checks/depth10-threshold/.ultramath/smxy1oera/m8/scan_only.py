#!/usr/bin/env python3
"""Scan target next layers and save residual pairs (exact integers)."""
import json, sys, time
import lib as LB

layers = [(10,45),(11,48),(12,52),(13,53),(14,56),(15,59),(16,62),(17,65),(18,68)]
out = sys.argv[1] if len(sys.argv)>1 else 'next_residuals.jsonl'
summ = []
with open(out,'w') as fh:
    for q,L in layers:
        t0=time.time(); Delta=L-q; C=L-2*q
        n_parts=0; crude=[]
        for lam in LB.partitions_iter(Delta,q-1):
            n_parts+=1
            h,Ppos,Pany=LB.partition_stats(lam,q)
            ms=LB.negative_m_interval(Ppos,Pany,h,q,L)
            if not ms: continue
            for m in ms:
                B3=min(Pany,Ppos+m-1-h)
                assert m*Delta < B3*L
                crude.append((lam,m,h,Ppos,Pany,B3))
        bmatch=0; struct=0; residual=[]
        for lam,m,h,Ppos,Pany,B3 in crude:
            T=(m*Delta)//L+1
            Bm,cp,ct,cv=LB.bmatch_with_cover(lam,q,m)
            assert Bm<=B3 and cv==Bm
            if Bm<T:
                ok,msg=LB.check_vertex_cover(lam,q,m,cp,ct,cv,T); assert ok,msg
                bmatch+=1; continue
            rs=LB.structural_kill(lam,q,m,Delta,L,T)
            if rs: struct+=1; continue
            residual.append({'q':q,'L':L,'C':C,'Delta':Delta,'lam':list(lam),'m':m,'T':T,'h':h,'Ppos':Ppos,'Pany':Pany,'Bmatch':Bm})
        for r in residual: fh.write(json.dumps(r)+'\n')
        s={'q':q,'L':L,'C':C,'Delta':Delta,'partitions':n_parts,'crude_negative_pairs':len(crude),'bmatch_kills':bmatch,'structural_kills':struct,'residual_pairs':len(residual),'rho_tasks':sum(m-1 for r in residual for m in [r['m']]),'secs':round(time.time()-t0,2)}
        summ.append(s); print('SUMMARY',json.dumps(s),flush=True)
json.dump({'layers':summ},open('next_scan_summary.json','w'),indent=1)
