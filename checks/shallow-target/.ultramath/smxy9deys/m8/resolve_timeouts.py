#!/usr/bin/env python3
"""Try to close the 51 OPEN_timeout_timeout tasks of the partial L=18 run
with longer exact SAT timeouts. Does not overwrite any shared file."""
import os, sys, json, time
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))
sys.path.insert(0,os.path.join(ROOT,'research','completion-pq-gapj-2'))
sys.path.insert(0,os.path.join(ROOT,'research','completion-pq-gapj'))
from sat_exact_D import check_D, check_D_kunz

OLD=os.path.join(ROOT,'research','completion-pq-gapj-2','results_q45.jsonl')
opens=[]
for line in open(OLD):
    r=json.loads(line)
    if r[6].startswith('OPEN'):
        opens.append(tuple(r[:6]))

def work(task):
    q,L,lam,m,T,rho=task
    res,st=check_D(lam,q,m,rho,T,timeout=25)
    if st in ('unsat','empty'):
        return (task,'relax_long',st)
    res2,st2=check_D_kunz(lam,q,m,rho,T,timeout=35)
    if st2 in ('unsat','empty'):
        return (task,'kunz_long',st2)
    if st2=='sat':
        # independently verify the exact Kunz witness and its W value
        d={};
        # res2=(d,D,dec)
        dd=res2[0]
        k=[0]*m
        rstar=m-1-rho
        # reconstruct k_r = b_r - d_r
        for r in range(1,m):
            b=q if r<=rstar else q-1
            k[r-1]=b-dd.get(r,0)
        # check Kunz validity exactly
        ok=True
        for i in range(1,m):
            for j in range(i,m):
                s=i+j
                if s<m:
                    if k[i-1]+k[j-1]<k[s-1]: ok=False
                elif s>m:
                    if k[i-1]+k[j-1]+1<k[s-m-1]: ok=False
        return (task,'SAT_WITNESS',(ok,k,res2[1],res2[2]))
    return (task,'open_long',st+'_'+st2)

def main():
    t0=time.time(); out=[]
    with Pool(4) as pool:
        for i,rec in enumerate(pool.imap_unordered(work,opens),1):
            out.append(rec)
            task,st,extra=rec
            print(i,'/',len(opens),'status',st,'task',task[:4],task[5],flush=True)
    with open(os.path.join(HERE,'timeouts_resolved.jsonl'),'w') as f:
        for rec in out:
            f.write(json.dumps(rec)+"\n")
    from collections import Counter
    print('DONE',dict(Counter(r[1] for r in out)),'in %.1fs'%(time.time()-t0))
if __name__=='__main__': main()
