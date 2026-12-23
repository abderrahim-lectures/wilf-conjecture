#!/usr/bin/env python3
import sys, os, json, itertools, time
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
import primcap_lib as pc, primcap_split_lib as ps, refl_lib as rl
# load tsv
rows=[]
for line in open('work/sample500.tsv'):
    if line.startswith('#') or not line.strip(): continue
    parts=list(map(int,line.split()))
    idx,rho,m=parts[0],parts[1],parts[2]
    n={u:parts[2+u] for u in range(1,10)}
    aq,rem=parts[12],parts[13]
    rows.append((idx,rho,m,n,aq,rem))
# cpp results
cpp={}
for line in open('work/sample500_kill.jsonl'):
    r=json.loads(line); cpp[(r['idx'],r['rho'])]='kill_'+r['status']
for line in open('work/sample500_surv.jsonl'):
    r=json.loads(line); cpp[(r['idx'],r['rho'])]='surv'
t0=time.time(); mism=0; kills=0; surv=0
for idx,rho,m,n,aq,rem in rows:
    gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho)
    n9=n[9]
    st='kill_P'
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if ps.primcap_split_ok_for_h(n,hd,m,rho,gc,gcs,aq,rem):
            st='kill_PR'
            if rl.reflection_ok_counts(n,hd,m,rho):
                st='surv'; break
    cc=cpp[(idx,rho)]
    if st!=cc:
        mism+=1; print('MISMATCH',idx,rho,m,'py',st,'cpp',cc); 
        if mism>5: break
    if st=='surv': surv+=1
    else: kills+=1
print('checked',len(rows),'kills',kills,'surv',surv,'mismatch',mism,'time',round(time.time()-t0,2))
