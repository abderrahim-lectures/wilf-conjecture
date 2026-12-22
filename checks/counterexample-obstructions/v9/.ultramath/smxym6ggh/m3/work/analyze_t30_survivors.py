import sys, os
sys.dont_write_bytecode = True
sys.path.insert(0,'../../../.ultramath/smxym6ggh/m8')
from verify_t28_t29 import (parse_sq, pair_counts_full, bad_m_exact, b_match, parity_kill)
fn='logs/sq_t30.out'
summ,surv=parse_sq(fn)
print('survivors',len(surv))
from collections import Counter
counts=Counter(); satjobs=[]
for r in surv:
    q,t,A,mu,h=r['q'],30,r['A'],r['mu'],r['h']
    lam=[q-a for a in A]+list(mu)
    h2,pa2,pp2,pm2,zp2=pair_counts_full(lam,q)
    assert (h2,pa2,pp2,pm2,zp2)==(h,r['pa'],r['pp'],r['pm'],r['zp'])
    bm=bad_m_exact(q,t,h,pa2,pp2,pm2,zp2)
    Delta=2*q+t
    if r['kind']=='K5_SURV':
        assert bm==[21],(r,bm)
        counts['K5 killed 5-subset']+=1
        continue
    if r['kind']=='K3_SURV':
        As=sorted(A); A1,A2=As[0],As[1]
        Mrest=max([q-a for a in As[2:]]+list(mu)) if (len(As)>2 or mu) else 0
        closure=(q-A1-A2-1>Mrest) and (q-2*A1-1>Mrest)
        if not closure:
            print('K3 NOT CLOSURE',r,Mrest); counts['K3 NO_CLOSURE']+=1; continue
        bad3=[m for m in bm if m%3==0]
        if not bad3:
            counts['K3 closure no mult3']+=1
        else:
            counts['K3 SAT-needed']+=len(bad3)
            for m in bad3: satjobs.append(('K3',q,A,mu,m,bm))
        continue
    # DH
    for m in bm:
        maxD0=m*Delta//(q+Delta)
        bmv=b_match(q,lam,h,m)
        if bmv<=maxD0:
            counts['DH B_match']+=1; continue
        pk=parity_kill(q,A,mu,h,m)
        if pk:
            counts['DH parity']+=1; continue
        counts['DH SAT-needed']+=1
        satjobs.append((r['kind'],q,A,mu,m,bm))
print('counts',dict(counts))
print('satjobs',len(satjobs))
for j in satjobs[:100]: print('JOB',j)
