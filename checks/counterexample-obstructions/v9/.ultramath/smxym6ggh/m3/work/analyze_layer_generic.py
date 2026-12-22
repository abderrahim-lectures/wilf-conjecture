import sys, json
sys.dont_write_bytecode=True
sys.path.insert(0,'.')
from m8_verify_helpers import parse_sq, pair_counts_full, bad_m_exact, b_match, parity_kill
from scan_k2dh import _parts_le_tuple
from collections import Counter
t=int(sys.argv[1])
summ,surv=parse_sq(f'logs/sq_t{t}.out')
counts=Counter(); jobs=set()
for r in surv:
    q,A,mu,h=r['q'],r['A'],r['mu'],r['h']
    lam=[q-a for a in A]+list(mu)
    h2,pa2,pp2,pm2,zp2=pair_counts_full(lam,q)
    assert (h2,pa2,pp2,pm2,zp2)==(h,r['pa'],r['pp'],r['pm'],r['zp'])
    bm=bad_m_exact(q,t,h,pa2,pp2,pm2,zp2); Delta=2*q+t
    if r['kind']=='K5_SURV':
        assert bm==[21],(r,bm); counts['K5']+=1; continue
    if r['kind']=='K3_SURV':
        As=sorted(A); A1,A2=As[0],As[1]
        Mrest=max([q-a for a in As[2:]]+list(mu)) if (len(As)>2 or mu) else 0
        assert (q-A1-A2-1>Mrest) and (q-2*A1-1>Mrest),(r,Mrest)
        bad3=[m for m in bm if m%3==0]
        if not bad3: counts['K3_closure']+=1
        else:
            counts['K3_SAT_jobs']+=len(bad3)
            for m in bad3: jobs.add(('K3',q,t,m,A,mu))
        continue
    for m in bm:
        maxD0=m*Delta//(q+Delta); bmv=b_match(q,lam,h,m)
        if bmv<=maxD0: counts['DH_Bmatch']+=1; continue
        pk=parity_kill(q,A,mu,h,m)
        if pk: counts['DH_parity']+=1; continue
        counts['DH_SAT_jobs']+=1; jobs.add(('DH',q,t,m,A,mu))
ncases=nb4=nimp=nclos=0
for q in range(41,2*t+12):
    maxrest=(q-2)//2
    for A2 in range(1,5):
        for A3 in range(A2,(q+1)//2+1):
            R=t+1+A2+A3-q
            if R<0: continue
            for mu in _parts_le_tuple(R,maxrest):
                lam=[q-1,q-A2,q-A3]+list(mu)
                h,pa,pp,pm,zp=pair_counts_full(lam,q)
                bm=bad_m_exact(q,t,h,pa,pp,pm,zp)
                ncases+=1
                if not bm: nb4+=1; continue
                Mmu=mu[0] if mu else 0; M0=max(q-A3,Mmu); A1=1
                assert (q-A1-A2-1>M0) and (q-2*A1-1>M0),(q,A2,A3,mu,bm)
                if A2==2 and Mmu<q-A3-2: nimp+=1; continue
                bad3=[m for m in bm if m%3==0]
                if not bad3: nclos+=1; continue
                for m in bad3:
                    counts['A1_SAT_jobs']+=1
                    jobs.add(('A1',q,t,m,(1,A2,A3),mu))
jobs=sorted(jobs)
stats=dict(cases=ncases,b4_killed=nb4,impossible=nimp,closure_killed=nclos)
tasks=sum(m-1 for (_,_,_,m,_,_) in jobs)
print('t',t,'survivors',len(surv),'counts',dict(counts),'stats',stats)
print('kinds',Counter(r['kind'] for r in surv))
print('jobs',len(jobs),Counter(j[0] for j in jobs),'tasks',tasks)
json.dump(dict(counts=dict(counts),stats=stats,jobs=[list(j) for j in jobs]),open(f'certs/t{t}_jobs.json','w'),sort_keys=True)
