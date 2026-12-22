import sys, time
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from branches import dh_k2_exceptions
from classify_t8 import pair_counts
from fractions import Fraction

def analyze_shape(t,A1,A2,mu):
    mu=list(mu); M=max(mu) if mu else 0
    h=len(mu)+2
    R=t+A1+A2
    assert sum(mu)==R,(t,A1,A2,mu,R)
    qv=max(41,2*M+2)
    # closure conditions at qv
    closure = (qv-A1-A2-1 > M) and (qv-2*A1-1 > M) and (qv-A2 > M)
    Q=max(qv, A1+A2+M+2, 2*A2+M+2, 2*M+2, A1+M+1)
    assert Q-A1-A2-1 > M and Q-A1 > M and Q > 2*A2+M+1 and Q > 2*M+1 and Q > A2
    # pair counts for q in [qv,Q)
    bad=[]  # (q,m)
    maxpa=0
    pcs={}
    for q in range(qv,Q):
        hh,pa,pp=pair_counts([q-A1,q-A2]+mu,q)
        pcs[q]=(pa,pp); maxpa=max(maxpa,pa)
    hQ,paQ,ppQ=pair_counts([Q-A1,Q-A2]+mu,Q)
    maxpa=max(maxpa,paQ)
    # verify stability by comparing at Q+1,Q+7,1000 (test; proof is analytic conditions above)
    for qq in (Q+1,Q+7,1000):
        assert pair_counts([qq-A1,qq-A2]+mu,qq)==(hQ,paQ,ppQ),(t,A1,A2,mu,Q,qq)
    m0=max(20,h+1)
    Mmax=max(maxpa,(3*maxpa+1)//2)+2
    Delta_q=lambda q: 2*q+t
    for q in range(qv,Q):
        pa,pp=pcs[q]
        Dq=Delta_q(q)
        for m in range(m0,Mmax+1):
            B3=min(pa,pp+m-1-h)
            if m*Dq-B3*(q+Dq)<0:
                bad.append((q,m))
    for m in range(m0,Mmax+1):
        B3=min(paQ,ppQ+m-1-h)
        a=2*m-3*B3; b=t*(m-B3)
        # f at q = q*(a)+b for q>=Q; check if negative for some q>=Q
        if a<0: bad.append((Q,m))
        elif a==0 and b<0: bad.append((Q,m))
        elif a>0 and a*Q+b<0: bad.append((Q,m))
    # Also ensure for m>Mmax bound positive everywhere: check inequality
    assert Mmax+1 > maxpa and 2*(Mmax+1) > 3*maxpa
    bad_ms=sorted(set(m for q,m in bad))
    # check closure kill and collect 3|m jobs
    jobs=set(); unkilled=[]
    for m in bad_ms:
        if m%3:
            if closure: continue
            else: unkilled.append(m)
        else:
            jobs.add(m)
    return dict(h=h,M=M,qv=qv,Q=Q,closure=closure,bad_ms=bad_ms,jobs=jobs,unkilled=unkilled,
                maxpa=maxpa,paQ=paQ,ppQ=ppQ)

def check_t(t):
    t0=time.time()
    exc1,exc2,fail=dh_k2_exceptions(t)
    shapes=exc1+exc2+fail
    alljobs=set(); unkilled=[]
    badcnt=0
    for (A1,A2,mu,info) in shapes:
        res=analyze_shape(t,A1,A2,mu)
        if res['bad_ms']:
            badcnt+=1
            if res['unkilled']:
                unkilled.append((A1,A2,tuple(mu),res['unkilled']))
            for m in res['jobs']:
                alljobs.add((m,A1,A2,tuple(mu)))
        if not res['closure']:
            print("CLOSURE FALSE",t,A1,A2,mu[:5],res['qv'])
    print(f"t={t}: shapes={len(shapes)} (exc {len(exc1)+len(exc2)}, fail {len(fail)}) badshapes={badcnt} unkilled={len(unkilled)} jobs={len(alljobs)} time={round(time.time()-t0,1)}")
    if unkilled: print(" UNKILLED sample",unkilled[:5])
    stats=dict(shapes=len(shapes), exc=len(exc1)+len(exc2), fail=len(fail), bad=badcnt, jobs=len(alljobs))
    return alljobs,unkilled,stats

if __name__=='__main__':
    for t in map(int,sys.argv[1:]):
        check_t(t)
