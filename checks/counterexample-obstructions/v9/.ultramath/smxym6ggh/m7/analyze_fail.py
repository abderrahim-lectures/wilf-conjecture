import sys, time
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from branches import dh_k2_exceptions
from classify_t8 import pair_counts

def analyze(t):
    exc1,exc2,fail=dh_k2_exceptions(t)
    print(f"t={t} failures={len(fail)}")
    stats=dict(closure_fail=0, qconst=0, jobs=0, dp_bad=0)
    alljobs=set()
    for (A1,A2,mu,info) in fail:
        mu=list(mu); M=max(mu) if mu else 0
        h=len(mu)+2
        qv=max(41,2*M+2)
        # closure conditions at qv
        ok_closure = (qv-A1-A2-1 > M) and (qv-2*A1-1 > M) and (qv-A2 > M)
        if not ok_closure:
            stats['closure_fail']+=1
            print("CLOSURE FAIL",A1,A2,mu[:5],M,qv,info)
        # stabilize threshold
        Q=max(qv, A1+A2+M+3, 2*A2+M+3, 2*M+3, A1+M+3)
        # find max Pany,Ppos over q range
        pcs=[]
        maxpa=maxpp=0
        for q in range(qv, Q+2):
            hh,pa,pp=pair_counts([q-A1,q-A2]+mu,q)
            pcs.append((q,pa,pp))
            maxpa=max(maxpa,pa); maxpp=max(maxpp,pp)
        # check stable at Q and Q+1, Q+50,1000
        hQ,paQ,ppQ=pair_counts([Q-A1,Q-A2]+mu,Q)
        for qq in [Q+1,Q+50,1000]:
            if pair_counts([qq-A1,qq-A2]+mu,qq)!=(hQ,paQ,ppQ):
                print("NOT STABLE",A1,A2,mu[:5],Q,qq,(hQ,paQ,ppQ),pair_counts([qq-A1,qq-A2]+mu,qq))
        # bad (q,m) or bad m at q>=Q using stable pc
        # For q in [qv,Q-1]: compute bad m
        bad=set()
        for q in range(qv,Q):
            hh,pa,pp=pair_counts([q-A1,q-A2]+mu,q)
            Delta=2*q+t
            for m in range(max(20,h+1), 120):
                B3=min(pa,pp+m-1-h)
                if m*Delta-B3*(q+Delta)<0:
                    bad.add((q,m))
        # q>=Q stable: f=q*(2m-3B3)+t*(m-B3)
        for m in range(max(20,h+1), 120):
            B3=min(paQ,ppQ+m-1-h)
            a=2*m-3*B3; b=t*(m-B3)
            # worst at q=Q if a>=0 else -inf
            if a<0 or (a==0 and b<0) or (a>0 and a*Q+b<0):
                bad.add((Q,m))
        badm=sorted(set(m for q,m in bad))
        b3=list(badm)
        if badm:
            stats['qconst']+=1
            if any(m%3 for m in badm):
                stats['closure_fail']+=1
                print("BAD M NOT DIV3 and closure?", A1,A2,mu[:6], badm, ok_closure)
            tri=[m for m in badm if m%3==0]
            if tri:
                stats['jobs']+=1
                for m in tri: alljobs.add((m,A1,A2,tuple(mu)))
            print("  BAD",A1,A2,mu[:6],M,"badm",badm,"tri",tri,"closure",ok_closure)
    print("stats",stats,"total 3|m jobs",len(alljobs))
    return alljobs

if __name__=='__main__':
    for t in map(int,sys.argv[1:]):
        analyze(t)
