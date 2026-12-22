import sys, os
sys.path.insert(0,'scripts')
from analyze_t2829_surv import parse
from verify_t27_survivors import pair_data, B4_at
from maxflow_bound import match_bound
M7='../m7'
for t in (28,29):
    print('#### t=',t)
    for kind,d in parse(os.path.join(M7,f'sq_t{t}.out')):
        q=d['q']; A=d['A']; mu=d['mu']
        lam=[q-a for a in A]+list(mu)
        data=pair_data(lam,q); h=data['h']; Delta=2*q+t
        neg=[]
        for m in range(max(20,h+1), 300):
            b4=B4_at(m,data)
            if m*Delta - b4*(q+Delta) < 0: neg.append(m)
        if not neg: continue
        rem=[q-a for a in A[2:]]+list(mu); M=max(rem) if rem else 0
        clos=(q-A[0]-A[1]-1>M) and (q-2*A[0]-1>M)
        live=[]
        for m in neg:
            if clos and m%3: continue
            bm,detail=match_bound(lam,q,m)
            val=m*Delta - bm*(q+Delta)
            if val<0: live.append((m,bm,val))
        if live:
            print(f"{kind} q={q} A={A} mu={mu} h={h} clos={clos} neg={neg} LIVE={live}")
