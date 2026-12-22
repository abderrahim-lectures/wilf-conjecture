#!/usr/bin/env python3
"""Settle all non-k5 small-q survivors at t=27,28,29 by exact finite SAT.

For every survivor shape (q,t,A,mu) and every m where the refined B4 bound
can be negative, either closure (3|m) or the B_match flow bound eliminates,
or an exact fixed-profile CNF is solved by cadical195.  A SAT model is
independently decoded and verified from the raw Apery set; it would be an
explicit Wilf counterexample.
"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from surv_parse import parse as parse_surv  # noqa
from verify_t27_survivors import pair_data, B4_at
from maxflow_bound import match_bound
import profile_sat as PS

M7 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'm7')

def main():
    ts = [int(x) for x in sys.argv[1:]] or [27,28,29]
    outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certs')
    os.makedirs(outdir, exist_ok=True)
    allrec=[]
    for t in ts:
        path=os.path.join(M7, f'sq_t{t}.out')
        if not os.path.exists(path):
            print('missing', path); continue
        surv=parse_surv(path)
        recs=[]
        print(f'======== t={t}: {len(surv)} survivor lines')
        for kind,d in surv:
            if kind=='K5_SURV':
                continue  # uniformly killed by five-subset sum lemma
            q=d['q']; A=d['A']; mu=d['mu']
            lam=[q-a for a in A]+list(mu)
            data=pair_data(lam,q); h=data['h']; Delta=2*q+t
            assert (data['h'],data['Pany'],data['Ppos'],data['Zpos'])==(d['h'],d['pa'],d['pp'],d['zp'])
            assert Delta == sum(lam), (t,q,A,mu,Delta,sum(lam))
            # refined B4 negative m
            negm=[]
            for m in range(max(20,h+1), 300):
                b4=B4_at(m,data)
                if m*Delta - b4*(q+Delta) < 0:
                    negm.append(m)
            assert 300*Delta - data['Pany']*(q+Delta) > 0
            # closure hypothesis (top two deficits q-A1,q-A2, M = max remaining)
            rem=[q-a for a in A[2:]]+list(mu)
            M=max(rem) if rem else 0
            clos=(q-A[0]-A[1]-1 > M) and (q-2*A[0]-1 > M)
            for m in negm:
                if clos and m%3:
                    recs.append(dict(kind=kind,q=q,t=t,A=A,mu=mu,m=m,status='CLOSURE_3m',
                                     rho_status=''))
                    continue
                bmatch, detail = match_bound(lam, q, m)
                rho_status=[]
                sat_any=False
                for rho in range(0, m-1):
                    thresh=(m*Delta + rho)//(q+Delta) + 1
                    if thresh > bmatch:
                        rho_status.append((rho,'B',thresh))
                        continue
                    t0=time.time()
                    st,res,nv,nc=PS.solve_profile(q,t,A,mu,m,rho)
                    dt=time.time()-t0
                    rho_status.append((rho,st,thresh, res if st=='SAT' else None, round(dt,3), nv, nc))
                    if st=='SAT':
                        sat_any=True
                        print('!!!! SAT MODEL', kind, q, t, A, mu, m, rho, res)
                recs.append(dict(kind=kind,q=q,t=t,A=A,mu=mu,m=m,status='SAT' if sat_any else 'SOLVED',
                                 bmatch=bmatch, rho_status=rho_status))
                cnt={}
                for rs in rho_status: cnt[rs[1]]=cnt.get(rs[1],0)+1
                print(f"  {kind} q={q} A={A} mu={mu} m={m} clos={clos} negm={negm} Bmatch={bmatch} rho_counts={cnt}")
        out=os.path.join(outdir, f't{t}_live_settle.json')
        with open(out,'w') as fh:
            json.dump(recs, fh)
        n_sat=sum(1 for r in recs if r.get('status')=='SAT')
        print(f'==== t={t} done: {len(recs)} live (shape,m) rows, SAT={n_sat}; saved {out}')
        allrec.append((t,recs))
    print('ALL LIVE SURVIVOR SETTLEMENT RUNS COMPLETE; SAT=', sum(1 for t,r in allrec for x in r if x.get('status')=='SAT'))

if __name__=='__main__':
    main()
