#!/usr/bin/env python3
"""Run the exact live-survivor settlement and save DIMACS CNF certificates
for every SAT call (status UNSAT or SAT) plus a manifest and summary."""
import sys, os, json, time, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import profile_sat as PS
from surv_parse import parse as parse_surv
from verify_t27_survivors import pair_data, B4_at
from maxflow_bound import match_bound

HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.join(HERE,'..')
CERTS=os.path.join(ROOT,'certs')
CNFD=os.path.join(CERTS,'cnfs_live')
os.makedirs(CNFD, exist_ok=True)

def write_dimacs(cnf, path):
    with open(path,'w') as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.clauses)}\n")
        for cl in cnf.clauses:
            f.write(' '.join(str(x) for x in cl)+' 0\n')
    h=hashlib.sha256(open(path,'rb').read()).hexdigest()
    return h

def solve_with_cert(q,t,A,mu,m,rho,tag):
    lam=[q-a for a in A]+list(mu)
    built,why=PS.build_profile_cnf(m,q,rho,lam)
    if built is None:
        return dict(status='empty',why=why)
    cnf,X,dom,rstar,eps=built
    import hashlib as _h
    key="|".join(map(str,[tag,q,t,A,mu,m,rho]))
    base=f"{tag.strip()}_{_h.sha1(key.encode()).hexdigest()[:12]}"
    mp=os.path.join(CNFD,base+'.cnf')
    h=write_dimacs(cnf,mp)
    from pysat.solvers import Solver
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat=s.solve(); model=s.get_model() if sat else None
    dt=time.time()-t0
    rec=dict(status='SAT' if sat else 'UNSAT', nv=cnf.nv, nc=len(cnf.clauses),
             cnf=os.path.relpath(mp, ROOT), sha256=h, solver='cadical195',
             seconds=round(dt,4))
    if sat:
        lev=PS.decode_levels(model,X,dom,m)
        res=PS.raw_verify(q,t,A,mu,m,rho,lev)
        rec['witness']=res
    return rec

def main():
    ts=[int(x) for x in sys.argv[1:]] or [27,28,29]
    manifest=[]
    summary={}
    for t in ts:
        src=os.path.join(CERTS, f'sq_t{t}.copy.out')
        surv=parse_surv(src)
        cnt=dict(lines=len(surv), shapes=0, m_rows=0, rhoB=0, rhoEmpty=0, rhoUnsat=0, rhoSat=0, closure=0)
        for kind,d in surv:
            if kind=='K5_SURV': continue
            cnt['shapes']+=1
            q=d['q']; A=d['A']; mu=d['mu']
            lam=[q-a for a in A]+list(mu)
            data=pair_data(lam,q); h=data['h']; Delta=2*q+t
            assert Delta==sum(lam)
            assert (data['h'],data['Pany'],data['Ppos'],data['Zpos'])==(d['h'],d['pa'],d['pp'],d['zp'])
            negm=[]
            for m in range(max(20,h+1), 300):
                if m*Delta - B4_at(m,data)*(q+Delta) < 0:
                    negm.append(m)
            assert 300*Delta - data['Pany']*(q+Delta) > 0
            rem=[q-a for a in A[2:]]+list(mu)
            M=max(rem) if rem else 0
            clos=(q-A[0]-A[1]-1 > M) and (q-2*A[0]-1 > M)
            for m in negm:
                cnt['m_rows']+=1
                base=dict(t=t,kind=kind,q=q,A=list(A),mu=list(mu),m=m,Delta=Delta,
                          h=h,Pany=data['Pany'],Ppos=data['Ppos'],Zpos=data['Zpos'],
                          M=M,closure=clos)
                if clos and m%3:
                    base['status']='CLOSURE_3m'; base['rhos']=[]
                    summary.setdefault(t,[]).append(base)
                    cnt['closure']=cnt.get('closure',0)+1
                    continue
                bmatch,detail=match_bound(lam,q,m)
                rhos=[]
                for rho in range(0,m-1):
                    thresh=(m*Delta + rho)//(q+Delta) + 1
                    if thresh > bmatch:
                        rec=dict(rho=rho,status='B',thresh=thresh,bmatch=bmatch)
                        cnt['rhoB']+=1
                    else:
                        rec=solve_with_cert(q,t,A,mu,m,rho,f"{kind}_t{t}")
                        rec['rho']=rho; rec['thresh']=thresh; rec['bmatch']=bmatch
                        if rec['status']=='UNSAT': cnt['rhoUnsat']+=1
                        elif rec['status']=='empty': cnt['rhoEmpty']+=1
                        elif rec['status']=='SAT': cnt['rhoSat']+=1
                        manifest.append({**dict(t=t,kind=kind,q=q,A=list(A),mu=list(mu),m=m,rho=rho),**rec})
                    rhos.append(rec)
                base['bmatch']=bmatch; base['status']='SETTLED'; base['rhos']=rhos
                summary.setdefault(t,[]).append(base)
        print(f"t={t} summary:", cnt, flush=True)
        summary[str(t)+'_counts']=cnt
    with open(os.path.join(CERTS,'live_settle_manifest.jsonl'),'w') as f:
        for r in manifest: f.write(json.dumps(r)+'\n')
    with open(os.path.join(CERTS,'live_settle_summary.json'),'w') as f:
        json.dump(summary,f)
    nsat=sum(1 for r in manifest if r['status']=='SAT')
    print(f"total SAT-call certificates: {len(manifest)}, SAT={nsat}, UNSAT={sum(1 for r in manifest if r['status']=='UNSAT')}")
if __name__=='__main__':
    main()
