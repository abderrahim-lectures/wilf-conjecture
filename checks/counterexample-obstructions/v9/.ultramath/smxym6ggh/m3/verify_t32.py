#!/usr/bin/env python3
"""Exact verifier for sparse layer t=32 (q >= 41, |L| <= 3q+32 => W >= 0).

All arithmetic exact integers / exact CNF SAT; no floats.  Run:
  python3 verify_t32.py [--fast]
(--fast skips the 160s k2df rescan, reading its saved exact output.)
"""
import os, sys, json, hashlib, time
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.dont_write_bytecode=True
from scan_k2df import audit_admissibility, scan_k2df, check_k1
from scan_k2dh import scan_k2dh, _parts_le_tuple
from sat_kunz_resid import build_cnf
from m8_verify_helpers import (pair_counts_full, bad_m_exact, b_match,
                               parity_kill, parse_sq, check_five_subset_lemma,
                               check_involution_parity_finite)
from pysat.solvers import Cadical195, Kissat404

EXPECTED_SQ_SHA='083fd937fff63ef032d54894167b1cd7b197818fa901b9699f74d1439a565c98'
EXPECTED_SUMMARY=dict(k3_cases=208658013,k3_mp=66,k3_maxpa=33,
                      k3dh=2466169,k3dh_surv=120,k4=8773735,k4_maxpa=14,
                      k4dh=360758,k4dh_surv=212,k5=8432,k5_maxpa=15)
EXPECTED_COUNTS={'K3_closure':176,'K3_SAT_jobs':124,'DH_parity':197,
                 'DH_Bmatch':212,'DH_SAT_jobs':51,'K5':4,'A1_SAT_jobs':15}
EXPECTED_A1=dict(cases=21037,b4_killed=20700,impossible=277,closure_killed=45)
EXPECTED_JOBS=190
EXPECTED_TASKS=4173

def compute_all():
    t=32
    fn=os.path.join(HERE,'logs','sq_t32.out')
    data=open(fn,'rb').read(); sha=hashlib.sha256(data).hexdigest()
    assert sha==EXPECTED_SQ_SHA,(sha,EXPECTED_SQ_SHA)
    summaries,surv=parse_sq(fn)
    E=EXPECTED_SUMMARY
    assert int(summaries['K3_SUMMARY']['cases'])==E['k3_cases']
    assert int(summaries['K3_SUMMARY']['maxp'])==E['k3_mp']
    assert int(summaries['K3_SUMMARY']['maxpa'])==E['k3_maxpa']
    assert int(summaries['K3DH_SUMMARY']['cases_with_Teq2plus'])==E['k3dh']
    assert int(summaries['K3DH_SUMMARY']['surv'])==E['k3dh_surv']
    assert int(summaries['K4_SUMMARY']['cases'])==E['k4']
    assert int(summaries['K4_SUMMARY']['maxpa'])==E['k4_maxpa']
    assert int(summaries['K4DH_SUMMARY']['cases'])==E['k4dh']
    assert int(summaries['K4DH_SUMMARY']['surv'])==E['k4dh_surv']
    assert int(summaries['K5_SUMMARY']['cases'])==E['k5']
    assert int(summaries['K5_SUMMARY']['maxpa'])==E['k5_maxpa']
    assert len(surv)==623
    counts=Counter(); jobs=set()
    for r in surv:
        q,A,mu,h=r['q'],r['A'],r['mu'],r['h']
        lam=[q-a for a in A]+list(mu)
        h2,pa2,pp2,pm2,zp2=pair_counts_full(lam,q)
        assert (h2,pa2,pp2,pm2,zp2)==(h,r['pa'],r['pp'],r['pm'],r['zp'])
        bm=bad_m_exact(q,t,h,pa2,pp2,pm2,zp2); Delta=2*q+t
        if r['kind']=='K5_SURV':
            assert bm==[21],(r,bm)
            assert 21*Delta-14*(q+Delta)==7*t>0
            counts['K5']+=1; continue
        if r['kind']=='K3_SURV':
            As=sorted(A); A1,A2=As[0],As[1]
            Mrest=max([q-a for a in As[2:]]+list(mu)) if (len(As)>2 or mu) else 0
            assert (q-A1-A2-1>Mrest) and (q-2*A1-1>Mrest)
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
                    assert (q-A1-A2-1>M0) and (q-2*A1-1>M0)
                    if A2==2 and Mmu<q-A3-2: nimp+=1; continue
                    bad3=[m for m in bm if m%3==0]
                    if not bad3: nclos+=1; continue
                    for m in bad3:
                        counts['A1_SAT_jobs']+=1
                        jobs.add(('A1',q,t,m,(1,A2,A3),mu))
    stats=dict(cases=ncases,b4_killed=nb4,impossible=nimp,closure_killed=nclos)
    return counts,stats,sorted(jobs)

def main():
    fast='--fast' in sys.argv; t0=time.time()
    print(f"OK [0] admissibility audit: {audit_admissibility()} triples")
    assert check_involution_parity_finite()
    check_five_subset_lemma()
    print("OK [0] parity finite audit and Z/21Z five-subset lemma")
    counts,stats,jobs=compute_all()
    assert dict(counts)==EXPECTED_COUNTS,(dict(counts),EXPECTED_COUNTS)
    assert stats==EXPECTED_A1,(stats,EXPECTED_A1)
    assert len(jobs)==EXPECTED_JOBS,len(jobs)
    saved=json.load(open(os.path.join(HERE,'certs','t32_jobs.json')))
    assert saved['counts']==EXPECTED_COUNTS and saved['stats']==EXPECTED_A1
    def canon(x):
        if isinstance(x,(list,tuple)): return tuple(canon(y) for y in x)
        return x
    assert [canon(x) for x in saved['jobs']]==[canon(j) for j in jobs]
    print(f"OK [1] sq_t32.out pinned; small-q settlement {dict(counts)}; {len(jobs)} unique SAT jobs; A1 branch {stats}")
    # verify certificates
    certdir=os.path.join(HERE,'certs','t32')
    recs=[json.loads(x) for x in open(os.path.join(HERE,'certs','t32_manifest.jsonl'))]
    assert len(recs)==EXPECTED_TASKS
    seen=Counter()
    for rec in recs:
        kind,q,t,m,rho=rec['kind'],rec['q'],rec['t'],rec['m'],rec['rho']
        A=tuple(rec['A']); mu=tuple(rec['mu']); Delta=2*q+t
        assert rec['Delta']==Delta and t==32
        K=(m*Delta+rho)//(q+Delta)+1
        assert rec['K']==K
        cl,nid=build_cnf(q,t,m,rho,A,mu,K)
        assert nid==rec['nvars'] and len(cl)==rec['nclauses']
        path=os.path.join(certdir,rec['file']); txt=open(path).read()
        assert hashlib.sha256(txt.encode()).hexdigest()==rec['sha256']
        exp=f"p cnf {nid} {len(cl)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in cl)
        assert txt==exp
        with Cadical195(bootstrap_with=cl) as s: assert not s.solve(),(path,'cadical SAT')
        with Kissat404(bootstrap_with=cl) as s: assert not s.solve(),(path,'kissat SAT')
        seen[(kind,q,t,m,A,mu)]+=1
    for (kind,q,t,m,A,mu) in jobs:
        assert seen[(kind,q,t,m,A,mu)]==m-1,(kind,q,m,seen[(kind,q,t,m,A,mu)])
    print(f"OK [2] {len(recs)} CNF certificates verified (sha/text, UNSAT cadical195+kissat404); all jobs x (m-1) rho covered")
    # k2 dh
    st2=scan_k2dh(32,verbose=False)
    assert st2['survivors']==[] and st2['partitions']==24206 and st2['closure_failing_checked']==0
    assert 'B4-negative survivors=0' in open(os.path.join(HERE,'logs','k2dh_scan_t32.out')).read()
    print(f"OK [3] k2 dh: {st2['partitions']} |T|>=4 partitions all closure-holding; independent margin scan 0 survivors")
    # k2 df
    if fast and os.path.exists(os.path.join(HERE,'logs','scan_k2df_t32.out')):
        txt=open(os.path.join(HERE,'logs','scan_k2df_t32.out')).read()
        assert 'survivors=0' in txt and 'checked=3054362' in txt and 'min_B4_bound=730' in txt
        print("OK [4] k2 df: saved exact scan t=32 checked=3054362 survivors=0 min_B4=730 (--fast)")
    else:
        check_k1(32)
        st=scan_k2df(32,verbose=False)
        assert st['survivors']==[] and st['checked']==3054362 and st['minf']==730,st
        print(f"OK [4] k2 df: checked={st['checked']} B4_killed={st['killed']} survivors=0 min_B4={st['minf']}")
    Kval=(2*(32+5))//5+2; Q=max(41,4*32+2,32+6*Kval)
    assert Kval==16 and Q==130
    print(f"OK [5] Theorem B: Q(32)={Q}; q>=130 closed analytically")
    print(f"ALL SPARSE LAYER t=32 CHECKS PASSED (elapsed {time.time()-t0:.1f}s)")
    return 0
if __name__=='__main__': sys.exit(main())
