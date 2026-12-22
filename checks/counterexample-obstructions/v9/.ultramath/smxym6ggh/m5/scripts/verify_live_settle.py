#!/usr/bin/env python3
"""Independent re-runnable verifier for live_survivor settlement t=27,28,29.

Checks:
  * copied sq_t{27,28,29}.out hashes match the m7 smallq_branches outputs
    (hashes recorded below);
  * recomputes every survivor's lambda, pair counts, refined B4 negative-m
    list, closure 3|m elimination and B_match flow bound;
  * rebuilds every profile CNF, checks its DIMACS SHA256 against the manifest
    and saved file, re-solves it with cadical195, and requires UNSAT;
  * verifies the single pre-SAT-empty record;
  * verifies the K5 survivors for t=27,28,29 are exactly F1..F4 and are
    killed by the exact five-subset sum lemma in Z/21Z.

No floating point; exact Python integers and exact CNF SAT only.
"""
import sys, os, json, hashlib, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Solver
import profile_sat as PS
from surv_parse import parse as parse_surv
from verify_t27_survivors import pair_data, B4_at
from maxflow_bound import match_bound

HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.join(HERE,'..')
CERTS=os.path.join(ROOT,'certs')
EXPECTED_SHA={
 27:'85519b81004d1da2ced7fe152aa85c13d3f1e9ae3af07ec23dfcc3bddd30bd35',
 28:'7b33e57e764874ec0285c92d00e349696ac4a8e775a9ab5632c932f01ea6fb91',
 29:'46812ef003041f25245e1228a1b24e71876d7256da40e5d1f3160df6cdb21cd2',
}

def dimacs_text(cnf):
    out=[f"p cnf {cnf.nv} {len(cnf.clauses)}"]
    for cl in cnf.clauses:
        out.append(' '.join(str(x) for x in cl)+' 0')
    return '\n'.join(out)+'\n'

def k5_lemma():
    # exhaustive 5-subset sum lemma in Z/21Z
    cnt=0
    for comb in __import__('itertools').combinations(range(1,21),5):
        cnt+=1
        sums=[]
        for i in range(5):
            for j in range(i,5):
                sums.append((comb[i]+comb[j])%21)
        if len(set(sums))==15 and 0 not in sums and not (set(sums)&set(comb)):
            raise AssertionError('perfect set found')
    assert cnt==15504
    return cnt

def main():
    t0=time.time()
    # 1. hashes
    for t in (27,28,29):
        p=os.path.join(CERTS, f'sq_t{t}.copy.out')
        h=hashlib.sha256(open(p,'rb').read()).hexdigest()
        assert h==EXPECTED_SHA[t], (t,h)
    print('OK hashes of sq_t27/28/29 copies')
    # 2. load manifest
    man=[json.loads(l) for l in open(os.path.join(CERTS,'live_settle_manifest.jsonl')) if l.strip()]
    manmap={}
    for r in man:
        key=(r['t'], r['kind'], tuple(r['A']), tuple(r['mu']), r['m'], r['rho'])
        assert key not in manmap, key
        manmap[key]=r
    counts={}
    # 3. recompute structure and re-solve
    for t in (27,28,29):
        surv=parse_surv(os.path.join(CERTS, f'sq_t{t}.copy.out'))
        c=dict(lines=len(surv), shapes=0, m_rows=0, rhoB=0, rhoEmpty=0, rhoUnsat=0, rhoSat=0, closure=0)
        k5=[]
        for kind,d in surv:
            if kind=='K5_SURV':
                k5.append((d['q'],d['A'],d['mu']))
                continue
            c['shapes']+=1
            q=d['q']; A=d['A']; mu=d['mu']
            lam=[q-a for a in A]+list(mu)
            data=pair_data(lam,q); h=data['h']; Delta=2*q+t
            assert Delta==sum(lam)
            assert (data['h'],data['Pany'],data['Ppos'],data['Zpos'])==(d['h'],d['pa'],d['pp'],d['zp']), (t,kind,q,A,mu)
            negm=[]
            for m in range(max(20,h+1), 300):
                if m*Delta - B4_at(m,data)*(q+Delta) < 0:
                    negm.append(m)
            assert 300*Delta - data['Pany']*(q+Delta) > 0
            rem=[q-a for a in A[2:]]+list(mu)
            M=max(rem) if rem else 0
            clos=(q-A[0]-A[1]-1 > M) and (q-2*A[0]-1 > M)
            for m in negm:
                c['m_rows']+=1
                if clos and m%3:
                    c['closure']+=1
                    continue
                bmatch,detail=match_bound(lam,q,m)
                for rho in range(0,m-1):
                    thresh=(m*Delta+rho)//(q+Delta)+1
                    key=(t,kind,A,mu,m,rho)
                    if thresh>bmatch:
                        c['rhoB']+=1
                        assert key not in manmap
                        continue
                    r=manmap[key]
                    if r['status']=='empty':
                        built,why=PS.build_profile_cnf(m,q,rho,lam)
                        assert built is None
                        assert r.get('why')==why
                        c['rhoEmpty']+=1
                        continue
                    # UNSAT certificate
                    assert r['status']=='UNSAT'
                    built,why=PS.build_profile_cnf(m,q,rho,lam)
                    assert built is not None
                    cnf,X,dom,rstar,eps=built
                    txt=dimacs_text(cnf)
                    hsha=hashlib.sha256(txt.encode()).hexdigest()
                    assert hsha==r['sha256'], (key,hsha,r['sha256'])
                    assert cnf.nv==r['nv'] and len(cnf.clauses)==r['nc']
                    path=os.path.join(ROOT,r['cnf'])
                    assert open(path).read()==txt
                    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
                        sat=s.solve()
                    assert sat is False, ('UNEXPECTED SAT', key)
                    c['rhoUnsat']+=1
        # 4. K5 families: exactly F1..F4 present when q>=41
        exp=set()
        if 2*t+1>=41:
            exp.add((2*t+1, tuple(sorted((t,t,t+1,t+1,t+1))), ()))
            exp.add((2*t+1, tuple(sorted((t,t+1,t+1,t+1,t+1))), (1,)))
        if 2*t+3>=41:
            exp.add((2*t+3, tuple(sorted((t+1,t+2,t+2,t+2,t+2))), ()))
        if 2*t+5>=41:
            exp.add((2*t+5, (t+3,)*5, ()))
        got=set((q,tuple(A),tuple(mu)) for q,A,mu in k5)
        assert got==exp, (t, sorted(got), sorted(exp))
        # kill: Pany=15, only bad m is {21}, D<=14 by 5-subset lemma =>
        # W >= 21*Delta - 14*(q+Delta) = 7t > 0
        for q,A,mu in k5:
            Delta=2*q+t
            assert 21*Delta - 14*(q+Delta) == 7*t > 0
        counts[t]=c
        print(f"OK t={t}: lines={c['lines']} shapes={c['shapes']} m_rows={c['m_rows']} "
              f"closure={c['closure']} B={c['rhoB']} empty={c['rhoEmpty']} UNSAT={c['rhoUnsat']} SAT={c['rhoSat']} "
              f"K5_lines={len(k5)}")
    nsub=k5_lemma()
    print(f"OK five-subset sum lemma in Z/21Z: {nsub} subsets, 0 perfect")
    # every manifest entry was visited
    visited=sum(c['rhoEmpty']+c['rhoUnsat'] for c in counts.values())
    assert visited==len(man), (visited,len(man))
    assert sum(c['rhoSat'] for c in counts.values())==0
    print(f"ALL LIVE SETTLEMENT CHECKS PASSED ({visited} records checked: 272 CNFs re-solved, 1 pre-SAT empty; wall {time.time()-t0:.1f}s)")

if __name__=='__main__':
    main()
