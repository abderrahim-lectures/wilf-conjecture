#!/usr/bin/env python3
"""Independent exact verifier for the Delta=43 q=9 p_q=1 closure."""
import os,sys,json,glob,time,subprocess,random,itertools
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
ROOT=os.path.dirname(os.path.dirname(BASE))
sys.path.insert(0,os.path.join(BASE,'lib'))
import scan_pq1_hits as sph, pairbound as pb, kdc, regionbound as rb, sat_alloc as sa
import sat_realise as sr, sat_exist as se
import primcap_lib as pc, primcap_split_lib as pcs, refl_lib as rl
import engine_fast as ef, engine_opt as eo
from pysat.solvers import Solver
EXPECT=json.load(open(os.path.join(BASE,'certs','delta43_summary.json')))
_caps={}
def caps_cached(m,rho):
    key=(m,rho)
    if key not in _caps: _caps[key]=rb.region_caps_split(m,rho)
    return _caps[key]
def has_alloc(n,m,rho,aq):
    n9=n[9]; rstar=m-1-rho; A_lo,A_hi,B_lo,B_hi=pb.region_caps(rstar,rho); caps=caps_cached(m,rho)
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if not rb.allocation_ok(n,hd,caps,n9): continue
        l,LL8,LL9,LH9,HH9,HH10=rb.raw_components(n,hd)
        if min(LL8,A_hi)+min(LL9,A_lo)+LH9+min(HH9,B_hi)+min(HH10,B_lo)>=aq: return True
    return False
def load_cache():
    p=os.path.join(BASE,'certs','bounds_cache_delta43.jsonl')
    if not os.path.exists(p): p=os.path.join(ROOT,'.ultramath','smxym6ggh','m2','bounds_cache_delta43.jsonl')
    cache={}
    for line in open(p):
        if line.strip():
            r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
    return cache
def check_cache_sample(cache):
    items=sorted(cache.items()); step=max(1,len(items)//60); n=0
    for (nvec,m),bounds in items[::step]:
        nd={u:nvec[u-1] for u in range(1,10)}
        assert pb.compute_bounds(nd,m,capped=True)==bounds
        n+=1
    print(f"PASS A0: bounds cache recomputed exactly on {n} stratified groups")
def check_arith_layer():
    certs=os.path.join(BASE,'certs'); src=os.path.join(certs,'verify_arith.cpp')
    binp=os.path.join(BASE,'work','verify_arith')
    if (not os.path.exists(binp)) or os.path.getmtime(binp)<os.path.getmtime(src):
        subprocess.run(['g++','-O2','-std=c++17','-o',binp,src],check=True)
    inp=os.path.join(certs,'alive_input.tsv'); kill=os.path.join(certs,'arith_kill_delta43.jsonl'); surv=os.path.join(certs,'arith_surv_delta43.jsonl')
    out=subprocess.run([binp,inp,kill,surv],capture_output=True,text=True,check=True).stdout.strip()
    assert out=='VERIFY_ARITH_OK rows=152280 kill=105382 (P=104927 PR=455) surv=46898',out
    print('PASS C0: independent C++ verify_arith recomputed all 152,280 filter rows:',out)
    km={}
    for line in open(kill):
        if line.strip(): q=json.loads(line); km[(q['idx'],q['rho'])]=q['status']
    sk=set()
    for line in open(surv):
        if line.strip(): q=json.loads(line); sk.add((q['idx'],q['rho']))
    assert len(km)==105382 and len(sk)==46898 and set(km).isdisjoint(sk)
    assert sum(1 for v in km.values() if v=='P')==104927
    assert sum(1 for v in km.values() if v=='PR')==455
    return km,sk
def check_records(hits,cache,km,sk,sweep):
    full={}
    for line in open(os.path.join(BASE,'certs','full_delta43.jsonl')):
        if line.strip(): r=json.loads(line); assert r['idx'] not in full; full[r['idx']]=r
    assert len(full)==len(hits) and set(full)==set(range(len(hits)))
    tot=Counter(); t0=time.time(); alive_checked=0
    for idx,h in enumerate(hits):
        r=full[idx]
        assert r['Delta']==43 and r['m']==h['m'] and r['n']==h['n'] and r['alpha_q']==h['alpha_q']
        assert r['rho_lo']==h['rho'][0] and r['rho_hi']==h['rho'][1]
        assert {int(k):v for k,v in r['lam'].items()}==h['lam']
        calls=h['rho'][1]-h['rho'][0]+1
        assert r['calls']==calls and len(r['status'])==calls
        nd=pb.level_counts(h['lam'],h['alpha_q']); nvec=tuple(nd[u] for u in range(1,10))
        b=cache[(nvec,h['m'])]; assert r['bound']==b
        assert set(r['status'])<={'B','K','A','C','R','U','E','S'}
        assert r['sat']==r['status'].count('S')
        if r['sat']==0: assert r['witnesses']==[]
        by=Counter(r['status']); assert dict(sorted(by.items()))==r['by_status']
        m=h['m']; aq=h['alpha_q']; S=kdc.level_sizes_from_lam(h['lam'],9)
        ndict={u:nd[u] for u in range(1,10)}
        for j,rho in enumerate(range(h['rho'][0],h['rho'][1]+1)):
            st=r['status'][j]
            if b[rho]<aq: assert st=='B',('B',idx,rho,st)
            elif kdc.kdc_kill(S,9,m,rho): assert st=='K',('K',idx,rho,st)
            else:
                al=has_alloc(ndict,m,rho,aq)
                if st=='A': assert not al,('A',idx,rho)
                else:
                    assert al,('non-A without alloc',idx,rho,st)
                    alive_checked+=1; key=(idx,rho)
                    if st=='C': assert km.get(key)=='P',('C',idx,rho)
                    elif st=='R': assert km.get(key)=='PR',('R',idx,rho)
                    elif st in ('U','E','S'):
                        assert key in sk and key in sweep,('surv missing',idx,rho,st)
                        assert sweep[key]['status']==st,('sweep mismatch',idx,rho,st,sweep[key]['status'])
                    else: raise AssertionError(('bad status',st))
        tot.update(r['status'])
    for ch in 'BKACRUES':
        assert tot[ch]==EXPECT[ch],(ch,tot[ch],EXPECT[ch])
    assert tot['S']==EXPECT['S']==0
    print(f"PASS B: full Delta=43 certificate complete: 26,460 hits, 625,495 calls; totals "+' '.join(f"{c}={tot[c]}" for c in 'BKACRUES')+f"; alive={alive_checked} ({time.time()-t0:.1f}s)")
    return full
def check_sweep_certs(sk,sweep,hits):
    alloc_map={}
    for line in open(os.path.join(BASE,'certs','surv_allocs.jsonl')):
        if line.strip():
            r=json.loads(line); alloc_map[(r['idx'],r['rho'])]=r['allocs']
    assert set(alloc_map)==sk and len(alloc_map)==46898
    assert len(sweep)==46898 and set(sweep)==sk
    for k,sr in sweep.items():
        assert sr['status'] in ('U','E'),(k,sr['status'])
        assert sr['nallocs']==len(alloc_map[k]) and sr['nallocs']>=1
        if sr['status']=='U':
            assert sr.get('nvars',0)>0 and sr.get('nclauses',0)>0
    print('PASS D0: 46,898 survivor allocation lists complete, exact nallocs match; 0 SAT')
    cntE=0
    for (idx,rho),sr in sweep.items():
        if sr['status']=='E':
            cntE+=1; h=hits[idx]; m=h['m']; q=9
            lm=Counter({q-d:mult for d,mult in h['lam'].items()}); lm[q]+=m-1-h['h']
            assert se.build_cnf_exist(m,q,rho,lm,h['n'],pq=1) is None,('E builds',idx,rho)
    if cntE: print(f'PASS D1: {cntE} pre-SAT empty calls rebuilt None by plain exact encoder')
    return alloc_map
def check_u_sample(sweep,alloc_map,hits):
    ucalls=sorted(k for k,v in sweep.items() if v['status']=='U')
    assert len(ucalls)==EXPECT['U']
    k=min(30,len(ucalls)); picks=[ucalls[(i*(len(ucalls)-1))//max(1,k-1)] for i in range(k)]
    rnd=random.Random(20261222); picks+=rnd.sample(ucalls,min(10,len(ucalls)))
    picks=list(dict.fromkeys(picks)); t0=time.time()
    for idx,rho in picks:
        h=hits[idx]; m=h['m']; q=9
        lm=Counter({q-d:mult for d,mult in h['lam'].items()}); lm[q]+=m-1-h['h']
        built=se.build_cnf_exist(m,q,rho,lm,h['n'],pq=1)
        assert built is not None,('U plain empty',idx,rho)
        with Solver(name='kissat404',bootstrap_with=built[0].clauses) as s:
            assert not s.solve(),('SAT counterexample!',idx,rho)
        assert len(alloc_map[(idx,rho)])>=1
    print(f'PASS D2: {len(picks)} U calls re-solved UNSAT with unstrengthened plain exact CNF + kissat404 ({time.time()-t0:.1f}s)')
def check_controls():
    ex=json.load(open(os.path.join(ROOT,'.ultramath','smxym6ggh','m5','certs','q9_delta41_examples.json')))
    assert len(ex)==9; ok=0
    for e in ex:
        m=e['m']; rho=e['rho']; lv0=e['lev']
        lv={int(k):v for k,v in lv0.items()} if isinstance(lv0,dict) else {r:lv0[r] for r in range(m)}
        chk=sr.check_semigroup(m,9,rho,lv); prim=chk['prim_by_level']; assert prim.get(9,0)==1
        lm=Counter(lv[r] for r in range(1,m)); aq=lm.get(9,0)-1
        nd={u:lm.get(u,0) for u in range(1,10)}
        n_hit=1+sum(v for j,v in prim.items() if j<9); rstar=m-1-rho
        h_act={u:sum(1 for r in range(rstar+1,m) if lv[r]==u) for u in range(1,10)}; h_act[1]=0
        rem=n_hit-nd[1]-1; gc=pc.geom_caps(m,rho); gcs=pcs.geom_caps_split(m,rho)
        assert pcs.primcap_split_ok_for_h(nd,h_act,m,rho,gc,gcs,aq,rem),('actual split fail',m,rho)
        assert rl.reflection_ok_counts(nd,h_act,m,rho),('actual refl fail',m,rho)
        allocs=sa.get_allocations(nd,m,rho,aq); assert h_act in allocs
        built=ef.build_base_fast(m,9,rho,lm,n_hit,pq=1); assert built is not None
        cnf,X,dom,r2,eps=built; clauses=list(cnf.clauses); nv=cnf.nv; seen=set()
        for r in range(1,m):
            if r==r2: continue
            rp=(r2-r)%m
            if rp==0: continue
            key=(min(r,rp),max(r,rp))
            if key in seen: continue
            seen.add(key); need=9 if (r<=r2 and rp<=r2) else 10
            for u in dom[r]:
                for v in dom[rp]:
                    if u+v<need:
                        cl=[-X[(r,u)]]
                        if rp!=r: cl.append(-X[(rp,v)])
                        clauses.append(cl)
        sels,nv=eo.add_shared_alloc_gates(clauses,X,lm,r2,m,allocs,nv)
        with Solver(name='glucose42',bootstrap_with=clauses) as s:
            assert s.solve(),('actual control rejected',m,rho); model=s.get_model()
        lev=sr.decode(model,X,dom,m); chk2=sr.check_semigroup(m,9,rho,lev)
        assert sum(v for j,v in chk2['prim_by_level'].items() if j<9)==n_hit-1
        ok+=1
    print(f'PASS D3: {ok}/9 actual q=9 p_q=1 Delta=41 semigroups pass new filters and are accepted by reflection+shared-gate CNF')
def main():
    t0=time.time(); cnt,hits=sph.partition_hits(9,43)
    assert cnt==14008 and len(hits)==26460
    assert sum(h['rho'][1]-h['rho'][0]+1 for h in hits)==625495
    print('PASS A: Delta=43 scan totals: 14,008 partitions, 26,460 hits, 625,495 calls')
    cache=load_cache(); check_cache_sample(cache)
    km,sk=check_arith_layer()
    sweep={}
    for p in sorted(glob.glob(os.path.join(BASE,'certs','cert43_s*.jsonl'))):
        for line in open(p):
            if line.strip(): r=json.loads(line); sweep[(r['idx'],r['rho'])]=r
    assert len(sweep)==46898
    full=check_records(hits,cache,km,sk,sweep)
    alloc_map=check_sweep_certs(sk,sweep,hits)
    check_u_sample(sweep,alloc_map,hits)
    check_controls()
    print(f'ALL DELTA=43 VERIFIER CHECKS PASSED ({time.time()-t0:.1f}s)')
if __name__=='__main__': main()
