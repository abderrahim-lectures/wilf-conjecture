#!/usr/bin/env python3
"""Exact verifier for Delta=44 closure (if sweep complete)."""
import os,sys,json,glob,time,subprocess,random,itertools
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
ROOT=os.path.dirname(os.path.dirname(BASE))
sys.path.insert(0,os.path.join(BASE,'lib'))
import scan_pq1_hits as sph, pairbound as pb, kdc, regionbound as rb
import sat_realise as sr, sat_exist as se
from pysat.solvers import Solver
EXPECT=json.load(open(os.path.join(BASE,'certs','delta44_summary.json')))
_caps={}
def caps_cached(m,rho):
    if (m,rho) not in _caps: _caps[(m,rho)]=rb.region_caps_split(m,rho)
    return _caps[(m,rho)]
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
def main():
    t0=time.time(); cnt,hits=sph.partition_hits(9,44)
    assert cnt==15761 and len(hits)==33947
    assert sum(h['rho'][1]-h['rho'][0]+1 for h in hits)==901722
    print('PASS A: Delta=44 scan totals 15,761/33,947/901,722')
    cache={}
    for line in open(os.path.join(BASE,'delta44','bounds_cache_delta44.jsonl')):
        if line.strip():
            r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
    items=sorted(cache.items()); step=max(1,len(items)//50); nchk=0
    for (nvec,m),bounds in items[::step]:
        nd={u:nvec[u-1] for u in range(1,10)}
        assert pb.compute_bounds(nd,m,capped=True)==bounds
        nchk+=1
    print('PASS A0: Delta=44 bounds cache sample recomputed',nchk)
    src=os.path.join(BASE,'scripts','filter_allocs.cpp'); binp=os.path.join(BASE,'work','filter_allocs')
    if (not os.path.exists(binp)) or os.path.getmtime(binp)<os.path.getmtime(src):
        subprocess.run(['g++','-O2','-std=c++17','-o',binp,src],check=True)
    inpt=os.path.join(BASE,'delta44','alive_input.tsv')
    tmp=os.path.join(BASE,'work','filter_allocs_delta44_check.jsonl')
    out=subprocess.run([binp,inpt,tmp],capture_output=True,text=True,check=True).stdout.strip()
    assert out=='ALLOC_SCAN rows=223530 surv=74027 killP=148792 killR=711',out
    print('PASS C0: independent C++ filter_allocs recomputation:',out)
    kill={}
    for line in open(os.path.join(BASE,'delta44','arith_kill_delta44.jsonl')):
        if line.strip():
            r=json.loads(line); kill[(r['idx'],r['rho'])]=r['status']
    surv=set()
    for line in open(os.path.join(BASE,'delta44','arith_surv_delta44.jsonl')):
        if line.strip():
            r=json.loads(line); surv.add((r['idx'],r['rho']))
    assert len(kill)==149503 and len(surv)==74027
    assert sum(1 for v in kill.values() if v=='P')==148792
    assert sum(1 for v in kill.values() if v=='PR')==711
    assert set(kill).isdisjoint(surv)
    alloc_map={}
    for line in open(os.path.join(BASE,'certs','surv_allocs_delta44.jsonl')):
        if line.strip():
            r=json.loads(line); alloc_map[(r['idx'],r['rho'])]=r['allocs']
    tmpmap={}
    for line in open(tmp):
        if line.strip():
            r=json.loads(line); tmpmap[(r['idx'],r['rho'])]=r['allocs']
    assert set(tmpmap)==surv and tmpmap==alloc_map
    print('PASS C1: 74,027 survivor allocation lists exactly match independent C++ rebuild')
    sweep={}
    for p in sorted(glob.glob(os.path.join(BASE,'certs','cert44_s*.jsonl'))):
        for line in open(p):
            if line.strip():
                r=json.loads(line); sweep[(r['idx'],r['rho'])]=r
    assert len(sweep)==74027 and set(sweep)==surv
    for k,sr in sweep.items():
        assert sr['status'] in ('U','E'),(k,sr['status'])
        assert sr['nallocs']==len(alloc_map[k]) and sr['nallocs']>=1
        if sr['status']=='U':
            assert sr.get('nvars',0)>0 and sr.get('nclauses',0)>0
    print('PASS D0: 74,027 sweep records cover all filter survivors, nallocs match; 0 SAT')
    full={}
    for line in open(os.path.join(BASE,'certs','full_delta44.jsonl')):
        if line.strip(): r=json.loads(line); assert r['idx'] not in full; full[r['idx']]=r
    assert len(full)==len(hits)
    tot=Counter(); alive_checked=0
    for idx,h in enumerate(hits):
        r=full[idx]
        assert r['Delta']==44 and r['m']==h['m'] and r['n']==h['n'] and r['alpha_q']==h['alpha_q']
        assert r['rho_lo']==h['rho'][0] and r['rho_hi']==h['rho'][1]
        assert {int(k):v for k,v in r['lam'].items()}==h['lam']
        calls=h['rho'][1]-h['rho'][0]+1
        assert r['calls']==calls and len(r['status'])==calls
        nd=pb.level_counts(h['lam'],h['alpha_q']); nvec=tuple(nd[u] for u in range(1,10))
        b=cache[(nvec,h['m'])]; assert r['bound']==b
        assert set(r['status'])<={'B','K','A','C','R','U','E','S'}
        assert r['sat']==0 and r['witnesses']==[]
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
                    assert al,('non-A no alloc',idx,rho,st)
                    alive_checked+=1; key=(idx,rho)
                    if st=='C': assert kill.get(key)=='P',('C',idx,rho)
                    elif st=='R': assert kill.get(key)=='PR',('R',idx,rho)
                    elif st in ('U','E','S'):
                        assert key in surv and key in sweep and sweep[key]['status']==st
                    else: raise AssertionError(('bad',st))
        tot.update(r['status'])
    for ch in 'BKACRUES': assert tot[ch]==EXPECT[ch],(ch,tot[ch],EXPECT[ch])
    assert tot['S']==0
    print('PASS B: full Delta=44 certificate complete; totals '+' '.join(f'{c}={tot[c]}' for c in 'BKACRUES')+f' alive={alive_checked}')
    for (idx,rho),sr in sweep.items():
        if sr['status']=='E':
            h=hits[idx]; m=h['m']
            lm=Counter({9-d:mult for d,mult in h['lam'].items()}); lm[9]+=m-1-h['h']
            assert se.build_cnf_exist(m,9,rho,lm,h['n'],pq=1) is None
    ucalls=sorted(k for k,v in sweep.items() if v['status']=='U')
    k=min(20,len(ucalls)); picks=[ucalls[(i*(len(ucalls)-1))//max(1,k-1)] for i in range(k)]
    rnd=random.Random(20261223); picks+=rnd.sample(ucalls,min(10,len(ucalls)))
    picks=list(dict.fromkeys(picks)); t1=time.time()
    for idx,rho in picks:
        h=hits[idx]; m=h['m']
        lm=Counter({9-d:mult for d,mult in h['lam'].items()}); lm[9]+=m-1-h['h']
        built=se.build_cnf_exist(m,9,rho,lm,h['n'],pq=1); assert built is not None
        with Solver(name='kissat404',bootstrap_with=built[0].clauses) as s:
            assert not s.solve(),('SAT!',idx,rho)
    print(f'PASS D2: {len(picks)} U calls re-solved UNSAT plain exact+kissat404 ({time.time()-t1:.1f}s)')
    print(f'ALL DELTA=44 VERIFIER CHECKS PASSED ({time.time()-t0:.1f}s)')
if __name__=='__main__': main()
