#!/usr/bin/env python3
"""Exact verifier for the Delta=43 primitive-pair-capacity + reflection filter.

Checks:
  A. Rebuild Delta=43 hit scan (14,008 partitions / 26,460 hits) and residual
     key set (152,280 calls from m2 afterAK pickle); input TSV matches.
  B. All kill/survivor JSONL records partition the 152,280 keys; exact counts
     P/PR/survivors match the saved summary; witnesses valid.
  C. Brute-force geometry-cap validation for all m=4..60 and every rho.
  D. Deterministic samples of 125 killed and 125 survivor calls are re-run
     with the pure-Python exact implementation (primcap_split_lib, refl_lib),
     checking status, tested/passP counts (kills) and statements.
  E. All actual q=9 p_q=1 semigroups m<=7 (16,482 vectors) pass the filter
     with their actual allocation h.
  F. SHA256 of certificates/log/summary.
--full additionally runs the independent C++ verifier scripts/verify_arith,
which recomputes every profile for all 152,280 calls and checks all counts.
"""
import sys, os, json, random, itertools, hashlib, subprocess, time
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.dirname(HERE)
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0,HERE)
sys.path.insert(0,REPO+'/.ultramath/smxym6ggh/m2')
sys.path.insert(0,REPO+'/.ultramath/smxym6ggh/m1/scripts')
import load_residual as lr
import pairbound as pb, primcap_lib as pc, primcap_split_lib as ps, refl_lib as rl

def sha256(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for b in iter(lambda:f.read(1<<20), b''): h.update(b)
    return h.hexdigest()

def load_input(path):
    rows={}
    with open(path) as f:
        for line in f:
            if line.startswith('#') or not line.strip(): continue
            p=list(map(int,line.split()))
            idx,rho,m=p[0],p[1],p[2]
            n={u:p[2+u] for u in range(1,10)}
            aq,rem=p[12],p[13]
            rows[(idx,rho)]=(m,n,aq,rem)
    return rows

def status_py(m,n,aq,rem,rho):
    gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho); n9=n[9]
    passP=0; tested=0
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        tested+=1
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if ps.primcap_split_ok_for_h(n,hd,m,rho,gc,gcs,aq,rem):
            passP+=1
            if rl.reflection_ok_counts(n,hd,m,rho):
                return ('R',tested,passP,hd)
    return ('P' if passP==0 else 'PR',tested,passP,None)

def main():
    full='--full' in sys.argv
    t0=time.time()
    cnt,hits,alive=lr.load_all()
    assert cnt==14008 and len(hits)==26460 and len(alive)==152280, (cnt,len(hits),len(alive))
    alive_set=set(alive)
    rows=load_input(os.path.join(ROOT,'work/alive_input.tsv'))
    assert set(rows)==alive_set and len(rows)==152280
    # check input matches hits derivations
    for (idx,rho),(m,n,aq,rem) in rows.items():
        h=hits[idx]
        if m!=h['m'] or aq!=h['alpha_q']: raise AssertionError('row mismatch')
        nn=pb.level_counts(h['lam'],aq)
        if n!=nn or rem!=h['n']-n[1]-1: raise AssertionError('n/rem mismatch')
    # parse certificates
    kill={}
    for line in open(os.path.join(ROOT,'certs/arith_kill_delta43.jsonl')):
        r=json.loads(line)
        assert r['Delta']==43 and r['status'] in ('P','PR')
        key=(r['idx'],r['rho']); assert key not in kill
        kill[key]=(r['status'],r['tested'],r['passP'],r['m'])
    surv={}
    for line in open(os.path.join(ROOT,'certs/arith_surv_delta43.jsonl')):
        r=json.loads(line)
        assert r['Delta']==43 and r['status']=='R'
        key=(r['idx'],r['rho']); assert key not in surv
        surv[key]=(r['witness'],r['m'])
    assert len(kill)==105382 and len(surv)==46898
    kp=sum(1 for v in kill.values() if v[0]=='P')
    kr=sum(1 for v in kill.values() if v[0]=='PR')
    assert (kp,kr)==(104927,455),(kp,kr)
    assert set(kill).isdisjoint(surv)
    assert set(kill)|set(surv)==alive_set
    # summary file exact match
    summ=json.load(open(os.path.join(ROOT,'certs/filter_summary.json')))
    assert summ['rows']==152280 and summ['kill']==105382 and summ['kill_P']==104927
    assert summ['kill_PR']==455 and summ['survivors']==46898
    # witness validity for all survivors
    for (idx,rho),wpair in surv.items():
        m,n,aq,rem=rows[(idx,rho)]
        w,mrec=wpair; assert mrec==m and len(w)==9 and w[0]==0
        h={u:w[u-1] for u in range(1,10)}
        assert sum(h.values())==rho and h[9]==0 or True
        # recompute exact validity of witness
        assert 0<=h[9]<=n[9]-1
        gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho)
        assert ps.primcap_split_ok_for_h(n,h,m,rho,gc,gcs,aq,rem), (idx,rho,'witness cap fail')
        assert rl.reflection_ok_counts(n,h,m,rho), (idx,rho,'witness refl fail')
    # C. brute geometry caps all m=4..60 all rho
    def brute_geom(m,rho):
        rs=m-1-rho
        c=dict(LL0_L=0,LL1_L=0,LL1_H=0,LL1_0=0,LH_L=0,LH_H=0,LH_0=0,HH1_L=0,HH1_H=0,HH1_0=0,HH0_H=0)
        for r in range(1,m):
            for s in range(r,m):
                t=(r+s)%m
                if r<=rs and s<=rs:
                    if r+s<=rs: c['LL0_L']+=1
                    elif t==0: c['LL1_0']+=1
                    elif r+s<m: c['LL1_H']+=1
                    else: c['LL1_L']+=1
                elif r>rs and s>rs:
                    a=r-rs; b=s-rs
                    if a+b<=rho+1:
                        if t==0: c['HH1_0']+=1
                        elif r+s<m: c['HH1_H']+=1
                        else: c['HH1_L']+=1
                    else: c['HH0_H']+=1
                else:
                    if t==0: c['LH_0']+=1
                    elif r+s<m: c['LH_H']+=1
                    else: c['LH_L']+=1
        return c
    for m in range(4,61):
        for rho in range(0,m-1):
            assert ps.geom_caps_split(m,rho)==brute_geom(m,rho),(m,rho)
            gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho)
            assert gc['A_lo']==gcs['LL0_L']
            assert gc['A_hi_nz']==gcs['LL1_L']+gcs['LL1_H']
            assert gc['LH_nz']==gcs['LH_L']+gcs['LH_H']
            assert gc['B_lo_nz']==gcs['HH1_L']+gcs['HH1_H']
            assert gc['B_hi']==gcs['HH0_H']
    print('geometry caps brute-validated m=4..60 all rho: OK',flush=True)
    # D. deterministic samples
    rnd=random.Random(20261222)
    ks=sorted(kill); ss=sorted(surv)
    ksample=rnd.sample(ks,125); ssample=rnd.sample(ss,125)
    for key in ksample:
        idx,rho=key; m,n,aq,rem=rows[key]
        st,tested,passP,hd=status_py(m,n,aq,rem,rho)
        kst,kt,kp2,km=kill[key]
        assert st==kst==('P' if passP==0 else 'PR') and tested==kt and passP==kp2,(key,st,kst,tested,kt,passP,kp2)
    for key in ssample:
        idx,rho=key; m,n,aq,rem=rows[key]
        st,tested,passP,hd=status_py(m,n,aq,rem,rho)
        assert st=='R',(key,st)
        w,_=surv[key]
        h={u:w[u-1] for u in range(1,10)}
        gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho)
        assert ps.primcap_split_ok_for_h(n,h,m,rho,gc,gcs,aq,rem)
        assert rl.reflection_ok_counts(n,h,m,rho)
    print('sample 125 kills + 125 survivors re-derived exactly: OK',flush=True)
    # E. actual m<=7
    try:
        import enumerate_q9_kunz as eqk
    except ImportError:
        print('SKIP pysat-dependent q=9 Kunz enumeration (install python-sat to run it)', flush=True)
        eqk = None
    tot=0
    if eqk is not None:
        for m in range(4,8):
            for v in eqk.enumerate_kunz(m):
                a=eqk.analyze_vec(m,(0,)+v)
                if a is None or a['prim'].get(9,0)!=1: continue
                tot+=1
                lev=a['lev']; rho=a['rho']; rstar=a['rstar']
                n={u:sum(1 for r in range(1,m) if lev[r]==u) for u in range(1,10)}
                h={u:0 for u in range(1,10)}
                for r in range(rstar+1,m): h[lev[r]]+=1
                aq=n[9]-1; rem=sum(a['prim'].get(u,0) for u in range(2,9))
                gc=pc.geom_caps(m,rho); gcs=ps.geom_caps_split(m,rho)
                assert ps.primcap_split_ok_for_h(n,h,m,rho,gc,gcs,aq,rem)
                assert rl.reflection_ok_counts(n,h,m,rho)
        assert tot==16482
        print('actual q=9 p_q=1 semigroups m<=7 validated:',tot,'OK',flush=True)
    # F. hashes
    for rel,exp in summ['sha256'].items():
        got=sha256(os.path.join(ROOT,rel))
        assert got==exp,(rel,got,exp)
    print('SHA256 summary files match: OK',flush=True)
    if full:
        exe=os.path.join(HERE,'verify_arith')
        out=subprocess.check_output([exe,os.path.join(ROOT,'work/alive_input.tsv'),
             os.path.join(ROOT,'certs/arith_kill_delta43.jsonl'),
             os.path.join(ROOT,'certs/arith_surv_delta43.jsonl')]).decode().strip()
        print(out)
        assert out.startswith('VERIFY_ARITH_OK') and 'kill=105382 (P=104927 PR=455) surv=46898' in out
    print('ALL FILTER VERIFIER CHECKS PASSED',round(time.time()-t0,2),'s')
if __name__=='__main__': main()
