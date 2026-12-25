#!/usr/bin/env python3
"""Exact verifier for K=7 four-signature near-miss search p4=6..36.
p4=6..25 is the accepted m6 package (copied byte-identical); p4=26..36 is this
extension (2 workers on disjoint record indices, output in outputs/).
Exact integer arithmetic / SHA-256 only; no floating point in assertions."""
import hashlib, os, re, sys
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
def sha(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda:f.read(1<<20),b''): h.update(ch)
    return h.hexdigest()
PIN={
 'scripts/search_nearmiss_ext.cpp':'c13bd7269744a499454f8395226e83fb71789325855b25c00f23f504b3111044',
 'bin/search_nearmiss_ext':'60496f7e6a1720f2068bc17504f9cc9860a7383355cdff449340df2e112fb194',
 'data/k7_p4ge_ext_cases.txt':'ac9b8702e091e91b6699e475309cbb88c2a899a6e75074fd97a9e5457de37f4f',
 'data/k7_p4ge_cases_pmax40.txt':'9546ee5c1234288254d2491cb35e9908614be448bf3f98a4edb3f3064a1bcb06',
 'logs/search_p4ge2.stderr':'36e8e5804687825b231500d36528d0bdc509176299bf7018c15621c46cf10a8d',
 'logs/test_pruning.log':'19b749442430389a9bb027d62ec043352f26c2c14f1a0dca1638b58b589382e7',
}
for rel,h in PIN.items():
    fn=os.path.join(PKG,rel); assert sha(fn)==h, ('pin fail',rel)
# record file identities
recs=[(0,26,71,44,105,11),(1,25,71,52,105,3),(2,27,76,52,113,3),(2,27,77,48,114,7)]
rec_by_sig={r[:3]:r for r in recs}
for ln in open(os.path.join(PKG,'data','k7_p4ge_cases_pmax40.txt')):
    if not ln.strip(): continue
    a2,a3,a4,de,m0,rmax,pmax=map(int,ln.split())
    assert m0==8+a2+a3+a4 and de==224+12*a2+4*a3-4*a4 and rmax==55-de and pmax==40
PROG_RE=re.compile(r"\s*PROG \((\d+),(\d+),(\d+)\) p4=(\d+) rho=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)")
RES_RE=re.compile(r"RESULT \((\d+),(\d+),(\d+)\) def=(\d+) m0=(\d+) rmax=(\d+) p4lo=(\d+) p4hi=(\d+) cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)")
GRAND_RE=re.compile(r"GRAND cases=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+)")
rho_counts={(0,26,71):12,(1,25,71):4,(2,27,76):4,(2,27,77):8}
def check_p4(ps):
    sig_res={}; sig_prog={}; sig_rho={}
    for w in ('A','B'):
        of=os.path.join(PKG,'outputs',f'p4_{ps}_{w}.out'); ef=os.path.join(PKG,'outputs',f'p4_{ps}_{w}.err')
        rlines=0; gvals=None; worker_res={}
        for ln in open(of):
            if ln.startswith('RESULT'):
                m=RES_RE.match(ln); assert m, (of,ln)
                v=list(map(int,m.groups())); sig=tuple(v[:3]); de,m0,rmax,p4lo,p4hi,cases,nodes,leaves,found=v[3:]
                r=rec_by_sig.get(sig); assert r and de==r[3] and m0==r[4] and rmax==r[5]
                assert p4lo==ps and p4hi==ps and leaves==0 and found==0
                assert sig not in sig_res and sig not in worker_res
                worker_res[sig]=(cases,nodes); sig_res[sig]=(cases,nodes); rlines+=1
            elif ln.startswith('GRAND'):
                m=GRAND_RE.match(ln); assert m; gvals=tuple(map(int,m.groups()))
        assert rlines==2 and gvals is not None
        assert gvals==(sum(x[0] for x in worker_res.values()),sum(x[1] for x in worker_res.values()),0,0)
        for ln in open(ef):
            if ln.strip().startswith('PROG'):
                m=PROG_RE.match(ln); assert m, (ef,ln)
                v=list(map(int,m.groups())); sig=tuple(v[:3]); p4,rho,nodes,leaves,found=v[3:]
                assert p4==ps and leaves==0 and found==0 and sig in rec_by_sig
                assert 0<=rho<=rec_by_sig[sig][5]
                key=(sig,rho); assert key not in sig_prog
                sig_prog[key]=nodes; sig_rho.setdefault(sig,[]).append(rho)
    cases=nodes=0
    for sig in rec_by_sig:
        assert sig in sig_res
        rhos=sorted(sig_rho.get(sig,[])); assert rhos==list(range(rho_counts[sig]))
        assert sum(sig_prog[(sig,r)] for r in rhos)==sig_res[sig][1]
        assert sig_res[sig][0]==rho_counts[sig]
        cases+=sig_res[sig][0]; nodes+=sig_res[sig][1]
    assert cases==28
    return nodes
EXP_OLD=[13729645,14380185,15058543,15767768,16517738,17287161,18101894,18952774,19840506,20766964,
         21746220,22753588,23817013,24926917,26082483,27282718,28555763,29866120,31240834,32678331]
old_nodes=sum(check_p4(ps) for ps in range(6,26))
assert old_nodes==sum(EXP_OLD)==439353165, (old_nodes,sum(EXP_OLD))
EXP_NEW={26:34176613,27:35727303,28:37366593,29:39053918,30:40819670,31:42665000,32:44586028,33:46566482,34:48662534,35:50818981,36:53059329}
per={}
for ps in range(26,37):
    per[ps]=check_p4(ps)
    if ps in EXP_NEW: assert per[ps]==EXP_NEW[ps], (ps,per[ps])
new_nodes=sum(per.values()); total=old_nodes+new_nodes
print('K7_EXT old_p4_6_25_nodes=%d new_nodes=%d per_p4=%s'%(old_nodes,new_nodes,per))
print('K7_P4_EXT_6_36_WALL p4=6..36 complete cases=%d nodes=%d leaves=0 found=0; residual p4>=37 open/unbounded; not all-p4 exclusion'%(31*28,total))
print('K7_P4_EXT_6_36_VERIFY_PASSED')
