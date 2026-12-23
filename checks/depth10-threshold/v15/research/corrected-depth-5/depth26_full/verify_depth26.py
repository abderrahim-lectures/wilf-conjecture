#!/usr/bin/env python3
"""Coordinator exact verifier for the full depth-26 residual+boundary package.

Checks:
  * residual certs: 2916 profiles from cap table q=26, each either one free
    dual or the full 400 Farey-cell list, exact via verify_certs.py;
  * boundary certs: 49 support-{1,2} boundary profiles (n=25,26), 4 coarse
    cells each, exact via verify_certs.py;
  * exact containment of the 4 coarse cells over all 400 fine cells of
    order 26 (tmin/tmax/objective relaxation);
  * exact SHA-256, counts, min lower bounds, no missing/extra/duplicate.
"""
import os, sys, json, gzip, hashlib, time
from fractions import Fraction as F
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_certs as V

TABLE=os.path.join(HERE,'..','..','..','.ultramath/smxxp7k8a/m6/out/cap_table.json')

def comps_fixed(total,length,p1min=True):
    if length==1:
        yield (total,); return
    if not p1min:
        for v in range(total+1):
            for tail in comps_fixed(total-v,length-1,False):
                yield (v,)+tail
        return
    for p1 in range(1,total+1):
        for rest in comps_fixed(total-p1,length-1,False):
            yield (p1,)+rest

def exp_profiles(q, table_path):
    T=json.load(open(table_path)); out=set()
    for n in range(3,q-1):
        ent=T.get(str(q),{}).get(str(n))
        if not ent or not ent.get('Jmin'): continue
        J=ent['Jmin']
        if J<=2: continue
        L=J-1
        for c in comps_fixed(n,L,True):
            if c[0]==n: continue
            out.add(tuple(c)+(0,)*(q-2-L))
    return out

def boundary_profiles(q):
    out=set()
    for n in (q-1,q):
        for p2 in range(1,n):
            out.add((n-p2,p2)+(0,)*(q-4))
    return out

COARSE=[('0','0',0),('0','1/2',1),('1/2','1/2',0),('1/2','1',1)]

def check_coarse(q):
    def floor(x): return x.numerator//x.denominator
    def ceil(x): return -((-x.numerator)//x.denominator)
    def tmin(c1,lam,mu): return floor(c1*lam) if c1>=0 else floor(c1*mu)
    def tmax_add(r,lam): return ceil(F(r)-F(r-1)*lam)-1
    def extra_of(lam,op): return (F(1) if lam==0 else F(1,lam.denominator)) if op else F(0)
    def coarse_of(lam,mu,op):
        if not op and lam==0: return (F(0),F(0),False)
        if not op and lam==F(1,2): return (F(1,2),F(1,2),False)
        if lam>=F(1,2): return (F(1,2),F(1),True)
        return (F(0),F(1,2),True)
    nfine=0
    for fl,fm,fo in V.cell_list(q):
        cl,cm,co=coarse_of(fl,fm,fo)
        if fl==fm and not fo:
            assert cl<=fl<=cm
            if co: assert cl<fl<cm
        else:
            assert cl<=fl and fm<=cm
            if cl==F(1,2): assert fl>=F(1,2)
            else: assert fm<=F(1,2)
        for r in range(2,q+1):
            for c1 in range(1-r,2):
                assert tmin(c1,cl,cm)<=tmin(c1,fl,fm), (q,r,c1,fl,fm)
                assert tmax_add(r,cl)>=tmax_add(r,fl), (q,r,fl,fm)
        for n in (q-1,q):
            assert cl*n+extra_of(cl,co) <= fl*n+extra_of(fl,fo), (q,n,fl,fm)
        nfine+=1
    return nfine

def sha256(path):
    h=hashlib.sha256(); f=open(path,'rb')
    for chunk in iter(lambda:f.read(1<<20), b''): h.update(chunk)
    return h.hexdigest()

def main():
    q=26; t0=time.time()
    resfn=os.path.join(HERE,'certs/q26_residual.jsonl.gz')
    bdfn=os.path.join(HERE,'certs/q26_boundary_fast.jsonl')
    exp=exp_profiles(q,TABLE); bexp=boundary_profiles(q)
    assert len(exp)==2916 and len(bexp)==49, (len(exp),len(bexp))
    # residual records
    byp={}; minLB=None; nrec=0
    with gzip.open(resfn,'rt') as f:
        for line in f:
            if not line.strip(): continue
            rec=json.loads(line); nrec+=1
            assert rec['q']==q
            p=tuple(rec['p'])
            if rec['mode']=='free':
                lb=V.check_free(rec,q); key=None
            else:
                assert rec['mode']=='cell'
                lb=V.check_cell(rec,q); key=(rec['lam'],rec['mu'],rec['op'])
            byp.setdefault(p,[]).append((rec['mode'],key,lb))
            if minLB is None or lb<minLB: minLB=lb
    missing=exp-set(byp); extra=set(byp)-exp
    cellkeys=set((str(a),str(b),int(o)) for a,b,o in V.cell_list(q))
    badcov=[]; modes={'free':0,'cell':0}
    for p,lst in byp.items():
        ms=[x[0] for x in lst]
        if ms==['free']: modes['free']+=1
        else:
            keys=[x[1] for x in lst]
            if 'free' in ms or len(keys)!=len(set(keys)) or set(keys)!=cellkeys:
                badcov.append(p)
            else: modes['cell']+=1
    assert not missing and not extra and not badcov, (len(missing),len(extra),badcov[:3])
    # boundary records
    bseen=set(); bmin=None; bnrec=0
    with open(bdfn) as f:
        for line in f:
            if not line.strip(): continue
            rec=json.loads(line); bnrec+=1
            p=tuple(rec['p']); n=sum(p)
            assert rec['q']==q and rec['n']==n and rec['mode']=='cell'
            k=(p,(rec['lam'],rec['mu'],rec['op']))
            assert k not in bseen
            bseen.add(k)
            lb=V.check_cell(rec,q)
            if bmin is None or lb<bmin: bmin=lb
    exp_pairs=set((p,k) for p in bexp for k in COARSE)
    assert bseen==exp_pairs, (len(exp_pairs-bseen),len(bseen-exp_pairs))
    nfine=check_coarse(q)
    print('residual records=%d profiles=%d expected=%d modes=%s missing=%d extra=%d badcov=%d minLB=%s'%(nrec,len(byp),len(exp),modes,len(missing),len(extra),len(badcov),minLB))
    print('boundary records=%d pairs=%d profiles=%d cells=4 minLB=%s coarse_fine_cells=%d'%(bnrec,len(bseen),len({p for p,_ in bseen}),bmin,nfine))
    print('total profiles=%d (residual %d + boundary %d)'%(len(byp)+len(bexp),len(byp),len(bexp)))
    print('SHA256',sha256(resfn),resfn)
    print('SHA256',sha256(bdfn),bdfn)
    print('DEPTH 26 FULL EXACT VERIFICATION PASSED elbow=%.1fs'%(time.time()-t0))

if __name__=='__main__':
    main()
