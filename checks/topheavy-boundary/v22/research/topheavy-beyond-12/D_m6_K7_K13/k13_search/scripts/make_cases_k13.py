#!/usr/bin/env python3
"""Build search-ready canonical K=13 forced/nonforced case files from local K13 stream data.
Exact integer arithmetic only; streaming verification of allowed tuple groups.
Inputs (local to this member package):
  ../k13/data/k13_cases_full.txt          (forced rows, 8 fields)
  ../k13/data/k13_allowed_full.txt        (forced allowed lines, 9 fields)
  ../k13/data/k13_nonforced_cases_reduced.txt
  ../k13/data/k13_nonforced_allowed_reduced.txt
Outputs:
  data/k13_forced_cases_search.txt        (forced a2 a3 a4 def rho p4 dmax nallow)
  data/k13_nonforced_cases_search.txt     (nonforced ... dmax nallow)
"""
import hashlib, os, sys
HERE=os.path.dirname(os.path.abspath(__file__))
PKG=os.path.abspath(os.path.join(HERE,'..'))
K13=os.path.abspath(os.path.join(PKG,'..','k13','data'))
DATA=os.path.join(PKG,'data')
K=13; k=K+1
MAXA=K*(K+1)//2
R=3*k*(k-1)+ k*(k-1)*(k-2)//6
assert (MAXA,R)==(91,910)

def sha(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda:f.read(1<<20),b''): h.update(ch)
    return h.hexdigest()

def build_forced():
    rows=[]; keys=set(); sigs=set(); nal={}
    with open(os.path.join(K13,'k13_cases_full.txt')) as f:
        for ln in f:
            p=ln.split()
            if not p: continue
            assert len(p)==8 and p[0]=='forced', ln
            a2,a3,a4,de,rho,p4,na=map(int,p[1:])
            assert de==R+(2*K-2)*a2+(K-3)*a3-4*a4
            key=(a2,a3,a4,de,rho,p4); assert key not in keys
            keys.add(key); sigs.add((a2,a3,a4)); nal[(a2,a3,a4,rho,p4)]=na
            rows.append((a2,a3,a4,de,rho,p4,0,na))
    cnt={}; ming={}; prev=None; prevkey=None; nlines=0
    with open(os.path.join(K13,'k13_allowed_full.txt')) as f:
        for ln in f:
            p=ln.split()
            if not p: continue
            assert len(p)==9 and p[5]=='forced', ln
            a2,a3,a4,rho,p4,U,V,W=map(int,[p[0],p[1],p[2],p[3],p[4],p[6],p[7],p[8]])
            g=U+a2; assert g==MAXA and V>=0 and W>=0, ln
            kk=(a2,a3,a4,rho,p4)
            t=(U,V,W)
            if kk==prevkey: assert t>prev, (ln,prev,t)
            else:
                assert kk not in cnt, ('dup group',kk)
                cnt[kk]=0; ming[kk]=g; prevkey=kk
            prev=t; cnt[kk]+=1; nlines+=1
    assert len(cnt)==len(nal)==len(rows), (len(cnt),len(nal),len(rows))
    for (a2,a3,a4,de,rho,p4,_,na),key in zip(rows,keys):
        pass
    for key,na in nal.items():
        assert cnt.get(key)==na, (key,na,cnt.get(key))
        assert ming[key]==MAXA
    out=os.path.join(DATA,'k13_forced_cases_search.txt')
    with open(out,'w') as f:
        for r in rows:
            f.write('forced %d %d %d %d %d %d %d %d\n'%r)
    print('FORCED rows=%d keys=%d sigs=%d allowed_lines=%d groups=%d'%(len(rows),len(keys),len(sigs),nlines,len(cnt)))
    print('forced_cases_sha256',sha(out))
    return len(rows),len(sigs),nlines

def build_nonforced():
    rows=[]; keys={}; sigs=set(); p4c={}
    with open(os.path.join(K13,'k13_nonforced_cases_reduced.txt')) as f:
        for ln in f:
            p=ln.split()
            if not p: continue
            assert len(p)==8 and p[0]=='nonforced', ln
            a2,a3,a4,de,rho,p4,na=map(int,p[1:])
            assert de==R+(2*K-2)*a2+(K-3)*a3-4*a4
            key=(a2,a3,a4,de,rho,p4); assert key not in keys
            keys[key]=[na,None]; sigs.add((a2,a3,a4)); p4c[p4]=p4c.get(p4,0)+1
            rows.append((a2,a3,a4,de,rho,p4,na))
    cnt={}; ming={}; prev=None; prevkey=None; nlines=0; maxgrp=0
    af=os.path.join(K13,'k13_nonforced_allowed_reduced.txt')
    with open(af) as f:
        for ln in f:
            p=ln.split()
            if not p: continue
            assert len(p)==9 and p[5]=='nonforced', ln
            a2,a3,a4,rho,p4,U,V,W=map(int,[p[0],p[1],p[2],p[3],p[4],p[6],p[7],p[8]])
            g=U+a2; assert a2<=g<=MAXA and V>=0 and W>=0, ln
            kk=(a2,a3,a4,rho,p4); t=(U,V,W)
            if kk==prevkey: assert t>prev, (ln,prev,t)
            else:
                assert kk not in cnt, ('dup group',kk)
                cnt[kk]=0; ming[kk]=g; prevkey=kk
            prev=t; cnt[kk]+=1; nlines+=1
    assert len(cnt)==len(keys)==len(rows), (len(cnt),len(keys),len(rows))
    outrows=[]
    for a2,a3,a4,de,rho,p4,na in rows:
        kk=(a2,a3,a4,rho,p4)
        assert cnt.get(kk)==na, (kk,na,cnt.get(kk))
        dmax=MAXA-ming[kk]; assert dmax>=0
        if na>maxgrp: maxgrp=na
        outrows.append((a2,a3,a4,de,rho,p4,dmax,na))
    out=os.path.join(DATA,'k13_nonforced_cases_search.txt')
    with open(out,'w') as f:
        for r in outrows:
            f.write('nonforced %d %d %d %d %d %d %d %d\n'%r)
    print('NONFORCED rows=%d sigs=%d allowed_lines=%d groups=%d max_group=%d p4=%s'%(len(rows),len(sigs),nlines,len(cnt),maxgrp,p4c))
    print('nonforced_cases_sha256',sha(out))
    print('nonforced_allowed_sha256',sha(af))
    return len(rows),len(sigs),nlines

if __name__=='__main__':
    os.makedirs(DATA,exist_ok=True)
    print('forced_allowed_sha256',sha(os.path.join(K13,'k13_allowed_full.txt')))
    build_forced()
    build_nonforced()
    print('MAKE_K13_CASES_OK')
