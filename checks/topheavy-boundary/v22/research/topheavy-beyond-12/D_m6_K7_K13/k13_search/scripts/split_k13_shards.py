#!/usr/bin/env python3
"""Deterministically split K=13 cases/allowed tuples into idx%N shards.
Exact integer checks; writes per-shard allowed files and expected counts."""
import argparse,hashlib,os,sys
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
K13=os.path.abspath(os.path.join(PKG,'..','k13','data'))
def sha(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda:f.read(1<<20),b''): h.update(ch)
    return h.hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('kind',choices=['forced','nonforced'])
    ap.add_argument('--num-shards',type=int,default=64)
    ap.add_argument('--outdir',default=None)
    args=ap.parse_args()
    kind=args.kind; N=args.num_shards
    data=os.path.join(PKG,'data')
    cf=os.path.join(data,f'k13_{kind}_cases_search.txt')
    if kind=='forced':
        af=os.path.join(K13,'k13_allowed_full.txt')
    else:
        af=os.path.join(K13,'k13_nonforced_allowed_reduced.txt')
    outdir=args.outdir or os.path.join(PKG,'work',f'allow_shards_{kind}_{N}')
    os.makedirs(outdir,exist_ok=True)
    cases=[]; key2sh={}; exp_lines=[0]*N; exp_cases=[0]*N; nal={}
    with open(cf) as f:
        for idx,ln in enumerate(f):
            p=ln.split()
            if not p: continue
            assert len(p)==9 and p[0]==kind, ln
            a2,a3,a4,de,rho,p4,dmax,na=map(int,p[1:])
            key=(a2,a3,a4,rho,p4); assert key not in key2sh
            key2sh[key]=idx%N; exp_lines[idx%N]+=na; exp_cases[idx%N]+=1
            cases.append((key,dmax,na))
    assert sum(exp_cases)==len(cases)
    files=[open(os.path.join(outdir,f'allow_{i:02d}.txt'),'w') for i in range(N)]
    cnt=[0]*N; seen=set(); prev=None
    try:
        with open(af) as f:
            for ln in f:
                p=ln.split()
                if not p: continue
                assert len(p)==9 and p[5]==kind, ln
                a2,a3,a4,rho,p4,U,V,W=map(int,[p[0],p[1],p[2],p[3],p[4],p[6],p[7],p[8]])
                key=(a2,a3,a4,rho,p4)
                i=key2sh.get(key)
                assert i is not None, ('allowed key not in cases',key)
                files[i].write(ln); cnt[i]+=1
    finally:
        for f in files: f.close()
    for i in range(N):
        assert cnt[i]==exp_lines[i], (i,cnt[i],exp_lines[i])
    with open(os.path.join(data,f'k13_{kind}_shard_expected_{N}.txt'),'w') as f:
        for i in range(N): f.write(f'{i} {exp_cases[i]} {exp_lines[i]}\n')
    print(f'SPLIT_{kind.upper()} N={N} cases={len(cases)} allowed_total={sum(cnt)} exp_cases={exp_cases[:4]}... exp_lines={exp_lines[:4]}...')
    print('allowed_sha',sha(af))
    print('cases_sha',sha(cf))
if __name__=='__main__': sys.exit(main())
