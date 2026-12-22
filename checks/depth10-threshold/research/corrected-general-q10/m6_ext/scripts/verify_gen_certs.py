#!/usr/bin/env python3
"""Exact verifier for general-q base certificates produced by gen_q_certs.py."""
import sys, os, json, gzip, time
from math import comb
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import model_all as M
from gen_q_certs import verify_dual, profiles_p0, Bfun, Phifun, profiles_p0

def work(args):
    q, chunk = args
    bad=[]; seen=[]; mnB=None; mnPhi=None
    for p, rs in chunk:
        p=tuple(p)
        for rec in rs:
            lam=F(rec['lam']); mu=F(rec['mu']); op=bool(rec['op'])
            model=M.build_all(p,lam,mu,op,q)
            try:
                lb=verify_dual(model, rec['y'], F(-10**18))
            except Exception as e:
                bad.append((p,str(lam),str(mu),op,str(e))); continue
            if 'lb' in rec:
                sl=F(rec['lb'][0],rec['lb'][1])
                if sl!=lb: bad.append((p,'lb mismatch',str(sl),str(lb))); continue
            n=sum(p); lbB=lb+Phifun(q,n)-Bfun(q,n)
            if not (lbB>F(-1)): bad.append((p,str(lam),str(mu),op,'lbB',str(lbB))); continue
            seen.append(((p,str(lam),str(mu),op),lb,lbB))
            if mnB is None or lbB<mnB[0]: mnB=(lbB,(p,str(lam),str(mu),op))
            if mnPhi is None or lb<mnPhi[0]: mnPhi=(lb,(p,str(lam),str(mu),op))
    return bad,seen,mnB,mnPhi

def main():
    q=int(sys.argv[1]); nlo=int(sys.argv[2]); nhi=int(sys.argv[3]); files=sys.argv[4:]
    recs=[]
    for fn in files:
        op=gzip.open if fn.endswith('.gz') else open
        with op(fn,'rt') as f:
            for line in f:
                if line.strip(): recs.append(json.loads(line))
    byp={}
    for r in recs: byp.setdefault(tuple(r['p']),[]).append(r)
    items=list(byp.items())
    chunks=[items[i:i+20] for i in range(0,len(items),20)]
    seen={}; bad=0; mnB=None; mnPhi=None
    with Pool(4) as pool:
        for bd,ss,mB,mP in pool.imap_unordered(work,[(q,c) for c in chunks]):
            bad+=len(bd)
            for b in bd[:5]: print('BAD',b,flush=True)
            for key,lb,lbB in ss:
                if key in seen: print('DUP',key); bad+=1
                seen[key]=1
                if mnB is None or lbB<mnB[0]: mnB=(lbB,key)
                if mnPhi is None or lb<mnPhi[0]: mnPhi=(lb,key)
    expected=set(); cells=M.cell_list(q)
    for n in range(nlo,nhi+1):
        for p in profiles_p0(n,q):
            if all(x==0 for x in p[1:-1]): continue
            for lam,mu,op in cells:
                expected.add((tuple(p),str(lam),str(mu),op))
    missing=expected-set(seen); extra=set(seen)-expected
    print(f'q={q} n={nlo}..{nhi} cases={len(seen)} expected={len(expected)} bad={bad} missing={len(missing)} extra={len(extra)}')
    print('min lb_B',mnB)
    print('min lb_phi',mnPhi)
    if bad or missing or extra: raise SystemExit(1)
    print('EXACT VERIFICATION PASSED')
if __name__=='__main__': main()
