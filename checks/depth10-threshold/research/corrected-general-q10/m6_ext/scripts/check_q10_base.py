#!/usr/bin/env python3
"""Independent exact checker for q=10 base-relaxation certificates
(W_0(S) >= B_10(n), p_9=0). Rebuilds the model from the definitions in
results/general-profiles.md Lemma 1.1/1.2 and results/depth9-all-profiles.md 2.1.
No floating point.
"""
import sys, os, json, gzip, time
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement
from multiprocessing import Pool

Q=10
def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Kfun(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def BPs(q): return sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
def cell_list(q):
    bps=BPs(q); out=[]
    for i in range(len(bps)-1):
        a,b=bps[i],bps[i+1]; out.append((a,a,False)); out.append((a,b,True))
    return out

def all_profiles(n,q):
    # p_1+...+p_{q-2}=n, p_1>=1
    def rec(level,rem):
        if level==q-2:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1,rem-v): yield (v,)+tail
    for p1 in range(1,n+1):
        for rest in rec(2,n-p1): yield (p1,)+rest

def profile_cache(p,q):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q-1))
    b={1:p[0]-1}
    for j in range(2,q-1): b[j]=p[j-1]
    b={j:v for j,v in b.items() if v>0}
    supports=sorted(b)
    types=[]
    for r in range(2,q+1):
        Smax=q+r-1
        def rec(idx,rem,S,cnt):
            if rem==0:
                n1=cnt.get(1,0); c1=n1-r+1; cap=1
                for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
                types.append((r,tuple(sorted(cnt.items())),cap,S,c1))
                return
            if idx>=len(supports): return
            if S+rem*supports[idx]>Smax: return
            u=supports[idx]
            for k in range(rem+1):
                S2=S+u*k
                if k>0: cnt[u]=cnt.get(u,0)+k
                if S2+(rem-k)*(supports[idx+1] if idx+1<len(supports) else 1)<=Smax:
                    rec(idx+1,rem-k,S2,cnt)
                if k>0:
                    if cnt[u]==k: del cnt[u]
                    else: cnt[u]-=k
        rec(0,r,0,{})
    h1={}
    pfull={j:p[j-1] for j in range(1,q-1)}
    for w in range(1,q+1):
        h1[w]=sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
    return dict(n=n,Lp=Lp,b=b,types=types,h1=h1)

def build_model(p,lam,mu,is_open,cache,q=Q):
    n=cache['n']; Lp=cache['Lp']; b=cache['b']
    types=[]
    for (r,cnt,cap,S,c1) in cache['types']:
        if c1>=0: tmin=S+ffloor(F(c1)*lam)
        else: tmin=S+ffloor(F(c1)*mu)
        tmax=S+fceil(F(r)-F(r-1)*lam)-1
        lo=max(r,tmin,2); hi=min(q,tmax)
        if lo<=hi: types.append((r,cnt,cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    extra=(F(1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
    const=F(Kfun(q,n))-n*Lp+lam*n+extra
    c=[F(n*(q-j)-q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    Hcache={}
    for w in range(1,q+1):
        for r in range(2,q+1):
            Hcache[(r,w)]={i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(q,r+w-1)}
    for w in range(1,q+1):
        H1=cache['h1'][w]
        for r in range(2,q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    return dict(const=const,c=c,rows=rows,N=N)

def verify_record(rec,cache,q=Q):
    p=tuple(rec['p']); lam=F(rec['lam']); mu=F(rec['mu']); op=bool(rec['op'])
    model=build_model(p,lam,mu,op,cache,q)
    N=model['N']; M=len(model['rows'])
    acc={}; dobj=F(0); seen=set()
    for item in rec['y']:
        ri,num,den=item
        if ri in seen: raise AssertionError(('dup',ri))
        if not (0<=ri<M): raise AssertionError(('row range',ri,M))
        seen.add(ri)
        yi=F(num,den)
        if yi>0: raise AssertionError(('pos dual',ri,yi))
        d,ub=model['rows'][ri]; dobj+=yi*ub
        for k,a in d.items(): acc[k]=acc.get(k,F(0))+yi*a
    for k in range(N):
        if acc.get(k,F(0))>model['c'][k]:
            raise AssertionError(('infeasible',k,acc.get(k,F(0)),model['c'][k]))
    lb=model['const']+dobj
    # stored lb optional; verify consistency if present
    if 'lb' in rec:
        sl=F(rec['lb'][0],rec['lb'][1])
        if sl!=lb: raise AssertionError(('lb mismatch',sl,lb))
    n=sum(p); lbB=lb+Phi(q,n)-Bfun(q,n)
    if not (lbB>F(-1)): raise AssertionError(('bound fail',p,str(lam),str(mu),op,lbB))
    return p,str(lam),str(mu),op,lb,lbB

def work_chunk(args):
    items=args
    out_bad=[]; seen=[]; minB=None; minPhi=None
    for p,rs in items:
        cache=profile_cache(p,Q)
        for rec in rs:
            try:
                pp,ls,ms,op,lb,lbB=verify_record(rec,cache,Q)
            except Exception as e:
                out_bad.append((p,str(e))); continue
            key=(pp,ls,ms,op)
            seen.append((key,lb,lbB))
            if minB is None or lbB<minB[0]: minB=(lbB,key)
            if minPhi is None or lb<minPhi[0]: minPhi=(lb,key)
    return out_bad,seen,minB,minPhi

def check_file(args):
    fn,nlo,nhi,base,ncpu=args
    byp={}
    with gzip.open(fn,'rt') as f:
        for line in f:
            if not line.strip(): continue
            r=json.loads(line); byp.setdefault(tuple(r['p']),[]).append(r)
    # remove concentrated (covered by band theorem)
    byp={p:rs for p,rs in byp.items() if any(x!=0 for x in p[1:])}
    items=list(byp.items())
    # chunks of ~20 profiles
    chunks=[items[i:i+20] for i in range(0,len(items),20)]
    seen={}; minB=None; minPhi=None; bad=0
    with Pool(ncpu) as pool:
        for out_bad,ss,mB,mP in pool.imap_unordered(work_chunk,chunks):
            bad+=len(out_bad)
            for b in out_bad[:5]: print('BAD',fn,b,flush=True)
            for key,lb,lbB in ss:
                if key in seen: raise AssertionError(('duplicate',key))
                seen[key]=1
                if minB is None or lbB<minB[0]: minB=(lbB,key)
                if minPhi is None or lb<minPhi[0]: minPhi=(lb,key)
    expected=set(); cells=cell_list(Q)
    for n in range(nlo,nhi+1):
        for p in all_profiles(n,Q):
            if all(x==0 for x in p[1:]): continue
            for lam,mu,op in cells:
                expected.add((tuple(p),str(lam),str(mu),op))
    missing=expected-set(seen); extra=set(seen)-expected
    if extra:
        print(fn,'COVERAGE EXTRA FAIL','extra',len(extra),'seen',len(seen),'expected',len(expected))
        bad+=len(extra)
    if missing and not ('_p' in os.path.basename(fn)):
        print(fn,'COVERAGE MISSING FAIL','missing',len(missing),'extra',len(extra),'seen',len(seen),'expected',len(expected))
        bad+=len(missing)
    # split files (p0/p1/p2/p3) only cover part of the n slice
    split=('_p' in (base or ''))
    return fn,len(seen),bad,minB,minPhi,split

def main():
    files=sys.argv[1:]
    tasks=[]
    for fn in files:
        base=os.path.basename(fn)
        import re
        if base=='base_n5_6.jsonl.gz': nlo,nhi=5,6
        elif base=='base_n3_4.jsonl.gz': nlo,nhi=3,4
        else:
            m=re.match(r'base_n(\d+)',base)
            nlo=nhi=int(m.group(1))
        # record files are split by p_8; partial files cover all profiles of one n split by p8 sign
        # coverage check handled separately if split=True
        tasks.append((fn,nlo,nhi,base,4 if len(files)==1 else max(1,4//len(files))))
    for t in tasks:
        res=check_file(t)
        fn,cnt,bad,mB,mP,split=res
        print('FILE',fn,'cases',cnt,'bad',bad,'min lb_B',mB,'min lb_phi',mP,('(split file: partial coverage expected)' if split else ''),flush=True)
    print('CHECK DONE')
if __name__=='__main__': main()
