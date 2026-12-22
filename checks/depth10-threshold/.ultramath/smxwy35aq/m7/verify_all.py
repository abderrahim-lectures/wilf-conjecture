#!/usr/bin/env python3
"""Independent exact verifier for the q=11,12 residual certificates.

Reconstructs the aggregated base relaxation from the definitions using
exact integers / fractions.Fraction (no code shared with the generator).
Checks:
  * all profiles p=(p_1,...,p_{q-1}) with p_{q-1}=0, p_1>=1, p_1+...+p_{q-2}=n,
    7<=n<=q (concentrated profiles are excluded and covered by Theorem 1.1);
  * for every non-certified profile the exact integer capacity bound
        D(p)=K_q(n)-n L_p+(n-q)U_{q-1}-q U_q >= B_q(n)-Phi_q(n) = -shift;
  * every remaining profile carries either one cell-free exact rational dual
    or exact rational duals for every Farey cell (denominators <= q-1);
  * dual feasibility y<=0, A^T y<=c, and exact lower bound > -1-shift;
  * exact partition/coverage and exact margins.

Usage: python3 verify_all.py [--procs 4]
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from math import comb, gcd
from multiprocessing import Pool

HERE=os.path.dirname(os.path.abspath(__file__))

def Phi(q,n): return n*n - comb(n+q-2,q-1)
def Bval(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Kval(q,n): return n*(n-1)*(q-1) + comb(n+q-2,q-1) - n*n
def shift(q,n): return Phi(q,n)-Bval(q,n)

def floor_frac(x): return x.numerator // x.denominator

def multiset_count(b,k):
    if k==0: return 1
    if b<=0: return 0
    return comb(b+k-1,k)

def cap_table(q,b):
    dp={(0,0):1}
    maxS=3*q+2
    for u,bv in sorted(b.items()):
        if u<2 or bv<=0: continue
        nd={}
        for (k,S),val in dp.items():
            for nn in range(0,q-k+1):
                S2=S+u*nn
                if S2>maxS: break
                key=(k+nn,S2)
                nd[key]=nd.get(key,0)+val*comb(bv+nn-1,nn)
        dp=nd
    byk=[[] for _ in range(q+1)]
    for (k,S2),val in dp.items():
        if k<=q: byk[k].append((S2,val))
    for k in range(q+1): byk[k].sort()
    return byk

def profile_parts(p,q):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b1=p[0]-1
    b={j:p[j-1] for j in range(2,q) if p[j-1]>0}
    return n,Lp,b1,b

def free_caps(q,p):
    n,Lp,b1,b=profile_parts(p,q)
    byk=cap_table(q,b)
    Uqm1=0; Uq=0
    for k in range(0,q+1):
        ent=byk[k]
        if not ent: continue
        for n1 in range(0,q+1-k):
            w1=multiset_count(b1,n1)
            if w1==0: continue
            r=k+n1
            if r<2 or r>q: continue
            c1=n1+1-r
            mn=min(0,c1)
            for S2,c2 in ent:
                cap=w1*c2
                S=S2+n1
                lo=max(r,S+mn,2)
                hi=min(q,S+r-1)
                if lo<=hi:
                    if lo<=q-1<=hi: Uqm1+=cap
                    if lo<=q<=hi: Uq+=cap
    return Uqm1,Uq,Lp

def cell_list(q):
    pts=sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
    out=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        out.append((a,a,False)); out.append((a,b,True))
    return out

def build_indep(p,q,free,lam=None,mu=None,is_open=False):
    p=tuple(p)
    n,Lp,b1,b=profile_parts(p,q)
    byk=cap_table(q,b)
    groups={}
    for k in range(0,q+1):
        ent=byk[k]
        if not ent: continue
        for n1 in range(0,q+1-k):
            w1=multiset_count(b1,n1)
            if w1==0: continue
            r=k+n1
            if r<2 or r>q: continue
            c1=n1+1-r
            for S2,c2 in ent:
                cap=w1*c2
                S=S2+n1
                if free:
                    lo=max(r,S+min(0,c1),2)
                    hi=min(q,S+r-1)
                else:
                    if c1>=0: tmin=S+floor_frac(F(c1)*lam)
                    else: tmin=S+floor_frac(F(c1)*mu)
                    tmax=S+r-1-floor_frac(F(r-1)*lam)
                    lo=max(r,tmin,2); hi=min(q,tmax)
                if lo<=hi:
                    key=(r,lo,hi)
                    groups[key]=groups.get(key,0)+cap
    keys=sorted(groups)
    vars_=[]; vpos={}
    for key in keys:
        r,lo,hi=key
        for j in range(lo,hi+1):
            vpos[(r,lo,hi,j)]=len(vars_)
            vars_.append((r,lo,hi,j))
    N=len(vars_)
    if free:
        const=F(Kval(q,n))-n*Lp
        coeff=[F(n*(q-j)-q) for (r,lo,hi,j) in vars_]
    else:
        extra=(F(1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
        const=F(Kval(q,n))-n*Lp+lam*n+extra
        coeff=[F(n*(q-j)-q)+lam for (r,lo,hi,j) in vars_]
    rows={}
    for key in keys:
        r,lo,hi=key
        d={vpos[(r,lo,hi,j)]:1 for j in range(lo,hi+1)}
        rows[f"C:{r}:{lo}:{hi}"]=(d,F(groups[key]))
    for r in range(2,q+1):
        d={i:1 for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r}
        if d: rows[f"D:{r}"]=(d,F(comb(n+r-2,r)))
    pfull={j:p[j-1] for j in range(1,q)}
    for w in range(1,q+1):
        H1=sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
        for r in range(2,q+1):
            cur=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r and j<=r+w-1]
            if r==2:
                if cur: rows[f"M2:{w}"]=({i:2 for i in cur},F((H1+1)*H1))
            else:
                prev=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r-1 and j<=r-1+w-1]
                e={}
                for i in cur: e[i]=e.get(i,0)+r
                for i in prev: e[i]=e.get(i,0)-(H1+r-1)
                e={i:v for i,v in e.items() if v!=0}
                if e: rows[f"M:{r}:{w}"]=(e,F(0))
    return dict(const=const,c=coeff,rows=rows,N=N,vars=vars_)

def verify_dual_indep(model,y,target):
    rows=model['rows']; N=model['N']
    acc={}; dobj=F(0); seen=set()
    for item in y:
        if len(item)!=3: raise AssertionError(('item',item))
        label,num,den=item
        if label in seen: raise AssertionError(('dup label',label))
        seen.add(label)
        if label not in rows: raise AssertionError(('unknown row',label))
        yi=F(num,den)
        if yi>0: raise AssertionError(('positive dual',label,yi))
        d,ub=rows[label]
        dobj+=yi*ub
        for k,a in d.items():
            nv=acc.get(k,F(0))+yi*a
            if nv: acc[k]=nv
            elif k in acc: del acc[k]
    c=model['c']
    for k in range(N):
        if acc.get(k,F(0))>c[k]:
            raise AssertionError(('dual infeasible',k,acc.get(k,F(0)),c[k]))
    return model['const']+dobj

def profiles_for(q,nlo,nhi):
    def rec(level,rem):
        if level==q-2:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1,rem-v): yield (v,)+tail
    for n in range(nlo,nhi+1):
        for p1 in range(1,n+1):
            for rest in rec(2,n-p1):
                yield (p1,)+rest+(0,)

def worker(args):
    q,chunk=args
    need=[]; nconc=0; nan=0; min_slack=None; bad=[]
    for p in chunk:
        n=sum(p)
        if all(x==0 for x in p[1:-1]):
            nconc+=1; continue
        Uqm1,Uq,Lp=free_caps(q,p)
        D=Kval(q,n)-n*Lp+(n-q)*Uqm1-q*Uq
        sh=shift(q,n)
        if D>=-sh:
            nan+=1
            sl=D+sh
            if min_slack is None or sl<min_slack: min_slack=sl
        else:
            need.append(p)
    return need,nconc,nan,min_slack,bad

def enumerate_chunks(q,nlo,nhi,chunksize=100):
    buf=[]
    for p in profiles_for(q,nlo,nhi):
        buf.append(p)
        if len(buf)==chunksize:
            yield (q,buf); buf=[]
    if buf: yield (q,buf)

def verify_analytic(q,procs):
    t0=time.time()
    need=set(); nconc=0; nan=0; min_slack=None
    with Pool(procs) as pool:
        for nd,nc,na,ms,bad in pool.imap_unordered(worker,enumerate_chunks(q,7,q),chunksize=1):
            need.update(nd); nconc+=nc; nan+=na
            if ms is not None and (min_slack is None or ms<min_slack): min_slack=ms
            if bad: raise AssertionError(bad[:3])
    print(f'q={q} analytic sweep: concentrated={nconc} analytic={nan} need_cert={len(need)} min_slack={min_slack} time={time.time()-t0:.1f}s',flush=True)
    return need,nconc,nan,min_slack

def load_jsonl_gz(path):
    out=[]
    with gzip.open(path,'rt') as f:
        for line in f:
            line=line.strip()
            if line: out.append(json.loads(line))
    return out

def cert_chunk_worker(args):
    q,kind,items=args
    out=[]
    for rec in items:
        p=tuple(rec['p']); n=sum(p); sh=shift(q,n); target=F(-1)-sh
        if kind=='F':
            model=build_indep(p,q,True)
            lb=verify_dual_indep(model,rec['y'],target)
            if F(rec['lb'][0],rec['lb'][1])!=lb:
                raise AssertionError(('lb mismatch free',p,rec['lb'],lb))
            margin=lb+sh+1
            if margin<=0: raise AssertionError(('margin free',p,margin))
            out.append((margin,p,lb))
        else:
            lam=F(rec['lam']); mu=F(rec['mu']); op=int(rec['op'])
            model=build_indep(p,q,False,lam=lam,mu=mu,is_open=bool(op))
            lb=verify_dual_indep(model,rec['y'],target)
            if F(rec['lb'][0],rec['lb'][1])!=lb:
                raise AssertionError(('lb mismatch cell',p,rec['lam'],rec['mu'],op,rec['lb'],lb))
            margin=lb+sh+1
            if margin<=0: raise AssertionError(('margin cell',p,rec['lam'],rec['mu'],op,margin))
            out.append((margin,p,rec['lam'],rec['mu'],op,lb))
    return kind,out

def verify_certs(q,need,procs):
    free_path=os.path.join(HERE,'certs',f'free_q{q}.jsonl.gz')
    cell_path=os.path.join(HERE,'certs',f'cell_q{q}.jsonl.gz')
    free_recs=load_jsonl_gz(free_path)
    cell_recs=load_jsonl_gz(cell_path)
    free_by={}; cell_by={}
    for rec in free_recs:
        p=tuple(rec['p'])
        if p in free_by: raise AssertionError(('dup free',p))
        free_by[p]=rec
    for rec in cell_recs:
        p=tuple(rec['p'])
        key=(rec['lam'],rec['mu'],int(rec['op']))
        d=cell_by.setdefault(p,{})
        if key in d: raise AssertionError(('dup cell',p,key))
        d[key]=rec
    free_set=set(free_by); cell_set=set(cell_by)
    if free_set & cell_set: raise AssertionError(('overlap free/cell',list(free_set&cell_set)[:5]))
    if free_set | cell_set != need:
        miss=need-(free_set|cell_set); extra=(free_set|cell_set)-need
        raise AssertionError(('coverage mismatch','missing',len(miss),'extra',len(extra),list(miss)[:3],list(extra)[:3]))
    cells=cell_list(q)
    exp_keys=set((str(a),str(b),int(op)) for a,b,op in cells)
    for p,d in cell_by.items():
        if set(d)!=exp_keys:
            raise AssertionError(('cell coverage',p,len(d),len(exp_keys),list(exp_keys-set(d))[:2]))
    # parallel exact checks
    tasks=[]
    CH=60
    fl=list(free_by.values())
    for i in range(0,len(fl),CH): tasks.append((q,'F',fl[i:i+CH]))
    cl=[]
    for p,d in cell_by.items():
        for key in sorted(d): cl.append(d[key])
    for i in range(0,len(cl),CH): tasks.append((q,'C',cl[i:i+CH]))
    min_free=None; min_cell=None; nvfree=0; nvcell=0
    with Pool(procs) as pool:
        for kind,out in pool.imap_unordered(cert_chunk_worker,tasks,chunksize=1):
            if kind=='F':
                nvfree+=len(out)
                for margin,p,lb in out:
                    if min_free is None or margin<min_free[0]: min_free=(margin,p,lb)
            else:
                nvcell+=len(out)
                for margin,p,ls,ms,op,lb in out:
                    if min_cell is None or margin<min_cell[0]: min_cell=(margin,p,ls,ms,op,lb)
    if nvfree!=len(free_by) or nvcell!=len(cell_recs):
        raise AssertionError(('count mismatch',nvfree,len(free_by),nvcell,len(cell_recs)))
    print(f'q={q} certificates: free_profiles={len(free_by)} free_duals_ok={nvfree} cell_profiles={len(cell_by)} cell_duals_ok={nvcell} min_free_margin={min_free} min_cell_margin={min_cell}',flush=True)
    return len(free_by),nvfree,len(cell_by),nvcell,min_free,min_cell

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--procs',type=int,default=4)
    ap.add_argument('--q',type=int,nargs='*',default=[11,12])
    a=ap.parse_args()
    t0=time.time()
    for q in a.q:
        need,nconc,nan,min_slack=verify_analytic(q,a.procs)
        nf,nvf,ncp,nvc,mf,mc=verify_certs(q,need,a.procs)
        if nconc+nan+nf+ncp != sum(1 for _ in profiles_for(q,7,q)):
            raise AssertionError('total profile count mismatch')
        print(f'q={q} EXACT VERIFICATION PASSED: total={nconc+nan+nf+ncp} concentrated={nconc} analytic={nan} free={nf} cell_profiles={ncp} (cell_duals={nvc}) min_analytic_slack={min_slack}',flush=True)
    print('ALL EXACT RESIDUAL q=11/12 CHECKS PASSED time=%.1f'%(time.time()-t0),flush=True)

if __name__=='__main__': main()
