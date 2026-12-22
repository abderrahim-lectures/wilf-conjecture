import sys,time,json
from fractions import Fraction as F
from math import comb
sys.path.insert(0,'.')
from aggmodel import build_agg, solve_float, Bfun, Phi

DENS=(10**2,10**3,10**4,10**5,10**6,10**7,10**8,10**9,10**12,10**15,10**18)

def verify_dual(model,y,target):
    # y list [[ri,num,den],...]
    rows=model['rows']; N=model['N']
    acc={}; dobj=F(0); seen=set()
    for ri,num,den in y:
        if ri in seen: raise AssertionError(('dup',ri))
        if ri<0 or ri>=len(rows): raise AssertionError(('range',ri))
        seen.add(ri)
        yi=F(num,den)
        if yi>0: raise AssertionError(('pos',ri,yi))
        d,ub=rows[ri]
        dobj+=yi*ub
        for k,a in d.items():
            nv=acc.get(k,F(0))+yi*a
            if nv: acc[k]=nv
            elif k in acc: del acc[k]
    c=model['c']
    for k,v in acc.items():
        if v>c[k]: raise AssertionError(('infeas',k,v,c[k]))
    lb=model['const']+dobj
    if lb<=target: raise AssertionError(('bound',lb,target))
    return lb

def rationalize(model,marg,target):
    raw=[0.0 if abs(float(v))<1e-11 else float(v) for v in marg]
    for v in raw:
        if v>1e-9: return None,None
    for D in DENS:
        y=[]
        ok=True
        for i,v in enumerate(raw):
            if v==0.0: continue
            qv=F(v).limit_denominator(D)
            if qv>0: qv=F(0)
            if qv!=0: y.append([i,int(qv.numerator),int(qv.denominator)])
        try:
            lb=verify_dual(model,y,target)
            return y,lb
        except AssertionError:
            continue
    return None,None

if __name__=='__main__':
    items=json.load(open('dneg_q11.json'))
    # filter D<-shift non-concentrated, take 30
    from collections import Counter
    profs=[]
    for D,p,cq,cqm1 in items:
        n=sum(p); sh=Phi(11,n)-Bfun(11,n)
        if D < -sh and any(x>0 for x in p[1:]) and not (p[1]==0):
            profs.append(tuple(p))
    print('profs',len(profs))
    ok=0; fails=[]; t0=time.time()
    for p in profs[:30]:
        n=sum(p); sh=Phi(11,n)-Bfun(11,n); target=F(-1)-sh
        m=build_agg(p,11,free=True)
        v,marg=solve_float(m)
        if marg is None: fails.append((p,'nomarg',v)); continue
        y,lb=rationalize(m,marg,target)
        if y is None: fails.append((p,'ratfail',v)); continue
        ok+=1
        print('ok',p,'lb',lb,'target',target,'nnz',len(y),flush=True)
    print('ok',ok,'fails',fails[:5],'time %.1f'%(time.time()-t0))
