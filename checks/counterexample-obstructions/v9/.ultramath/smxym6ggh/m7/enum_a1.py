import sys, time
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from classify_t8 import partitions, admissible, pair_counts
from collections import Counter
from analyze_surv import occ_table, maxflow_bound, closure_check

def min_f(q,t,h,pa,pp,pm,zp):
    Delta=2*q+t; m0=max(20,h+1)
    cand={m0}
    for base in [pa-pp+h+1, pa-pm+h+1, pa-zp+h+1]:
        for m in (base-1,base,base+1):
            if m>=m0: cand.add(m)
    best=10**18; bestm=None
    for m in cand:
        B4=min(pa, pp+m-1-h, m-1-h+min(pm,zp))
        val=m*Delta-B4*(q+Delta)
        if val<best: best=val; bestm=m
    return best,bestm

def full_counts(q,lam):
    h,pa,pp=pair_counts(lam,q)
    mult=Counter(lam); supp=sorted(mult)
    occ=Counter()
    for i,a in enumerate(supp):
        for b in supp[i:]:
            o=mult[a]*(mult[a]+1)//2 if a==b else mult[a]*mult[b]
            for c in [0]+supp:
                if admissible(q,a,b,c): occ[c]+=o
    pm=sum(mult[c] for c in supp if occ[c]>0)
    zp=sum(min(mult[c],occ[c]) for c in supp if occ[c]>0)
    return h,pa,pp,pm,zp

def enum(t):
    surv=[]
    for q in range(41,2*t+12):
        for A2 in range(1,5):
            for A3 in range(A2,(q+1)//2+1):
                R=-q+t+1+A2+A3
                if R<0: continue
                maxrest=(q-2)//2
                for mu in partitions(R,maxrest):
                    lam=[q-1,q-A2,q-A3]+list(mu)
                    h,pa,pp,pm,zp=full_counts(q,lam)
                    mn,bm=min_f(q,t,h,pa,pp,pm,zp)
                    if mn<0:
                        surv.append(dict(q=q,A=(1,A2,A3),mu=tuple(mu),h=h,pa=pa,pp=pp,pm=pm,zp=zp,minf=mn,bm=bm))
    return surv

if __name__=='__main__':
    for t in map(int,sys.argv[1:]):
        t0=time.time(); surv=enum(t)
        hard=[]
        for s in surv:
            q=s['q']; A=s['A']; mu=s['mu']; h=s['h']; lam=[q-a for a in A]+list(mu); Delta=2*q+t
            ok,info=closure_check(q,A,mu)
            badflow=[]
            for m in range(max(20,h+1),80):
                Db=maxflow_bound(lam,q,m)
                if m*Delta < Db*(q+Delta): badflow.append((m,Db))
            # b4 bad m via formula? just list flow; if flow already kills no issue
            s['closure']=ok; s['info']=info; s['badflow']=badflow
            hardm=[(m,Db) for m,Db in badflow if m%3==0 or not ok]
            if hardm: hard.append(s)
        print(f"t={t}: A1=1 survivors={len(surv)} hard={len(hard)} time={round(time.time()-t0,1)}")
        for s in hard:
            print("  HARD",s['q'],s['A'],s['mu'],"h",s['h'],"minf",s['minf'],"closure",s['closure'],"badflow",s['badflow'])
