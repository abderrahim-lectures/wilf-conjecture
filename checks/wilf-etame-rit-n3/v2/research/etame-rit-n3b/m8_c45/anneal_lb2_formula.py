import sys,random,time
sys.path.insert(0,'.')
import lb2_formula as L
def feasible(cs):
    if len(set(cs))<len(cs): return False
    for i in range(len(cs)):
        for j in range(i+1,len(cs)):
            if all(cs[i][k]<=cs[j][k] for k in range(3)) or all(cs[j][k]<=cs[i][k] for k in range(3)): return False
    return all(any(w[k]>=1 for w in cs) for k in range(3))
def obj(cs):
    m,best,pair=L.eval_LB2(cs)
    return 2*best-(m-4),m,best,pair
def run(c,seed,N,iters=1500):
    random.seed(seed); 
    cs=None
    while cs is None:
        pts=set()
        for _ in range(500):
            if len(pts)>=c: break
            p=(random.randrange(N+1),random.randrange(N+1),random.randrange(N+1))
            if p==(0,0,0): continue
            if any(all(p[k]<=q[k] for k in range(3)) or all(q[k]<=p[k] for k in range(3)) for q in pts): continue
            pts.add(p)
        if len(pts)==c and feasible(list(pts)): cs=sorted(pts)
    currec=obj(cs); cur=currec[0]; best=cur; bestcs=cs[:]; bestrec=currec; t0=time.time()
    for it in range(iters):
        if time.time()-t0>25: break
        T=max(0.05,2.0*(1-it/iters))
        cand=list(cs); idx=random.randrange(c); w=list(cand[idx]); k=random.randrange(3)
        w[k]=max(0,min(N,w[k]+random.choice([-1,1]))); cand[idx]=tuple(w)
        if not feasible(cand): continue
        rec=obj(cand); val=rec[0]
        if val<best:
            best=val; bestcs=cand[:]; bestrec=rec
            if best<0: print('NEG',c,seed,best,bestcs,bestrec); return
        if val<=cur or random.random()<pow(2.718,-(val-cur)/T):
            cs=cand; cur=val
    print('c',c,'seed',seed,'best deficit',best,'cs',bestcs,'rec',bestrec,'time',time.time()-t0)
if __name__=='__main__':
    for c in (4,5):
        for s in range(2): run(c,100*c+s,10,1200)
