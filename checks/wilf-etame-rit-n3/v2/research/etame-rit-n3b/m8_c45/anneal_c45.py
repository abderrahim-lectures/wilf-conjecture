import sys,random,time,itertools
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R

def build_X(cs):
    X=set()
    for a,b,c in cs:
        for i in range(a+1):
            for j in range(b+1):
                for k in range(c+1):
                    X.add((i,j,k))
    return X

def eval_greedy(cs):
    X=build_X(cs); m=len(X); c=len(cs)
    maxs=[max(w[i] for w in cs) for i in range(3)]
    if not all(x>=1 for x in maxs): return None
    corners=set(cs)
    V=X-{(0,0,0)}-corners
    L=set()
    for u in V:
        if (2*u[0],2*u[1],2*u[2]) in X: L.add(u)
    U=V-L
    edges=set()
    for w in cs:
        a,b,d=w
        for i in range(a+1):
            for j in range(b+1):
                for k in range(d+1):
                    u=(i,j,k)
                    if u==(0,0,0) or u==w: continue
                    v=(a-i,b-j,d-k)
                    if u<v: edges.add((u,v))
                    elif v<u: edges.add((v,u))
    E2=[]; E1=[]
    for u,v in edges:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt==2: E2.append((u,v))
        elif wt==1: E1.append((u,v))
    bestm=-1
    for order in (0,1):
        used=set(); mu=0
        if order==0:
            l2=sorted(E2); l1=sorted(E1)
        else:
            l2=sorted(E2, key=lambda e:(-((sum(e[0]))+(sum(e[1]))),e))
            l1=sorted(E1, key=lambda e:(-((sum(e[0]))+(sum(e[1]))),e))
        for u,v in l2:
            if u not in used and v not in used:
                used.add(u); used.add(v); mu+=2
        for u,v in l1:
            if u not in used and v not in used:
                used.add(u); used.add(v); mu+=1
        if mu>bestm: bestm=mu
    vm_lb=len(L)+bestm
    Vn=len(V)
    slack=2*vm_lb-(Vn+c-3)
    return slack,m,Vn,len(L),vm_lb,X,V,L,edges

def feasible(cs):
    if len(set(cs))<len(cs): return False
    for i in range(len(cs)):
        for j in range(i+1,len(cs)):
            if all(cs[i][k]<=cs[j][k] for k in range(3)) or all(cs[j][k]<=cs[i][k] for k in range(3)):
                return False
    return all(any(w[k]>=1 for w in cs) for k in range(3))

def anneal(c,seed,iters=1500,N=8):
    random.seed(seed)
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
    res=eval_greedy(cs)
    cur=res[0]; best=cur; bestcs=cs; bestres=res
    for it in range(iters):
        T=max(0.01, 3.0*(1-it/iters))
        cand=list(cs); idx=random.randrange(c)
        w=list(cand[idx]); k=random.randrange(3); delta=random.choice([-1,1])
        w[k]=max(0,min(N,w[k]+delta)); cand[idx]=tuple(w)
        if not feasible(cand): continue
        r=eval_greedy(cand)
        if r is None: continue
        sl=r[0]
        if sl<best:
            best=sl; bestcs=cand[:]; bestres=r
            if best<0:
                print('FOUND NEG greedy',c,best,bestcs,bestres[:5]); return bestcs,bestres
        if sl<=cur or random.random()<pow(2.718,-(sl-cur)/T):
            cs=cand; cur=sl
    print('seed',seed,'c',c,'best greedy slack',best,'cs',bestcs,'info',bestres[:5])
    return bestcs,bestres

if __name__=='__main__':
    for c in (4,5):
        for seed in range(3):
            anneal(c,seed,iters=1500,N=8)
