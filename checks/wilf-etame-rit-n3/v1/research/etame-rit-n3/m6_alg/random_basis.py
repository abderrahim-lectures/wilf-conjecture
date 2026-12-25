import sys,itertools,random,math,time,collections
sys.path.insert(0,'.')
from flip_search import quick_stats, exact_vm_from
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets

def random_transversal(a,m,rng):
    X={(0,0,0)}; used={0}
    # maintain boundary candidates set: monomials outside X all immediate preds in X
    # initial boundary from 0: e_i
    boundary=set()
    for i in range(3):
        v=[0,0,0]; v[i]=1; v=tuple(v); boundary.add(v)
    while len(X)<m:
        cand=[]
        for v in boundary:
            r=sum(a[i]*v[i] for i in range(3))%m
            if r not in used: cand.append((v,r))
        if not cand: return None
        v,r=cand[rng.randrange(len(cand))]
        X.add(v); used.add(r); boundary.remove(v)
        # add new boundary neighbors v+e_i if their all preds in X
        for i in range(3):
            w=list(v); w[i]+=1; w=tuple(w)
            if w in X: continue
            ok=True
            for k in range(3):
                if w[k]>0:
                    p=list(w); p[k]-=1; p=tuple(p)
                    if p not in X: ok=False; break
            if ok: boundary.add(w)
    return frozenset(X)

def run(m,ntrials=200,seed=1,exact_thresh=2):
    rng=random.Random(seed)
    slopes=[a for a in itertools.product(range(m),repeat=3) if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))==1]
    best=[]; foundbad=[]; okcount=0; shapes=set()
    t=time.time()
    for trial in range(ntrials):
        a=rng.choice(slopes)
        X=random_transversal(a,m,rng)
        if X is None: continue
        okcount+=1; shapes.add(X)
        st=quick_stats(X); m_,n1,D,c,greedy,data=st
        marg_g=(n1+1)*greedy-2*D
        if marg_g<exact_thresh:
            Lset,E=data if data is not None else (set(),[])
            vm=exact_vm_from(Lset,E)
            marg=(n1+1)*vm-2*D
            best.append((marg,m,n1,D,c,vm,a,X))
            if marg<0:
                foundbad.append((m,n1,D,c,vm,marg,a,X))
                print('FOUND COUNTEREXAMPLE',m,n1,D,c,vm,marg,a,sorted(X),flush=True)
                return foundbad
    best.sort(key=lambda z:z[0])
    print(f'm {m} trials {ntrials} ok {okcount} shapes {len(shapes)} minmarg {best[0][0] if best else None} time {time.time()-t:.2f}',flush=True)
    return []

if __name__=='__main__':
    m=int(sys.argv[1]); trials=int(sys.argv[2]) if len(sys.argv)>2 else 200; seed=int(sys.argv[3]) if len(sys.argv)>3 else 1
    run(m,trials,seed)
