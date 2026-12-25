import sys,itertools,collections,random,math,time,json
sys.path.insert(0,'.')
from lattice_standard import standard_downset
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset, vm_integral_from_graph
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp

def corners_list(X):
    out=[]
    for u in X:
        if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(3)):
            out.append(u)
    return out

def boundary_out(X):
    out=set()
    for w in X:
        for i in range(3):
            v=list(w); v[i]+=1; v=tuple(v)
            if v in X: continue
            ok=True
            for k in range(3):
                if v[k]>0:
                    p=list(v); p[k]-=1; p=tuple(p)
                    if p not in X: ok=False; break
            if ok: out.add(v)
    return out

def flip_neighbors(X,a,m):
    cs=corners_list(X)
    cs_set=set(cs)
    res={}
    for v in boundary_out(X):
        r=sum(a[i]*v[i] for i in range(3))%m
        res.setdefault(r,[]).append(v)
    out=[]
    for u in cs:
        r=sum(a[i]*u[i] for i in range(3))%m
        for v in res.get(r,[]):
            if v==u: continue
            # need u not immediate predecessor of v
            bad=False
            for k in range(3):
                if v[k]>0:
                    p=list(v); p[k]-=1
                    if tuple(p)==u: bad=True; break
            if bad: continue
            Xn=frozenset((set(X)-{u})|{v})
            out.append((u,v,Xn))
    return out

def quick_stats(X):
    m=len(X); n1=sum(1 for u in X if sum(u)==1); D=m-1-n1
    if D==0: return m,n1,D,0,0,None
    cs=corners_list(X); c=len(cs)
    # greedy matching
    Xs=set(X); L=[]; E=[]; loops=[]
    star=[u for u in X if any(u)]
    for ii,u in enumerate(star):
        for v in star[ii:]:
            w=(u[0]+v[0],u[1]+v[1],u[2]+v[2])
            if w in Xs:
                if u==v: loops.append(u)
                else:
                    if u>v: u2,v2=v,u
                    else: u2,v2=u,v
                    E.append((u2,v2))
    Lset=set(loops)
    el=[]
    for u,v in E:
        wt=(0 if u in Lset else 1)+(0 if v in Lset else 1)
        if wt>0: el.append((wt,u,v))
    el.sort(reverse=True)
    used=set(); g=0
    for wt,u,v in el:
        if u in used or v in used: continue
        used.add(u); used.add(v); g+=wt
    greedy=len(Lset)+g
    return m,n1,D,c,greedy,(Lset,E)

def exact_vm_from(Lset,E):
    V=set(Lset)
    for u,v in E: V.add(u); V.add(v)
    gd=dict(V=V,edges=set(E)|{(u,u) for u in Lset},loops=Lset)
    if len(V)<=20:
        return vm_dp(V,gd['edges'],Lset)
    return vm_integral_from_graph(V,gd['edges'],Lset)

def search_slope(m,a,steps=300,seed=0,rng=None):
    if rng is None: rng=random.Random(seed)
    X0=standard_downset(a,m)
    if X0 is None: return None
    X=X0
    best=None; seen={X}
    cur=quick_stats(X)
    # greedy margin score = 4*greedy-2D (if e=3); use (n1+1)*greedy-2D
    best_state=(X,cur)
    for t in range(steps):
        nb=flip_neighbors(X,a,m)
        if not nb: break
        # choose neighbor with best greedy margin, with random tie/exploration
        cands=[]
        for u,v,Xn in nb:
            st=quick_stats(Xn)
            marg_g=(st[1]+1)*st[4]-2*st[2]
            cands.append((marg_g,Xn,st,u,v))
        # simulated-ish: pick among top with randomness
        cands.sort(key=lambda z:z[0])
        k=min(len(cands), 3)
        choice=cands[rng.randrange(k)] if rng.random()<0.5 else cands[0]
        marg_g,X,cur,u,v=choice
        seen.add(X)
        if best_state[1][1]+1 if False else False: pass
        if (cur[1]+1)*cur[4]-2*cur[2] < (best_state[1][1]+1)*best_state[1][4]-2*best_state[1][2]:
            best_state=(X,cur)
        # if greedy badly negative, exact check
        if (cur[1]+1)*cur[4]-2*cur[2] < 0:
            Lset,E=cur[5]
            vm=exact_vm_from(Lset,E)
            marg=(cur[1]+1)*vm-2*cur[2]
            if marg<0:
                return ('FOUND',X,a,cur,vm,marg)
    Xb,stb=best_state
    # exact best if greedy negative or near
    Lset,E=stb[5] if stb[5] is not None else (set(),[])
    res=('done',len(seen), (stb[1]+1)*stb[4]-2*stb[2], stb[:5])
    if (stb[1]+1)*stb[4]-2*stb[2] < 4:
        vm=exact_vm_from(Lset,E)
        res=('done',len(seen), (stb[1]+1)*vm-2*stb[2], stb[:5])
    return res

if __name__=='__main__':
    m=int(sys.argv[1]); nslopes=int(sys.argv[2]) if len(sys.argv)>2 else 5; steps=int(sys.argv[3]) if len(sys.argv)>3 else 200
    rng=random.Random(12345)
    slopes=[]
    for a in itertools.product(range(m),repeat=3):
        if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
        slopes.append(a)
    rng.shuffle(slopes)
    t=time.time(); tested=0
    for a in slopes[:nslopes]:
        if standard_downset(a,m) is None: continue
        r=search_slope(m,a,steps,rng=rng)
        tested+=1
        print('slope',a,'->',r[:3],r[3] if len(r)>3 else '',flush=True)
        if r and r[0]=='FOUND':
            print('COUNTEREXAMPLE?',r); break
    print('time',time.time()-t,'tested',tested)
