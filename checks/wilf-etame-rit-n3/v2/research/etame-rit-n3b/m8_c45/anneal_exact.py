import sys,random,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
from anneal_c45 import build_X, feasible
import networkx as nx

def exact_vm_fast(X):
    # exact max weighted matching via networkx
    V, loops, edges = R.graph_data(X)
    allv=sorted(V); pos={u:i for i,u in enumerate(allv)}
    G=nx.Graph(); G.add_nodes_from(allv)
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(u,v,weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[u][v]['weight'] for u,v in M)
    return len(loops)+mw

def evaluate(cs):
    X=build_X(cs); m=len(X); c=len(cs)
    if not all(any(w[k]>=1 for w in cs) for k in range(3)): return None
    V,L,E=R.graph_data(X)
    if len(V)>220: return None
    vm=exact_vm_fast(X)
    margin=4*vm-2*(m-4)
    return margin,m,len(V),len(L),vm,X

def anneal(c,seed,iters,N,start=None):
    random.seed(seed+1000*c)
    if start is None:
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
    else: cs=list(start)
    res=evaluate(cs)
    if res is None: return
    cur=res[0]; best=cur; bestcs=cs[:]; bestres=res
    t0=time.time(); evals=1
    for it in range(iters):
        T=max(0.1, 6.0*(1-it/iters))
        cand=list(cs); idx=random.randrange(c)
        w=list(cand[idx]); k=random.randrange(3); delta=random.choice([-1,1])
        w[k]=max(0,min(N,w[k]+delta)); cand[idx]=tuple(w)
        if not feasible(cand): continue
        r=evaluate(cand); evals+=1
        if r is None: continue
        sl=r[0]
        if sl<best:
            best=sl; bestcs=cand[:]; bestres=r
            if best<0:
                print('FOUND NEGATIVE MARGIN',c,best,bestcs,bestres[:5],'time',time.time()-t0); return bestcs,bestres
        if sl<=cur or random.random()<pow(2.718,-(sl-cur)/T):
            cs=cand; cur=sl
        if time.time()-t0>55: break
    print('done seed',seed,'c',c,'evals',evals,'best margin',best,'cs',bestcs,'info',bestres[:5],'time',time.time()-t0)
    return bestcs,bestres

if __name__=='__main__':
    c=int(sys.argv[1]); seed=int(sys.argv[2]); iters=int(sys.argv[3]); N=int(sys.argv[4])
    anneal(c,seed,iters,N)
