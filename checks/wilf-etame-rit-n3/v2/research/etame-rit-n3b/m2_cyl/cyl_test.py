import sys, time
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../research/etame-rit-n3'))
import ritlib as R
import networkx as nx

def vm_exact(X):
    V,L,E=R.graph_data(X)
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt: G.add_edge(u,v,weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[a][b]['weight'] for a,b in M)
    return len(L)+mw

def gen2d(maxsize):
    # 2D downsets as partitions of size n<=maxsize (nonempty) - reuse partitions? write
    from functools import lru_cache
    @lru_cache(None)
    def parts(n,mx):
        if n==0: return ((),)
        if mx>n: mx=n
        out=[]
        for f in range(mx,0,-1):
            for r in parts(n-f,f):
                out.append((f,)+r)
        return tuple(out)
    for n in range(1,maxsize+1):
        for p in parts(n,n):
            yield p

def cyl(Y,c):
    X=set()
    for (i,j) in Y:
        for k in range(c+1):
            X.add((i,j,k))
    return frozenset(X)

def twoD_pts(p):
    s=set()
    for i,h in enumerate(p):
        for j in range(h): s.add((i,j))
    return s

if __name__=='__main__':
    t0=time.time()
    worst={}
    cnt=0
    for c in [1,2,3]:
        wm=0; wex=None; mins={}
        for p in gen2d(9):
            Y=twoD_pts(p)
            X=cyl(Y,c)
            if R.n1_of(X)!=3: continue
            m=len(X); D=m-4
            vm=vm_exact(X); marg=4*vm-2*D
            cnt+=1
            if marg<wm: wm=marg; wex=(p,m,vm,D,len(R.corners_of(X)))
            mins[m]=min(mins.get(m,10**9),marg)
        print('c',c,'worst margin',wm,wex,'mins',dict(sorted(mins.items())))
    print('elapsed',time.time()-t0)
