import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../research/etame-rit-n3'))
import ritlib as R, networkx as nx
from functools import lru_cache
@lru_cache(None)
def parts(n,mx):
    if n==0: return ((),)
    if mx>n: mx=n
    return tuple((f,)+r for f in range(mx,0,-1) for r in parts(n-f,f))
def pts(p): return [(i,j) for i,h in enumerate(p) for j in range(h)]
def corners2(Y):
    S=set(Y); return {u for u in Y if (u[0]+1,u[1]) not in S and (u[0],u[1]+1) not in S}
def bip_match(Y,left0=False,right_no_corner=False):
    S=set(Y); cor=corners2(Y)
    L=[y for y in Y if not(left0 and y==(0,0))]
    Rt=[y for y in Y if not(right_no_corner and y in cor)]
    G=nx.Graph(); G.add_nodes_from([('L',y) for y in L]+[('R',y) for y in Rt])
    for y in L:
        for z in Rt:
            if (y[0]+z[0],y[1]+z[1]) in S:
                G.add_edge(('L',y),('R',z))
    M=nx.max_weight_matching(G,maxcardinality=True)
    return len(M),len(L),len(Rt)

if __name__=='__main__':
    for mode in [(False,False),(True,False),(True,True)]:
        worst=(10**9,None); v=[]
        for n in range(1,13):
            wm=10**9; wex=None
            for p in parts(n,n):
                Y=pts(p); mm,L,Rt=bip_match(Y,*mode)
                if mm<wm: wm=mm; wex=(p,L,Rt)
            v.append((n,wm,wex))
        print('mode',mode,'mins by n',v)
    # explicit max match sizes for sample
    for p in [(4,3,2,1),(6,3),(3,3,3),(5,4,3,2,1),(8,5,2,1)]:
        Y=pts(p); print(p,bip_match(Y,False,False),bip_match(Y,True,True))
