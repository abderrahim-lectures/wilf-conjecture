import sys
from functools import lru_cache

def Pset(r):
    S=set()
    for i in range(r+1):
        for k in range(r+1-i): S.add((i,0,k))
    for j in range(r):
        for k in range(r-j): S.add((0,j,k))
    return S

def corners(r):
    S=Pset(r)
    return {u for u in S if u!=(0,0,0) and not any(v!=u and v[0]>=u[0] and v[1]>=u[1] and v[2]>=u[2] for v in S)}
def add(u,v): return (u[0]+v[0],u[1]+v[1],u[2]+v[2])
def vm(r):
    S=Pset(r); C=corners(r)
    V=[u for u in S if u!=(0,0,0) and u not in C]
    # loopy graph: vertices V, loop if 2u in S, edge if u+v in S
    L={u for u in V if add(u,u) in S}
    U=[u for u in V if u not in L]
    # check U independent
    indep=True
    for i,u in enumerate(U):
        for v in U:
            if u!=v and add(u,v) in S: indep=False; print("U edge",u,v)
    # max bipartite matching U -> L (true edges; note u in U, l in L u!=l auto since disjoint)
    adj={u:[l for l in L if add(u,l) in S] for u in U}
    match={}
    def dfs(u,seen):
        for l in adj[u]:
            if l in seen: continue
            seen.add(l)
            if l not in match or dfs(match[l],seen):
                match[l]=u; return True
        return False
    nu=0
    for u in U:
        if dfs(u,set()): nu+=1
    # also check whether using true L-L edges could improve? loops cover L already, so no.
    return len(V), len(L), len(U), nu, len(L)+nu, indep, len(C)

for r in range(2,16):
    V,L,U,nu,val,indep,C=vm(r)
    D=r*r+r+1-4
    print(r, "m",r*r+r+1,"C",C,"V",V,"L",L,"U",U,"nu",nu,"vm",val,"D",D,"margin",4*val-2*D,"indep",indep)
