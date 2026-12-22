from math import comb
def Phi(q,n): return n*n-comb(n+q-2,q-1)

def LB(q,u,v):
    val=(2*q-3)+(2*q-3*u)+(2*q-3*v)
    for t in range(2,q+1):
        for r in range(t+1):
            s=t-r
            L=r*u+s*v-(t-1)
            if L>q: continue
            U=r*u+s*v+t-1
            jmax=min(U,q)
            w=2*q-3*jmax
            if w<0: val+=w
    return val

for q in range(8,16):
    best=(10**18,None)
    for u in range(1,q-1):
        for v in range(u,q-1):
            lb=LB(q,u,v)-Phi(q,3)
            if lb<best[0]: best=(lb,(u,v))
    print(q,best)
