from math import comb
from itertools import product

def B(n,r): return comb(n+r-2,r)
def phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def iter_paths(q):
    inf=q+1
    def rec(r,start,cur):
        if r==q+1:
            yield tuple(cur); return
        mx=min(r,q-r+1)
        for a in range(start,mx+1):
            yield from rec(r+1,a,cur+[a])
        yield from rec(r+1,inf,cur+[inf])
    yield from rec(2,1,[])

def beta_of(q,n,path):
    beta={}
    for r in range(2,q+1):
        a=path[r-2]
        if a<=q-r+1:
            j=r+a-1
            beta[(j,r)]=B(n,r)
    return beta

def gap(q,n,beta):
    val=n*(n-1)*(q-1)
    for (j,r),v in beta.items():
        val+=(n*(q-j)-q)*v
    return val-phi(q,n)

def capacity_ok_detail(q,n,beta):
    entries=list(beta.items())
    bad=[]
    for (u,r),bu in entries:
        for (v,s),bv in entries:
            t=r+s
            if t>q: continue
            Kk=min(q,u+v-2)
            lhs=bu+bv-1+sum(beta.get((j,t),0) for j in range(t,Kk+1))
            if lhs>B(n,t):
                bad.append(((u,r),(v,s),lhs,B(n,t)))
    return bad

q=8
for n in range(2,9):
    negs=[]
    for p in iter_paths(q):
        be=beta_of(q,n,p)
        g=gap(q,n,be)
        if g<0:
            negs.append((p,g,be,capacity_ok_detail(q,n,be)))
    print(f"q={q} n={n} K={K(q,n)} neg={len(negs)}")
    for p,g,be,bad in negs:
        print("  path",p,"gap",g)
        print("   beta",sorted(be.items()))
        print("   C violations",bad[:3])
