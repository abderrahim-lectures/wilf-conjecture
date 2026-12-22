from math import comb
def B(n,r): return comb(n+r-2,r)
def phi(q,n): return n*n-comb(n+q-2,q-1)
def iter_paths(q):
    inf=q+1
    def rec(r,start,cur):
        if r==q+1: yield tuple(cur); return
        mx=min(r,q-r+1)
        for a in range(start,mx+1): yield from rec(r+1,a,cur+[a])
        yield from rec(r+1,inf,cur+[inf])
    yield from rec(2,1,[])
def vals(q,n,path):
    # H concentrated from beta
    H=n*(n-1)*(q-1)-phi(q,n); D=0
    for r in range(2,q+1):
        a=path[r-2]
        if a<=q-r+1:
            j=r+a-1; br=B(n,r); H+=(n*(q-j)-q)*br; D+=br
    return H,D
for q in range(4,15):
    paths=list(iter_paths(q))
    worst=None
    for n in range(2,q+2):
        mh=min((vals(q,n,p)[0]+vals(q,n,p)[1],n,p) for p in paths)
        if worst is None or mh[0]<worst[0]: worst=mh
    print('q',q,'min(H+D)',worst)
