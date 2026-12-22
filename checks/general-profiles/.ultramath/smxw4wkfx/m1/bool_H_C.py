from math import comb
def B(n,r): return comb(n+r-2,r)
def phi(q,n): return n*n-comb(n+q-2,q-1)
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
def Hbool(q,n,beta):
    val=n*(n-1)*(q-1)-phi(q,n)
    for (j,r),v in beta.items(): val+=(n*(q-j)-q)*v
    return val
def cap_ok(q,n,beta):
    entries=list(beta.items())
    for (u,r),bu in entries:
        for (v,s),bv in entries:
            t=r+s
            if t>q: continue
            K=min(q,u+v-2)
            lhs=bu+bv-1+sum(beta.get((j,t),0) for j in range(t,K+1))
            if lhs>B(n,t): return False
    return True
for q in range(8,15):
    paths=list(iter_paths(q))
    print('q',q,'paths',len(paths))
    for n in range(3,min(q,9)+1):
        neg=[]
        for p in paths:
            beta=beta_of(q,n,p)
            h=Hbool(q,n,beta)
            if h<0 and cap_ok(q,n,beta):
                neg.append((h,p,beta))
        neg.sort()
        if neg:
            print('  n',n,'numNegC',len(neg),'minH',neg[0][0],'path',neg[0][1])
        else:
            print('  n',n,'numNegC 0')
