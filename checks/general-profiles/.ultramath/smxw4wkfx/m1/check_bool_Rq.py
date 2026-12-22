from math import comb

def B(n,r): return comb(n+r-2,r)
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

def Rq(q,n,beta):
    alpha_q=sum(v for (j,r),v in beta.items() if j==q)
    C=n+sum(v for (j,r),v in beta.items() if j<q)
    return (n-1)*C + comb(n+q-3,q-1) - q*alpha_q

for q in range(6,14):
    paths=list(iter_paths(q))
    row=[]
    for n in range(3,min(q,12)+1):
        maxF=-10**9; surv=0; best=None
        for p in paths:
            beta=beta_of(q,n,p)
            F=-Rq(q,n,beta)
            if F>maxF: maxF=F
            if F>0 and cap_ok(q,n,beta):
                surv+=1
                if best is None or F>best[0]: best=(F,p)
        row.append((n,maxF,surv,best[0] if best else None))
    print('q',q,row)
