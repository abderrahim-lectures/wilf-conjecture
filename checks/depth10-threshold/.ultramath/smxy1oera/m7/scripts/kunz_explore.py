import sys
from math import comb
from itertools import product

def Bfun(q,n):
    return min((q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1))

def analyze(m,x,rho=None):
    # x[1..m-1]
    w=[0]*(m)
    for i in range(1,m):
        w[i]=i+m*x[i]
    # Kunz validity assumed
    c=max(w)-m+1
    q=-(-c//m)
    rho=q*m-c
    # X = {w[0..m-1]}; levels
    # primitives: w_i primitive iff no j,k nonzero with w_j+w_k = w_i (Apéry sums)
    # equivalently no j in 1..i-? with w_i - w_j in S. S membership: s>=0 and s>=w[s%m]
    prim=[False]*m
    prim[0]=False
    for i in range(1,m):
        isp=True
        for j in range(1,m):
            dij=w[i]-w[j]
            if dij<=0: continue
            if dij>=w[dij%m]:
                isp=False;break
        prim[i]=isp
    P=[0]+[i for i in range(1,m) if prim[i]]
    prims=[w[i] for i in P if i>0]
    # m itself is primitive and equals? m = w_0 + m? w_0=0; handle separately
    allP=[m]+prims
    if len(set(allP))!=len(allP): pass
    P=sorted(allP)
    e=len(P)
    L=[s for s in range(c) if s==0 or s>=w[s%m]]
    # primitive below conductor
    Pc=[p for p in P if p<c]
    n=len(Pc)
    d_q=m-len([p for p in P if p>=c])
    # wait p_q = #prims >= c
    pq=len([p for p in P if p>=c])
    W0=n*len(L)-q*d_q+rho
    W=e*len(L)-c
    return dict(m=m,c=c,q=q,rho=rho,n=n,e=e,pq=pq,W0=W0,W=W,L=len(L),P=P,x=x[1:])

def kunz_enum(m,qmax):
    # enumerate x_1..x_{m-1} in [1,qmax] satisfying Kunz
    x=[0]*m
    out=[]
    def rec(i):
        if i==m:
            c=max(k+m*x[k] for k in range(m))-m+1
            q=-(-c//m)
            if q<=qmax:
                out.append(tuple(x))
            return
        for v in range(1,qmax+1):
            ok=True
            for j in range(1,i):
                # i = j + (i-j)
                if j+(i-j)<m:
                    if x[j]+x[i-j] < v: ok=False;break
                # else handled below
            if not ok: continue
            for j in range(1,m):
                k=(i-j)%m
                if k==0: continue
                if j+k>=m:
                    if x[j]+x[k]+1 < v: ok=False;break
            if not ok: continue
            x[i]=v
            rec(i+1)
        x[i]=0
    # simpler: generate all then filter validity
    for vals in product(range(1,qmax+1), repeat=m-1):
        x=[0]+list(vals)
        ok=True
        for i in range(1,m):
            for j in range(1,m):
                s=i+j
                if s<m:
                    if x[s]>x[i]+x[j]: ok=False;break
                elif s>m:
                    if x[s-m]>x[i]+x[j]+1: ok=False;break
            if not ok: break
        if ok:
            c=max(k+m*x[k] for k in range(m))-m+1
            q=-(-c//m)
            if q<=qmax: out.append(tuple(x))
    return out

if __name__=='__main__':
    qmax=int(sys.argv[1]) if len(sys.argv)>1 else 8
    mmax=int(sys.argv[2]) if len(sys.argv)>2 else 5
    for m in range(2,mmax+1):
        xs=kunz_enum(m,qmax)
        best={}
        for x in xs:
            d=analyze(m,x)
            q,n=d['q'],d['n']
            key=(q,n)
            if key not in best or d['W0']<best[key][0]:
                best[key]=(d['W0'],d['rho'],d['x'])
        print('m=',m,'count',len(xs))
        for (q,n),(val,rho,x) in sorted(best.items()):
            print('  q=%2d n=%2d minW0=%8d B=%8d diff=%8d rho=%d x=%s'%(q,n,val,Bfun(q,n),val-Bfun(q,n),rho,x))
