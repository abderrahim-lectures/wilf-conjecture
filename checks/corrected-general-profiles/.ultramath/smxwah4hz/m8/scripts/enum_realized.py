import sys, json, time
from fractions import Fraction as F
from math import comb
sys.path.insert(0,'research/graph-combinatorics')
from explore import gen_depth

def cell_of(rho,m):
    a=F(rho,m); bps=sorted(set(F(i,d) for d in range(1,9) for i in range(d+1)))
    for b in bps:
        if a==b: return (b,b,False)
    for i in range(len(bps)-1):
        if bps[i]<a<bps[i+1]: return (bps[i],bps[i+1],True)
    raise AssertionError

def compute_profile(w,m,q=9):
    c=max(w)-m+1; rho=q*m-c
    def lev(z): return (z+rho)//m
    prim=[False]*m
    for i in range(1,m):
        d=w[i]; ok=True
        for r in range(1,m):
            wr=w[r]
            if wr>=d: continue
            s=(i-r)%m
            if s==0: continue
            if wr+w[s]<=d and (d-wr-w[s])%m==0: ok=False;break
        prim[i]=ok
    p=[0]*(q+1); alpha=[0]*(q+1); alpha[0]=1
    P=[m]+[w[i] for i in range(1,m) if prim[i]]
    n=0
    for z in P:
        j=lev(z); p[j]+=1
        if z<c: n+=1
    for i in range(1,m):
        j=lev(w[i])
        if j<=q-1: alpha[j]+=1
        elif j==q and not prim[i]: alpha[q]+=1
    L=sum((q-i)*alpha[i] for i in range(q)); dq=sum(alpha)
    W0=n*L-q*dq+rho
    Phi=n*n-comb(n+q-2,q-1)
    return dict(p=tuple(p[1:q]),p8=p[q],n=n,rho=rho,c=c,W0=W0,G=W0-Phi,alpha=alpha,L=L,dq=dq)

if __name__=='__main__':
    ms=[int(x) for x in sys.argv[1:]] or [4,5,6,7]
    bad=json.load(open('.ultramath/smxw5r45s/m1/certs/q9_scan_conflict.json'))['bad']
    badkeys={}
    for b in bad:
        lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
        badkeys[(tuple(b['p']),lam,mu,op)]=b
    realized={}
    for m in ms:
        t0=time.time(); xs=gen_depth(m,9); cnt=0
        for x in xs:
            w=[0]+[i+m*x[i] for i in range(1,m)]
            d=compute_profile(w,m,9)
            if d['p8']!=0: continue
            if d['n']<3 or d['n']>9: continue
            cell=cell_of(d['rho'],m)
            key=(d['p'][:7],)+cell
            if key in badkeys:
                realized.setdefault(key,[]).append((m,d['rho'],d['n'],d['G']))
            cnt+=1
        print('m',m,'done p8=0 count',cnt,'time',time.time()-t0,flush=True)
    print('realized bad keys',len(realized),'of',len(badkeys))
    for k,v in sorted(realized.items(), key=lambda kv:(kv[0][0],kv[0][1],kv[0][3])):
        print(k,'count',len(v),'minG',min(z[3] for z in v),'minm',min(z[0] for z in v),'example',v[0])
