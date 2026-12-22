import numpy as np
from scipy.optimize import linprog
from math import comb
from itertools import product

def K(n,q): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
# h vars indexed (r,w): r=2..q, w=1..q-r+1? For q=7, w=1..8-r
def solve_band(p,q=7,use_rho=True):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    vars=[]
    for r in range(2,q+1):
        for w in range(1,q-r+2): # w=1..q-r+1
            vars.append((r,w))
    idx={v:i for i,v in enumerate(vars)}
    m=len(vars)
    c=np.zeros(m)
    for (r,w),i in idx.items():
        if w==q-r+1:
            c[i]-=q
        if w<=q-r:
            c[i]+=n
    const=K(n,q)-n*Lp
    A=[];b=[]
    # h_1^(w)
    def h1(w):
        return sum(p[j-1] for j in range(1,min(w,q-1)+1))-1
    # Macaulay
    for (r,w),i in idx.items():
        h1w=h1(w)
        if r==2:
            # 2 h2 <= (h1+1)h1
            row=np.zeros(m); row[i]=2; A.append(row); b.append((h1w+1)*h1w)
        else:
            row=np.zeros(m); row[i]=r
            if (r-1,w) in idx:
                row[idx[(r-1,w)]] = -(h1w+r-1)
            else:
                # h_{1}? for r-1=1 handled r=2 only; r>=3 so r-1>=2 exists
                pass
            A.append(row); b.append(0)
    # monotone in w
    for r in range(2,q+1):
        for w in range(1,q-r+1):
            row=np.zeros(m); row[idx[(r,w)]]=1; row[idx[(r,w+1)]]=-1
            A.append(row); b.append(0)
    bounds=[(0,None)]*m
    res=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=bounds,method='highs')
    if not res.success: return None,None,const
    return res.fun+const,res,const

def comps(n,k):
    if k==1: yield (n,); return
    for i in range(n+1):
        for rest in comps(n-i,k-1): yield (i,)+rest

if __name__=="__main__":
    q=7
    for n in range(2,8):
        best=(1e9,None)
        for p in comps(n,q-2): # p1..p5 sum n; p6=0
            p=list(p)+[0]
            if p[0]<1: continue
            val,res,const=solve_band(p,q)
            if val is not None and val<best[0]: best=(val,p,const)
        print("n",n,"best band lower",best[0],"p",best[1],"const",best[2] if len(best)>2 else None,flush=True)
