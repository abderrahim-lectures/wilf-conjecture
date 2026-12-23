from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from fractions import Fraction as F

def min_conc(q,n):
    # variables h[r][w] for r=2..q, w=1..q-r+1 (1-indexed)
    # plus T_r = h[r][q-r+1] is just that var
    idx={}
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            idx[(r,w)]=len(idx)
    N=len(idx)
    B={r:comb(n+r-2,r) for r in range(1,q+1)}
    def h1(w): return n-1
    c=np.zeros(N)
    for r in range(2,q+1):
        W=q-r+1
        for w in range(1,W+1):
            coef = n if w<=q-r else 0
            if w==W: coef -= q   # T_r
            c[idx[(r,w)]] = coef
    const = n*(n-1)*(q-1)
    rows=[]; lbs=[]; ubs=[]
    def add(d,lb,ub):
        row=np.zeros(N)
        for k,v in d.items(): row[k]=v
        rows.append(row); lbs.append(lb); ubs.append(ub)
    # bounds 0<=h<=B_r
    for (r,w),i in idx.items():
        add({i:1},0,B[r])
    # monotone h[r][w]<=h[r][w+1]
    for r in range(2,q+1):
        for w in range(1,q-r+1):
            add({idx[(r,w+1)]:1, idx[(r,w)]:-1},0,np.inf)
    # Macaulay r h_r(w) <= (n+r-2) h_{r-1}(w) for r>=2, w<=q-r+1; for r=2 uses h1=n-1
    for r in range(2,q+1):
        W=q-r+1
        for w in range(1,W+1):
            if r==2:
                add({idx[(2,w)]:2}, -np.inf, (n+0)*h1(w))
            else:
                if w <= q-(r-1)+1:
                    add({idx[(r,w)]:r, idx[(r-1,w)]:-(n+r-2)}, -np.inf, 0)
                else:
                    # h_{r-1}(w) at w=W_{r-1}+1=q-r+2: does row r-1 exist?
                    # row r-1 width q-r+2, so w<=q-r+1 always <= width. ok
                    pass
    A=np.array(rows)
    res=milp(c, integrality=np.ones(N), bounds=Bounds(np.zeros(N), np.array([B[r] for (r,w),i in sorted(idx.items(), key=lambda kv: kv[1])])), constraints=LinearConstraint(A,np.array(lbs),np.array(ubs)))
    # fix bounds separately better
    return None

# redo cleanly
def min_conc2(q,n):
    idx={}
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            idx[(r,w)]=len(idx)
    N=len(idx)
    B={r:comb(n+r-2,r) for r in range(1,q+1)}
    c=np.zeros(N)
    for r in range(2,q+1):
        W=q-r+1
        for w in range(1,W+1):
            coef = n if w<=q-r else 0
            if w==W: coef -= q
            c[idx[(r,w)]] = coef
    const = n*(n-1)*(q-1)
    rows=[]; lbs=[]; ubs=[]
    def add(d,lb,ub):
        row=np.zeros(N)
        for k,v in d.items(): row[k]=v
        rows.append(row); lbs.append(lb); ubs.append(ub)
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            add({idx[(r,w)]:1},0,B[r])
        for w in range(1,q-r+1):
            add({idx[(r,w+1)]:1, idx[(r,w)]:-1},0,np.inf)
    for r in range(2,q+1):
        W=q-r+1
        for w in range(1,W+1):
            if r==2:
                add({idx[(2,w)]:2}, -np.inf, n*(n-1))
            else:
                add({idx[(r,w)]:r, idx[(r-1,w)]:-(n+r-2)}, -np.inf, 0)
    A=np.array(rows)
    lbv=np.array([0.0 if (l==0) else l for l in lbs],dtype=float)
    ubv=np.array([np.inf if not np.isfinite(u) else u for u in ubs],dtype=float)
    res=milp(c, integrality=np.ones(N), bounds=Bounds(np.zeros(N), np.full(N,np.inf)), constraints=LinearConstraint(A,lbv,ubv))
    return const + res.fun, res.x, idx, res.message

for q in [4,5,6,7,8]:
    for n in [4]:
        val,x,idx,msg=min_conc2(q,n)
        print('q',q,'n',n,'min F over integer arrays =',val, 'const=',n*(n-1)*(q-1), msg)
        # print nonzero
        print({k:int(round(x[i])) for k,i in idx.items() if x[i]>1e-9})
