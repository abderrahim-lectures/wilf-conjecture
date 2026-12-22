import numpy as np
from scipy.optimize import linprog
from math import comb

def solve_delta(q,n,stabilize=False):
    # vars lambda[r][w] for r=2..q, w=1..q-r+1
    idx={}
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            idx[(r,w)]=len(idx)
    N=len(idx)
    c=np.zeros(N)
    # Delta = n(n-1)(q-1)+ sum_r -q T_r + n sum_{w=1}^{q-r} h_r^(w) - Phi
    # T_r=h_r^(q-r+1)=lambda*B_r; h_r^w=lambda*B_r
    # constant Phi: -Phi = C(n,3)+sum_{r=4}^{q-1} C(n+r-2,r)
    Fq=comb(n,3)+sum(comb(n+r-2,r) for r in range(4,q))
    const=n*(n-1)*(q-1)+Fq
    B={}
    for r in range(2,q+1):
        Br=comb(n+r-2,r) if n+r-2>=r else 0
        B[r]=Br
        for w in range(1,q-r+2):
            coef=0
            if w<=q-r: coef+=n*Br
            if w==q-r+1: coef+=-q*Br
            c[idx[(r,w)]]=coef
    # constraints lambda<=1, lambda>=0 (bounds)
    # Macaulay: r h_r^w <= (n+r-2) h_{r-1}^w => lambda_{r,w} <= lambda_{r-1,w} (since B_r relation r B_r=(n+r-2)B_{r-1})
    A=[]; b=[]
    for (r,w),i in idx.items():
        if r-1>=2 and (r-1,w) in idx:
            # lam_rw - lam_{r-1,w} <=0
            row=np.zeros(N); row[i]=1; row[idx[(r-1,w)]]=-1
            A.append(row); b.append(0)
    # monotone w: lam_{r,w} <= lam_{r,w+1}
    for (r,w),i in idx.items():
        if (r,w+1) in idx:
            row=np.zeros(N); row[i]=1; row[idx[(r,w+1)]]=-1
            A.append(row); b.append(0)
    if stabilize:
        for (r,w),i in idx.items():
            if w>=r and (r,w+1) in idx:
                row=np.zeros(N); row[i]=1; row[idx[(r,w+1)]]=-1
                A.append(row); b.append(0)
                row=np.zeros(N); row[i]=-1; row[idx[(r,w+1)]]=1
                A.append(row); b.append(0)
    res=linprog(c,A_ub=np.array(A) if A else None,b_ub=np.array(b) if b else None,bounds=(0,1),method='highs')
    if not res.success: return None
    return const+res.fun,res.x,idx

if __name__=='__main__':
    for stab in [False,True]:
      print('stabilize',stab)
      for q in [6,7,8]:
        vals=[]
        for n in range(2,9):
            out=solve_delta(q,n,stab)
            vals.append((n,round(out[0],3) if out else None))
        print('q',q,vals)
