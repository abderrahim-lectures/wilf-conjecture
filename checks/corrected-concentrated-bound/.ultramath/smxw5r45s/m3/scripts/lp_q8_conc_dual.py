import numpy as np
from scipy.optimize import linprog
from math import comb
from fractions import Fraction as F

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def vars_list(q):
    return [(j,r) for r in range(2,q+1) for j in range(r,q+1)]

def build(q,n,use_scale=True):
    vs=vars_list(q); idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    c=np.array([float(n*(q-j)-q) for (j,r) in vs])
    rows=[]  # (label, dict, ub)
    for r in range(2,q+1):
        d={idx[(j,r)]:1 for j in range(r,q+1)}
        rows.append((('T',r),d,B(n,r)))
    h1=n-1
    for w in range(1,q+1):
        H1=h1
        for r in range(2,q+1):
            d={}
            for j in range(r,min(q,r+w-1)+1):
                d[idx[(j,r)]]=d.get(idx[(j,r)],0)+r
            if r==2:
                if d: rows.append((('M',r,w),d,(H1+1)*H1))
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    d[idx[(j,r-1)]]=d.get(idx[(j,r-1)],0)-(H1+r-1)
                if d: rows.append((('M',r,w),d,0))
    if use_scale:
        for r in range(2,q+1):
            for u in range(r,q+1):
                for k in range(2,q//r+1):
                    if k*(u-1)+1>q:
                        d={idx[(u,r)]:1}
                        for j in range(k*r,q+1):
                            d[idx[(j,k*r)]]=d.get(idx[(j,k*r)],0)+1
                        rows.append((('S',r,u,k),d,B(n,k*r)))
    A=np.zeros((len(rows),N)); b=np.zeros(len(rows))
    for i,(lab,d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=v
        b[i]=ub
    return vs,idx,c,rows,A,b

def solve(q,n):
    vs,idx,c,rows,A,b=build(q,n)
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*len(vs),method='highs')
    S=K(q,n)+res.fun
    print('n',n,'Smin',S,'status',res.status)
    y=res.ineqlin.marginals
    print(' dual nonzero rows:')
    for i,lab in enumerate([r[0] for r in rows]):
        if abs(y[i])>1e-9:
            print('  ',lab,'y=',y[i],'ub=',b[i])
    print(' primal nonzero:')
    for i,v in enumerate(res.x):
        if v>1e-8: print('  ',vs[i],v)
    return res

if __name__=='__main__':
    q=8
    for n in range(3,9):
        solve(q,n)
