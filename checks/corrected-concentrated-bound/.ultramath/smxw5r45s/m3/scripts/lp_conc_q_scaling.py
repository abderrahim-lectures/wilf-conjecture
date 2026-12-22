import numpy as np
from scipy.optimize import linprog
from math import comb

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def build(q,n,scale='h'):
    vs=[(j,r) for r in range(2,q+1) for j in range(r,min(q,2*r-1)+1)]
    idx={v:i for i,v in enumerate(vs)}; N=len(vs)
    c=np.array([float(n*(q-j)-q) for (j,r) in vs])
    rows=[]
    for r in range(2,q+1):
        d={idx[(j,r)]:1 for j in range(r,min(q,2*r-1)+1)}
        rows.append((d,B(n,r)))
    for r in range(2,q+1):
        for w in range(1,q-r+2):
            d={}
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: d[idx[(j,r)]]=d.get(idx[(j,r)],0)+r
            if r==2:
                if d: rows.append((d,(n-1+1)*(n-1)))
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    if (j,r-1) in idx: d[idx[(j,r-1)]]=d.get(idx[(j,r-1)],0)-(n+r-2)
                if d: rows.append((d,0))
    if scale!='none':
        for r in range(2,q+1):
            for u in range(r,min(q,2*r-1)+1):
                if (u,r) not in idx: continue
                for k in range(1,q//r+1):
                    hmax=q-k*r
                    for h in range(0,hmax+1):
                        if scale=='h0' and h>0: continue
                        if k*u+h-k+1>q:
                            s=k*r+h
                            d={idx[(u,r)]:1}
                            for j in range(s,min(q,2*s-1)+1):
                                if (j,s) in idx: d[idx[(j,s)]]=d.get(idx[(j,s)],0)+1
                            rows.append((d,B(n,s)))
    A=np.zeros((len(rows),N)); b=np.zeros(len(rows))
    for i,(d,ub) in enumerate(rows):
        for kk,v in d.items(): A[i,kk]=v
        b[i]=ub
    return vs,c,rows,A,b

def solve(q,n,scale='h'):
    vs,c,rows,A,b=build(q,n,scale)
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*len(vs),method='highs')
    return K(q,n)+res.fun, res

if __name__=='__main__':
    for q in [8,9,10,11,12]:
        for scale in ['h0','h']:
            vals=[]
            for n in range(2,min(q,12)+1):
                S,res=solve(q,n,scale)
                vals.append((n,round(S,6)))
            print('q',q,'scale',scale,vals)
