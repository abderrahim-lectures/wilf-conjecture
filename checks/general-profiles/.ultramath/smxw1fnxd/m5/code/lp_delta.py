import itertools, numpy as np
from math import comb
from scipy.optimize import linprog
from code.ns import Phi, Bfun

def solve_delta(q, p):
    # p dict/list p[1..q-1], p_1>=1
    n = sum(p[1:q])
    # variables beta[j][r], 2<=r<=j<=q
    vars=[]
    idx={}
    for r in range(2,q+1):
        for j in range(r,q+1):
            idx[(j,r)]=len(vars); vars.append((j,r))
    Nv=len(vars)
    if Nv==0:
        const = n*(n-1)*(q-1) - Phi(q,n)
        return const, None
    def h1(w):
        return sum(p[j] for j in range(1,min(w,q-1)+1)) - 1
    def hvec(w,r):
        # coefficient vector for h_r^(w)
        c=np.zeros(Nv)
        for j in range(r, min(q, r+w-1)+1):
            c[idx[(j,r)]] += 1
        return c
    # objective: Delta = n(n-1)(q-1) - Phi + sum_r(-q T_r + n sum_{w=1}^{q-r} h_r^(w))
    c=np.zeros(Nv)
    for r in range(2,q+1):
        for j in range(r,q+1):
            c[idx[(j,r)]] += -q
        for w in range(1, q-r+1):
            c += n*hvec(w,r)
    const = n*(n-1)*(q-1) - Phi(q,n)
    A=[]; b=[]
    # sumset caps T_r <= B_r
    for r in range(2,q+1):
        row=np.zeros(Nv)
        for j in range(r,q+1):
            row[idx[(j,r)]] += 1
        A.append(row); b.append(Bfun(n,r))
    # Macaulay r h_r^(w) <= (h1(w)+r-1) h_{r-1}^(w)
    for w in range(1,q):
        hw=h1(w)
        if hw < 0: hw = 0
        for r in range(2,q+1):
            if r == 2:
                row = 2*hvec(w,2)
                A.append(row); b.append((hw+1)*hw)
            else:
                row = r*hvec(w,r) - (hw+r-1)*hvec(w,r-1)
                A.append(row); b.append(0.0)
    res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(0,None)]*Nv, method='highs')
    if not res.success:
        return None, res.message
    return const + res.fun, res.x

if __name__=="__main__":
    for q in [5,6,7,8]:
        worst=None
        cnt=0
        for n in range(2, min(q+4, 10)):
            # compositions p_1..p_{q-1} sum n, p_1>=1
            def comps(total, parts, prefix=[]):
                if parts==1:
                    yield prefix+[total]; return
                for v in range(0,total+1):
                    yield from comps(total-v, parts-1, prefix+[v])
            for comp in comps(n, q-1):
                if comp[0]<1: continue
                p=[0]+comp+[0]  # indices 1..q-1
                val,x = solve_delta(q,p)
                cnt+=1
                if val is not None and (worst is None or val < worst[0]):
                    worst=(val, n, tuple(comp))
        print("q",q,"profiles",cnt,"worst Delta",worst)
