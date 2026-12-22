import sys, time, json
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q9base import build_model
from mylib import ineq_rows

def solve_box(m, rows, lb, ub):
    N=m['N']; TOT=len(m['c'])
    if TOT==0: return float(m['const']), np.zeros(0)
    M=len(rows)
    A=np.zeros((M,TOT)); b=np.zeros(M)
    for i,(d,ubv) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        b[i]=float(ubv)
    c=np.array([float(x) for x in m['c']])
    bounds=[(lb.get(k,0.0), ub.get(k,None)) for k in range(TOT)]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None, None
    return float(m['const'])+res.fun, res.x

def bb(m, rows, maxnodes=5000, target=-1.0, verbose=False):
    N=m['N']; TOT=len(m['c'])
    caps=[m['types'][ti][2] for ti,j in m['vars']]+[1]*m['P']
    stack=[({}, {})]
    nodes=0; leaves=0; maxd=0; best_leaf=None; nfail=0
    while stack:
        lbd, ubd = stack.pop()
        nodes+=1
        val, x = solve_box(m, rows, lbd, ubd)
        if val is None:
            # infeasible node: in float; count
            nfail+=1; leaves+=1; continue
        if val > target + 1e-7:
            leaves+=1
            if best_leaf is None or val<best_leaf: best_leaf=val
            continue
        # choose z fractional first
        cand=None; bs=0.0; kind=None
        for i in range(N, TOT):
            l=lbd.get(i,0.0); u=ubd.get(i,1.0)
            if u-l<1e-9: continue
            v=x[i]; fr=min(v-l,u-v)
            if fr>1e-6 and fr>bs:
                bs=fr; cand=i; kind='z'
        if cand is None:
            for i in range(N):
                l=lbd.get(i,0.0); u=ubd.get(i,caps[i])
                if u-l<1e-9: continue
                v=x[i]; fl=np.floor(v); ce=np.ceil(v)
                fr=min(v-fl,ce-v)
                if fr>1e-6 and v>l+1e-6 and v<u-1e-6 and fr>bs:
                    bs=fr; cand=i; kind='x'
        if cand is None:
            # all integer at LP vertex; check exact float val
            if val <= target + 1e-7:
                return ('BADINT', nodes, leaves, val, lbd, ubd)
            leaves+=1
            if best_leaf is None or val<best_leaf: best_leaf=val
            continue
        i=cand
        if kind=='z':
            stack.append((lbd, {**ubd, i:0}))
            stack.append(({**lbd, i:1}, ubd))
        else:
            v=x[i]; fl=int(np.floor(v))
            stack.append((lbd, {**ubd, i:fl}))
            stack.append(({**lbd, i:fl+1}, ubd))
        if nodes>maxnodes:
            return ('MAX', nodes, leaves, best_leaf, None, None)
    return ('OK', nodes, leaves, best_leaf, None, None)

if __name__=='__main__':
    rem=json.load(open('rem_ineq.json'))
    # skip concentrated
    rem=[r for r in rem if r[0][1:]!=(0,)*6]
    print('cases',len(rem),flush=True)
    t0=time.time(); fails=[]; totnodes=0
    for idx,(p,ls,ms,op,v) in enumerate(rem):
        p=tuple(p); lam=F(ls); mu=F(ms)
        m=build_model(p,lam,mu,bool(op),with_C=True)
        rows=list(m['rows'])+ineq_rows(m)
        r=bb(m,rows,maxnodes=4000)
        totnodes+=r[1]
        if r[0]!='OK':
            fails.append((p,ls,ms,op,r))
            print('FAIL',idx,p,ls,ms,op,r[0],r[1],r[2],r[3],flush=True)
        elif r[1]>200:
            print('ok',p,ls,ms,op,'nodes',r[1],flush=True)
    print('DONE fails',len(fails),'totnodes',totnodes,'time %.1f'%(time.time()-t0))
    json.dump([[list(x[0]),x[1],x[2],x[3],x[4][0],x[4][1]] for x in fails], open('fails_bb2.json','w'))
