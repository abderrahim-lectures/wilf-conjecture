import sys, time, json
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q9base import build_model, cell_list, Kfun
import ineq9 as AI

def build_arrays(model, extra_rows=None):
    rows = list(model['rows']) + (extra_rows or [])
    N = model['N']; M = len(rows)
    A = np.zeros((M, N)); b = np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k] = float(v)
        b[i] = float(ub)
    c = np.array([float(x) for x in model['c']])
    return A, b, c, float(model['const']), rows

def solve(A,b,c,const,bounds):
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
    if not res.success: return None, None
    return const + res.fun, res

def bb_x(model, extra_rows=None, maxnodes=20000, target=-1.0, verbose=False):
    N = model['N']
    A,b,c,const,rows = build_arrays(model, extra_rows)
    caps = [model['types'][ti][2] for ti,j in model['vars']]
    stack = [({}, {})]  # lb, ub
    nodes = 0; leaves = 0; maxd = 0
    best_leaf = None
    while stack:
        lbd, ubd = stack.pop()
        nodes += 1
        bounds = []
        for k in range(N):
            l = lbd.get(k, 0); u = ubd.get(k, caps[k])
            bounds.append((l,u))
        val, res = solve(A,b,c,const,bounds)
        if val is None:
            leaves += 1; continue
        if val > target + 1e-7:
            leaves += 1
            if best_leaf is None or val < best_leaf: best_leaf = val
            continue
        x = res.x
        # choose fractional x most fractional
        cand = None; bs = 0
        for k in range(N):
            l = lbd.get(k,0); u = ubd.get(k, caps[k])
            v = x[k]
            if u - l < 1e-9: continue
            fl = np.floor(v); ce = np.ceil(v)
            fr = min(v-fl, ce-v)
            if fr > 1e-6 and v > l + 1e-6 and v < u - 1e-6:
                if fr > bs: bs = fr; cand = k
        if cand is None:
            # no fractional variable; LP optimum attained at integer point? check
            # could be fractional at bound where bound is integer, so all integer
            leaves += 1
            if best_leaf is None or val < best_leaf: best_leaf = val
            continue
        k = cand; v = x[k]; fl = int(np.floor(v))
        # branch x <= fl and x >= fl+1
        stack.append((lbd, {**ubd, k: fl}))
        stack.append(({**lbd, k: fl+1}, ubd))
        if nodes > maxnodes:
            return ('MAX', nodes, leaves, best_leaf)
    return ('OK', nodes, leaves, best_leaf)

if __name__ == '__main__':
    cases = [
        ((2,1,0,0,0,0,0), '0','1/8',1),
        ((2,1,0,0,0,0,0), '1/8','1/8',0),
        ((1,2,0,0,0,0,0), '2/5','3/7',1),
        ((1,2,0,0,0,0,0), '3/7','3/7',0),
        ((3,1,0,0,0,0,0), '0','1/8',1),
        ((3,1,0,0,0,0,0), '0','0',0),
        ((4,1,0,0,0,0,0), '0','1/8',1),
        ((5,1,0,0,0,0,0), '0','1/8',1),
        ((1,1,1,0,0,0,0), '3/4','4/5',1),
    ]
    for p,ls,ms,op in cases:
        lam=F(ls); mu=F(ms)
        m = build_model(p,lam,mu,bool(op),with_C=False)
        t0=time.time(); r = bb_x(m, maxnodes=3000); dt=time.time()-t0
        print(p,ls,ms,op,'N',m['N'],'->',r,'time %.2f'%dt, flush=True)
