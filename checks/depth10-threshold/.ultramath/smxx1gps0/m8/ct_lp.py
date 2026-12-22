import itertools, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def binom(n,k):
    if k<0 or n<0 or k>n: return 0
    r=1
    for i in range(k):
        r = r*(n-i)//(i+1)
    return r

def profile_types(q, p):
    """Return list of types for profile p=(p_1,...,p_{q-1}).
    Each type: dict with r, S, n1, cap, jmin, jmax."""
    b = {}
    b[1] = p[0]-1
    for u in range(2, q):
        if p[u-1]>0:
            b[u] = p[u-1]
    levels = sorted(u for u in b if b[u]>0)
    types = []
    # enumerate multisets by recursion over levels, total size r in 2..q
    def rec(idx, cur):
        if idx==len(levels):
            r = sum(cur.values())
            if r>=2:
                S = sum(u*cur[u] for u in levels)
                n1 = cur.get(1,0)
                c1 = n1+1-r
                cap = 1
                for u in levels:
                    nu = cur[u]
                    cap *= binom(b[u]+nu-1, nu)
                jlo = max(r, S + min(0,c1))
                jhi = min(q, S + r - 1)
                if jlo <= jhi and cap>0:
                    types.append(dict(r=r,S=S,n1=n1,c1=c1,cap=cap,jlo=jlo,jhi=jhi,mult=dict(cur)))
            return
        u = levels[idx]
        # n_u from 0 to q - sum so far (limit)
        cursum = sum(cur.values())
        for nu in range(0, q-cursum+1):
            cur[u]=nu
            rec(idx+1, cur)
        cur.pop(u,None)
    rec(0,{})
    return types, b

def build_lp(q, p):
    n = sum(p)
    b = {}
    b[1] = p[0]-1
    for u in range(2,q):
        b[u]=p[u-1]
    Lp = sum((j-1)*p[j-1] for j in range(1,q))
    types, _ = profile_types(q,p)
    # variables: (ti, j)
    vars = []
    for ti,t in enumerate(types):
        for j in range(t['jlo'], t['jhi']+1):
            vars.append((ti,j))
    nv = len(vars)
    c = np.zeros(nv)
    for k,(ti,j) in enumerate(vars):
        c[k] = n*(q-j)-q
    rows = []; rhs = []
    # type caps
    for ti,t in enumerate(types):
        row = np.zeros(nv)
        for k,(tti,j) in enumerate(vars):
            if tti==ti: row[k]=1
        rows.append(row); rhs.append(t['cap'])
    # degree caps
    for r in range(2,q+1):
        row = np.zeros(nv)
        for k,(ti,j) in enumerate(vars):
            if types[ti]['r']==r: row[k]=1
        if row.any():
            rows.append(row); rhs.append(binom(n+r-2,r))
    # macaulay bands
    for w in range(1,q+1):
        h1 = sum(p[j-1] for j in range(1, min(w,q-1)+1)) - 1
        for r in range(2,q+1):
            # r h_r^{(w)} - (h1+r-1) h_{r-1}^{(w)} <= 0
            row = np.zeros(nv)
            for k,(ti,j) in enumerate(vars):
                t = types[ti]
                if t['r']==r and r <= j <= min(q, r+w-1):
                    row[k] += r
                if r>=3 and t['r']==r-1 and (r-1) <= j <= min(q, (r-1)+w-1):
                    row[k] -= (h1+r-1)
            if row.any() or r==2:
                rows.append(row); rhs.append((h1+r-1)*h1 if r==2 else 0)
    A = np.array(rows) if rows else None
    bvec = np.array(rhs) if rhs else None
    base = n*(n-1)*(q-1) - n*Lp
    return vars, types, c, A, bvec, base

def solve_ct(q,p):
    vars, types, c, A, bvec, base = build_lp(q,p)
    nv=len(vars)
    if nv==0:
        return Fraction(base), None
    res = linprog(c, A_ub=A, b_ub=bvec, bounds=(0,None), method='highs')
    assert res.success, res.message
    val = base + res.fun
    return val, res

if __name__=='__main__':
    q=int(sys.argv[1]) if len(sys.argv)>1 else 10
    n=3
    # enumerate profiles p_1>=1 sum n over q-1 levels
    profiles=[]
    def gen(rem, length, cur):
        if length==1:
            if rem>=1 or (len(cur)>0):
                profiles.append(cur+[rem])
            return
        for x in range(0 if cur else 1, rem+1):
            gen(rem-x, length-1, cur+[x])
    gen(n, q-1, [])
    print('profiles',len(profiles))
    results=[]
    for p in profiles:
        Lp=sum((j-1)*p[j-1] for j in range(1,q))
        if Lp==0: continue
        val,res=solve_ct(q,p)
        results.append((val,p))
    results.sort()
    for val,p in results[:20]:
        print(f"{float(val):10.3f} {val} p={p}")
    print('... max')
    for val,p in results[-5:]:
        print(f"{float(val):10.3f} {val} p={p}")
