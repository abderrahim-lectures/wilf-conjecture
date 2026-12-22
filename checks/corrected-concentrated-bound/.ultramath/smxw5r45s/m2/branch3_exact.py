import sys, json, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q8model import build_model
import add_ineq as AI

def ext_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def solve_float(m, rows, fixed):
    N=m['N']; TOT=m['TOT']; c=np.array([float(x) for x in m['c']])
    M=len(rows)
    A=np.zeros((M,TOT)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    bounds=[(0,None)]*TOT
    for z,val in fixed.items(): bounds[N+z]=(val,val)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=bounds,method='highs')
    if not res.success: return None,None
    return float(m['const'])+res.fun,res

def rat(y):
    return F(float(y)).limit_denominator(10**9)

def extract_dual(m, rows, fixed, res):
    # fixed z variables are removed: for rows, substitute z values and omit fixed columns
    N=m['N']; TOT=m['TOT']
    fixed_vars={N+z for z in fixed}
    keep=[i for i in range(TOT) if i not in fixed_vars]
    pos={old:new for new,old in enumerate(keep)}
    # We'll return list of (ri, Fraction y) with y from marginals (<=0)
    yp=[]
    marg=res.ineqlin.marginals
    for ri in range(len(rows)):
        y=marg[ri]
        if y < -1e-11:
            yp.append([ri,str(rat(y))])
    return yp

def verify_leaf(m, rows, fixed, yp):
    N=m['N']; TOT=m['TOT']
    fixed_vars={N+z for z in fixed}
    # compute rhs adjusted and accumulated dual on kept variables
    M=len(rows)
    acc=[F(0)]*TOT
    dualobj=F(0)
    for ri,ys in yp:
        y=F(ys)
        if y>0: return None,('sign',ri)
        d,ub=rows[ri]
        rhs=F(ub)
        for old,v in d.items():
            if old in fixed_vars:
                rhs-=F(v)*F(fixed[old-N])
        dualobj+=y*rhs
        for old,v in d.items():
            if old not in fixed_vars:
                acc[old]+=F(v)*y
    for old in range(TOT):
        if old in fixed_vars: continue
        if acc[old] > F(m['c'][old]):
            return None,('infeas',old,acc[old],m['c'][old])
    return F(m['const'])+dualobj,None

def build_tree(p,lam,mu,op,target=F(-1),maxnodes=5000):
    m=build_model(p,lam,mu,op,with_C=True)
    rows=ext_rows(m)
    N=m['N']; P=m['P']
    nodes=[0]
    def rec(fixed):
        nodes[0]+=1
        if nodes[0]>maxnodes: raise RuntimeError('maxnodes')
        lb,res=solve_float(m,rows,fixed)
        if lb is None: raise RuntimeError('LP fail')
        if lb >= float(target):
            yp=extract_dual(m,rows,fixed,res)
            vl,err=verify_leaf(m,rows,fixed,yp)
            if err:
                # rationalize retry with denominators
                ok=False
                marg=res.ineqlin.marginals
                for den in [10**4,10**5,10**6,10**7,10**8,10**9]:
                    yp2=[[ri,str(F(float(marg[ri])).limit_denominator(den))] for ri in range(len(rows)) if marg[ri]<-1e-11]
                    vl,err=verify_leaf(m,rows,fixed,yp2)
                    if not err: yp=yp2; ok=True; break
                if not ok:
                    print('leaf exact fail',p,lam,mu,op,fixed,err,lb); return None
            if vl<=target:
                # float said >= target but exact <= target; need branch further
                pass
            else:
                return ['LEAF',yp,str(vl)]
        # choose branch z: fractional in solution if any, else any unfixed
        frac=None
        for z in range(P):
            if z not in fixed:
                val=res.x[N+z]
                if 1e-6<val<1-1e-6:
                    frac=z; break
        if frac is None:
            for z in range(P):
                if z not in fixed:
                    frac=z; break
        if frac is None:
            # all z fixed/integral, still exact <= target
            print('unresolved integer leaf',p,lam,mu,op,fixed,lb); return None
        t0=rec({**fixed,frac:0}); t1=rec({**fixed,frac:1})
        if t0 is None or t1 is None: return None
        return ['BRANCH',frac,[t0,t1]]
    tree=rec({})
    return tree,nodes[0],m['const']

def verify_tree(m,tree,fixed=None,target=F(-1)):
    fixed=fixed or {}
    if tree is None: return None
    if tree[0]=='LEAF':
        yp=[(int(i),F(s)) for i,s in tree[1]]
        return verify_leaf(m, ext_rows(m), fixed, tree[1])[0]
    z=tree[1]; ch=tree[2]
    l0=verify_tree(m,ch[0],{**fixed,z:0},target)
    l1=verify_tree(m,ch[1],{**fixed,z:1},target)
    return min(l0,l1) if l0 is not None and l1 is not None else None

if __name__=='__main__':
    cases=[((4,1,0,0,0,0),F(0),F(1,7),True),
           ((3,1,0,0,0,0),F(0),F(1,7),True),
           ((5,1,0,0,0,0),F(0),F(1,7),True)]
    out={}
    for p,lam,mu,op in cases:
        t,nodes,const=build_tree(p,lam,mu,op)
        if t is None:
            print('FAILED tree',p); continue
        # verify
        m=build_model(p,lam,mu,op,with_C=True)
        lb=verify_tree(m,t)
        print(p,'nodes',nodes,'verified lb',lb,'float?',flush=True)
        out[str(p)]={'tree':t,'lb':str(lb)}
    json.dump(out,open('branch3_certs.json','w'))
