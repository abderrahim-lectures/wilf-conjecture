import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m1/scripts')
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from q8model import build_model
import add_ineq as AI

def extended_rows(m):
    return list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)

def solve_float_ext(m, rows=None):
    if rows is None: rows=extended_rows(m)
    N=m['N']
    c=np.array([float(x) for x in m['c']])
    M=len(rows)
    A=np.zeros((M,N)); bb=np.zeros(M)
    for i,(d,ub) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        bb[i]=float(ub)
    res=linprog(c,A_ub=A,b_ub=bb,bounds=[(0,None)]*N,method='highs')
    return res,rows

def verify_dual_exact(m, rows, ypairs, target=F(-1)):
    # ypairs list (ri, y) with y<=0
    acc=[F(0)]*m['N']
    dualobj=F(0)
    for ri,y in ypairs:
        y=F(y)
        if y>0: return None,'y>0'
        d,ub=rows[ri]
        dualobj+=y*F(ub)
        for k,v in d.items(): acc[k]+=F(v)*y
    for k in range(m['N']):
        if acc[k]>F(m['c'][k]): return None,('infeas',k,acc[k],m['c'][k])
    return F(m['const'])+dualobj,None

def rationalize(ypairs):
    out=[]
    for ri,y in ypairs:
        if abs(y)>1e-11:
            out.append((ri,F(float(y)).limit_denominator(10**9)))
    return out

# test on concentrated n=3..8 all cells
mintot=None; fails=0; total=0
for n in range(2,9):
    p=(n,0,0,0,0,0)
    for cell in [(F(a,b),F(c,d),op) for op in [False,True] for (a,b,c,d) in []]:
        pass
    from q8model import cell_list
    for lam,mu,op in cell_list():
        m=build_model(p,lam,mu,op,with_C=False)
        res,rows=solve_float_ext(m)
        total+=1
        if not res.success:
            print('LP fail',n,lam,mu,op); fails+=1; continue
        lbfloat=float(m['const'])+res.fun
        ypairs=[(i,res.ineqlin.marginals[i]) for i in range(len(rows)) if res.ineqlin.marginals[i]<-1e-11]
        yq=rationalize(ypairs)
        lb,err=verify_dual_exact(m,rows,yq)
        if err:
            # try smaller denominators / scale
            ok=False
            for den in [10**3,10**4,10**5,10**6,10**7,10**8]:
                yq2=[(ri,F(float(y)).limit_denominator(den)) for ri,y in ypairs]
                lb2,err2=verify_dual_exact(m,rows,yq2)
                if not err2: lb=lb2; err=None; ok=True; break
            if not ok:
                fails+=1
                if fails<5: print('exact fail',n,lam,mu,op,'lbfloat',lbfloat,'err',err)
                continue
        if lb<=F(-1):
            print('WEAK',n,lam,mu,op,lb,lbfloat)
        if mintot is None or lb<mintot[0]: mintot=(lb,n,lam,mu,op,lbfloat)
print('total',total,'fails',fails,'min',mintot)
