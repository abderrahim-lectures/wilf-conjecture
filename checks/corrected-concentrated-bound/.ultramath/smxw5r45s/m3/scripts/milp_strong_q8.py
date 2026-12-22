import sys, time, numpy as np
sys.path.insert(0,'scripts')
from lp_q8_general import *
from fractions import Fraction as F
from scipy.optimize import milp, LinearConstraint, Bounds

def build_milp_strong(q,n,p,lam,mu,op):
    m=build_model(q,n,p,lam,mu,op,use_scale=True,use_C=True)
    N0=m['N']; P=len(m['pairs']); TOT=m['TOT']
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    S0=F(Kfun(q,n)-n*Lp)
    c=np.array([float(F(x)-lam) if i<N0 else 0.0 for i,x in enumerate(m['c_exact'])])
    rows=m['rows']; A=np.zeros((len(rows),TOT)); ub=np.zeros(len(rows))
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): A[i,k]=float(v)
        ub[i]=float(u)
    integrality=np.zeros(TOT); integrality[N0:]=1
    lb=np.zeros(TOT); ubv=np.full(TOT,np.inf); ubv[N0:]=1
    return S0,c,A,ub,integrality,lb,ubv,m

if __name__=='__main__':
    n=int(sys.argv[1]); q=8; t0=time.time(); worst=[]
    for p in profiles(n,q,pq_zero=True):
        for lam,mu,op in cell_list(q):
            S0,c,A,ub,integrality,lb,ubv,m=build_milp_strong(q,n,p,lam,mu,op)
            if len(c)==0:
                S=S0
            else:
                res=milp(c,integrality=integrality,bounds=Bounds(lb,ubv),constraints=LinearConstraint(A,-np.inf,ub),options={'time_limit':30})
                if not res.success:
                    print('FAIL',p,lam,mu,op,res.message); continue
                S=float(S0)+res.fun
            if S < -1e-6:
                worst.append((S,p,str(lam),str(mu),op))
    worst.sort(key=lambda x:x[0])
    print('n',n,'strong MILP negative cases',len(worst),'time',round(time.time()-t0,1))
    for x in worst[:20]: print('  ',x)
