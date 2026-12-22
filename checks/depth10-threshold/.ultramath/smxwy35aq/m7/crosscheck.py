#!/usr/bin/env python3
import sys, random
from fractions import Fraction as F
sys.path.insert(0,'.')
import certlib as C
import verify_all as V
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0,REPO+'/research/corrected-general-q10/m6_ext/scripts')
import model_all as MA
sys.path.insert(0,REPO+'/research/corrected-q1112')
import model_free as MF
sys.path.insert(0,REPO+'/research/corrected-general-q10/q11_q12')
import models_Q as MQ

def solve_orig_MA(model):
    from gen_q_certs import solve_float
    return solve_float(model)

def solve_MF(model):
    import numpy as np, highspy
    from scipy.sparse import csr_matrix
    rows=model['rows']; N=model['N']; nrow=len(rows)
    if N==0: return float(model['const'])
    data=[];ri=[];ci=[];ub=np.zeros(nrow)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): ri.append(i); ci.append(k); data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nrow,N)).tocsc(); c=np.array([float(x) for x in model['c']])
    lp=highspy.HighsLp(); lp.num_col_=N; lp.num_row_=nrow; lp.col_cost_=c
    lp.col_lower_=np.zeros(N); lp.col_upper_=np.full(N,1e30)
    lp.row_lower_=np.full(nrow,-1e30); lp.row_upper_=ub
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=A.indptr.astype(np.int32); lp.a_matrix_.index_=A.indices.astype(np.int32); lp.a_matrix_.value_=A.data
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.passModel(lp); h.run()
    return float(model['const'])+float(h.getObjectiveValue())

def main():
    random.seed(12345)
    tests=[]
    q=11
    for p in [(1,10,0,0,0,0,0,0,0,0),(1,3,1,0,1,1,0,0,0,0),(6,1,0,0,0,0,0,0,0,0),(1,0,0,0,0,0,0,0,9,0),(4,6,0,0,0,0,0,0,0,0)]:
        tests.append((11,p))
    q=12
    for p in [(1,11,0,0,0,0,0,0,0,0,0),(4,7,0,0,0,0,0,0,0,0,0),(1,2,1,0,0,1,1,0,0,0,0),(2,0,0,0,0,0,0,0,0,9,0),(3,9,0,0,0,0,0,0,0,0,0)]:
        tests.append((12,p))
    # add random profiles
    for q in (11,12):
        n=q
        for _ in range(5):
            p=[0]*(q-1); p[0]=1
            for __ in range(n-1):
                j=random.randrange(0,q-2); p[j]+=1
            tests.append((q,tuple(p)))
    cells_check={11:[F(0),F(1,10),F(3,5),F(7,8),F(10,11)],12:[F(0),F(1,11),F(5,8),F(8,9),F(11,12)]}
    n_ok=0
    for q,p in tests:
        # compare free model value with MF
        mf=C.build_model(p,q,free=True)
        vf,_=C.solve_float(mf)
        m2=MF.build_free(p[:-1],q)
        v2=solve_MF(m2)
        if abs(vf-v2)>1e-6:
            print('FREE MISMATCH',q,p,vf,v2); sys.exit(1)
        # compare analytic U's with direct type enumeration from model_all
        cache=MA.build_all  # use model_all build? need profile_cache
        n_ok+=1
    # cell model comparison on selected cells
    for q,p in tests:
        for lam in cells_check[q]:
            # pick a cell in cell_list containing lam point
            cell=[c for c in MA.cell_list(q) if c[0]==lam and not c[2]]
            if not cell:
                cell=[c for c in MA.cell_list(q) if c[0]<=lam<=c[1]]
            if not cell: continue
            a,b,op=cell[0]
            m1=MA.build_all(p,a,b,op,q)
            m2=C.build_model(p,q,free=False,lam=a,mu=b,is_open=op)
            v1,_=solve_orig_MA(m1); v2,_=C.solve_float(m2)
            if abs(v1-v2)>1e-5:
                print('CELL MISMATCH',q,p,a,b,op,v1,v2); sys.exit(1)
    # analytic U comparison using model_all profile_cache candidates (types)
    for q,p in tests:
        cache=MQ.profile_cache(p[:-1],q)
        Up={j:0 for j in range(2,q+1)}
        for (r,cntt,cap,S,c1) in cache['cand']:
            lo=max(r,S+min(0,c1),2); hi=min(q,S+r-1)
            if lo<=hi:
                for j in range(lo,hi+1):
                    if j in Up: Up[j]+=cap
        Uqm1,Uq,Lp=V.free_caps(q,p)
        if (Uqm1,Uq)!=(Up[q-1],Up[q]):
            print('U MISMATCH',q,p,(Uqm1,Uq),(Up[q-1],Up[q])); sys.exit(1)
    print('CROSSCHECK PASSED',len(tests),'profiles')
if __name__=='__main__': main()
