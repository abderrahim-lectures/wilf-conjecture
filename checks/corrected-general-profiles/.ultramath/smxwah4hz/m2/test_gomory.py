import sys,time
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from sqrtree_test import NodeModel
import highspy, numpy as np
from scipy.sparse import csc_matrix, vstack, csr_matrix

def solve_highs(rows,N,c,const):
    M=len(rows)
    # build sparse matrix
    rr=[]; cc=[]; vv=[]
    for i,(d,ub) in enumerate(rows):
        for j,v in d.items():
            rr.append(i); cc.append(j); vv.append(float(v))
    A=csc_matrix((vv,(rr,cc)),shape=(M,N))
    lp=highspy.HighsLp()
    lp.num_col_=N; lp.num_row_=M
    lp.col_cost_=np.array([float(x) for x in c])
    lp.col_lower_=np.zeros(N); lp.col_upper_=np.array([1e30]*N)
    lp.row_lower_=np.array([-1e30]*M); lp.row_upper_=np.array([float(ub) for d,ub in rows])
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=A.indptr.astype(np.int32)
    lp.a_matrix_.index_=A.indices.astype(np.int32)
    lp.a_matrix_.value_=A.data
    h=highspy.Highs(); h.setOptionValue('output_flag',False)
    h.passModel(lp); h.run()
    sol=h.getSolution(); obj=h.getObjectiveValue()
    basis=h.getBasis()
    return h, A, obj+float(const), np.array(sol.col_value), basis

def gomory_cuts(A,b,basis,status, xval, maxcuts=20):
    # A dense? use numpy dense for simplicity
    M,N=A.shape
    Ad=A.toarray()
    bv=np.array([float(v) for v in b])
    # columns indices: 0..N-1 x, N..N+M-1 slacks
    basic=[]
    for j in range(N):
        if int(basis.col_status[j])==1: # kBasic
            basic.append(('x',j))
    for i in range(M):
        if int(basis.row_status[i])==1:
            basic.append(('s',i))
    if len(basic)!=M:
        return [],('basic count',len(basic),M,[int(z) for z in basis.col_status],[int(z) for z in basis.row_status])
    B=np.zeros((M,M))
    for k,(typ,idx) in enumerate(basic):
        if typ=='x': B[:,k]=Ad[:,idx]
        else: B[idx,k]=1.0
    try:
        Binv=np.linalg.inv(B)
    except Exception as e:
        return [],('inv fail',str(e))
    beta=Binv@bv
    # nonbasic original x and slacks
    basicx=set(idx for typ,idx in basic if typ=='x')
    basics=set(idx for typ,idx in basic if typ=='s')
    nonbasicx=[j for j in range(N) if j not in basicx]
    nonbasics=[i for i in range(M) if i not in basics]
    cuts=[]
    for k,(typ,idx) in enumerate(basic):
        bk=beta[k]
        fr=bk-np.floor(bk)
        if fr<1e-7 or fr>1-1e-7: continue
        # tableau coeffs for nonbasic original x
        # a_j = (Binv @ A[:,j])[k]
        acoef={}
        for j in nonbasicx:
            a=Binv[k]@Ad[:,j]
            f=a-np.floor(a)
            if abs(f)>1e-9: acoef[j]=f
        # nonbasic slack coeff c_i = Binv[k,i]
        scoeff={}
        for i in nonbasics:
            c=Binv[k,i]
            f=c-np.floor(c)
            if abs(f)>1e-9: scoeff[i]=f
        # expanded: sum_j (f_xj - sum_i f_si A_ij) x_j >= fr - sum_i f_si b_i
        d={}
        for j in nonbasicx:
            d[j]=acoef.get(j,0.0)
        for i,fs in scoeff.items():
            for j in range(N):
                if Ad[i,j]!=0:
                    d[j]=d.get(j,0.0)-fs*Ad[i,j]
        rhs=fr - sum(fs*bv[i] for i,fs in scoeff.items())
        # inequality sum d_j x_j >= rhs -> -d x <= -rhs
        d2={j:-v for j,v in d.items() if abs(v)>1e-9}
        cuts.append((d2,-rhs))
        if len(cuts)>=maxcuts: break
    return cuts,None

if __name__=='__main__':
    p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4]))
    nm=NodeModel(p,lam,mu,op)
    rows=list(nm.base_rows); N=nm.N
    # convert rows to float/F constraints; all integer
    for it in range(15):
        h,A,val,x,basis=solve_highs(rows,N,nm.m['c'],nm.m['const'])
        print('iter',it,'M',len(rows),'val',val,'xfrac',sum(1 for v in x if abs(v-round(v))>1e-6),flush=True)
        if val>=-1+1e-7: break
        cuts,err=gomory_cuts(A,[ub for d,ub in rows],basis,None,x,maxcuts=20)
        if err: print('err',err); break
        viols=[sum(float(v)*x[j] for j,v in d.items())-float(ub) for d,ub in cuts]
        print(' cuts',len(cuts),'maxviol',max(viols) if viols else None,flush=True)
        if not cuts: break
        for d,ub in cuts:
            rows.append(({j:F(v) for j,v in d.items()},F(ub)))
