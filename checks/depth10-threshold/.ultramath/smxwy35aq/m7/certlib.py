#!/usr/bin/env python3
"""Certificate library for residual q=11/12 base relaxation.

Exact Fraction arithmetic in all verification assertions.
Aggregated model: types with equal (r,lo,hi) window are pooled.
"""
from fractions import Fraction as F
from math import comb
import numpy as np
import highspy
from scipy.sparse import csr_matrix

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)
def Phi(q,n): return n*n - comb(n+q-2,q-1)
def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Kfun(q,n): return n*(n-1)*(q-1) + comb(n+q-2,q-1) - n*n

def multiset_count(b,k):
    if k==0: return 1
    if b<=0: return 0
    return comb(b+k-1,k)

def cap_dp(q,b,maxk=None,maxS=None):
    if maxk is None: maxk=q
    if maxS is None: maxS=3*q+2
    dp=[[0]*(maxS+1) for _ in range(maxk+1)]
    dp[0][0]=1
    for u,bv in sorted(b.items()):
        if u<2 or bv<=0: continue
        ndp=[row[:] for row in dp]
        for k in range(maxk+1):
            row=dp[k]
            for S in range(maxS+1):
                cur=row[S]
                if not cur: continue
                maxn=min(maxk-k,(maxS-S)//u)
                for nn in range(1,maxn+1):
                    ndp[k+nn][S+u*nn]+=cur*comb(bv+nn-1,nn)
        dp=ndp
    return dp

def cell_list(q):
    pts=sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
    out=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        out.append((a,a,False)); out.append((a,b,True))
    return out

def build_model(p,q,free=False,lam=None,mu=None,is_open=False):
    p=tuple(p); n=sum(p)
    assert len(p)==q-1
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b1=p[0]-1
    b={j:p[j-1] for j in range(2,q) if p[j-1]>0}
    dp=cap_dp(q,b)
    groups={}
    for r in range(2,q+1):
        for k in range(0,r+1):
            n1=r-k
            ways1=multiset_count(b1,n1)
            if ways1==0: continue
            S2max=min(len(dp[0])-1, 3*q+2)
            for S2 in range(0,S2max+1):
                c2=dp[k][S2] if k<=q else 0
                if not c2: continue
                cap=ways1*c2
                S=S2+n1
                c1=n1+1-r
                if free:
                    lo=max(r, S+min(0,c1), 2); hi=min(q, S+r-1)
                else:
                    tmin=S+(ffloor(F(c1)*lam) if c1>=0 else ffloor(F(c1)*mu))
                    tmax=S+r-1-ffloor(F((r-1))*lam)
                    lo=max(r,tmin,2); hi=min(q,tmax)
                if lo<=hi:
                    key=(r,lo,hi)
                    groups[key]=groups.get(key,0)+cap
    vars_=[]; vindex={}
    for (r,lo,hi) in sorted(groups):
        if groups[(r,lo,hi)]<=0: continue
        for j in range(lo,hi+1):
            vindex[(r,lo,hi,j)]=len(vars_)
            vars_.append((r,lo,hi,j))
    N=len(vars_)
    if free:
        const=F(Kfun(q,n))-n*Lp
        coeff=[F(n*(q-j)-q) for (r,lo,hi,j) in vars_]
    else:
        extra=(F(1,1) if lam==0 else F(1,lam.denominator)) if is_open else F(0)
        const=F(Kfun(q,n))-n*Lp+lam*n+extra
        coeff=[F(n*(q-j)-q)+lam for (r,lo,hi,j) in vars_]
    rows=[]; labels=[]
    def add(d,ub,label):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd:
            rows.append((dd,F(ub))); labels.append(label)
    for key in sorted(groups):
        idxs=[i for i,(r,lo,hi,j) in enumerate(vars_) if (r,lo,hi)==key]
        if idxs: add({i:1 for i in idxs}, groups[key], f"C:{key[0]}:{key[1]}:{key[2]}")
    for r in range(2,q+1):
        idxs=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r]
        if idxs: add({i:1 for i in idxs}, comb(n+r-2,r), f"D:{r}")
    pfull={j:p[j-1] for j in range(1,q)}
    for w in range(1,q+1):
        H1=sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
        for r in range(2,q+1):
            cur=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r and j<=r+w-1]
            if r==2:
                if cur: add({i:2 for i in cur}, (H1+1)*H1, f"M2:{w}")
            else:
                prev=[i for i,(rr,lo,hi,j) in enumerate(vars_) if rr==r-1 and j<=r-1+w-1]
                e={}
                for i in cur: e[i]=e.get(i,0)+r
                for i in prev: e[i]=e.get(i,0)-(H1+r-1)
                add(e,0,f"M:{r}:{w}")
    return dict(const=const,c=coeff,rows=rows,labels=labels,N=N,n=n,p=p,q=q,Lp=Lp,groups=groups,vars=vars_,free=free,lam=lam,mu=mu,is_open=is_open)

def solve_float(model):
    rows=model['rows']; N=model['N']; nrow=len(rows)
    if N==0: return float(model['const']), np.zeros(nrow)
    data=[];ri=[];ci=[];ub=np.zeros(nrow)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items(): ri.append(i); ci.append(k); data.append(float(v))
        ub[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(nrow,N)).tocsc()
    c=np.array([float(x) for x in model['c']])
    lp=highspy.HighsLp(); lp.num_col_=N; lp.num_row_=nrow; lp.col_cost_=c
    lp.col_lower_=np.zeros(N); lp.col_upper_=np.full(N,1e30)
    lp.row_lower_=np.full(nrow,-1e30); lp.row_upper_=ub
    lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=A.indptr.astype(np.int32)
    lp.a_matrix_.index_=A.indices.astype(np.int32)
    lp.a_matrix_.value_=A.data
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.passModel(lp); h.run()
    try:
        sol=h.getSolution(); val=float(model['const'])+float(h.getObjectiveValue())
        marg=np.array(sol.row_dual)
    except Exception: return None,None
    return val,marg

def verify_dual(model,y,target):
    rows=model['rows']; N=model['N']
    acc={}; dobj=F(0); seen=set()
    for ri,num,den in y:
        if ri in seen: raise AssertionError(('dup',ri))
        if ri<0 or ri>=len(rows): raise AssertionError(('range',ri))
        seen.add(ri); yi=F(num,den)
        if yi>0: raise AssertionError(('pos',ri,yi))
        d,ub=rows[ri]; dobj+=yi*ub
        for k,a in d.items():
            nv=acc.get(k,F(0))+yi*a
            if nv: acc[k]=nv
            elif k in acc: del acc[k]
    c=model['c']
    for k in range(N):
        if acc.get(k,F(0))>c[k]: raise AssertionError(('infeas',k,acc.get(k,F(0)),c[k]))
    lb=model['const']+dobj
    if lb<=target: raise AssertionError(('bound',lb,target))
    return lb

DENS=(10**2,10**3,10**4,10**5,10**6,10**7,10**8,10**9,10**12,10**15,10**18,10**24)

def rationalize(model,marg,target):
    if marg is None: return None,None
    raw=[0.0 if abs(float(v))<1e-11 else float(v) for v in marg]
    for v in raw:
        if v>1e-9: return None,None
    for D in DENS:
        y=[]
        for i,v in enumerate(raw):
            if v==0.0: continue
            qv=F(v).limit_denominator(D)
            if qv>0: qv=F(0)
            if qv!=0: y.append([i,int(qv.numerator),int(qv.denominator)])
        try:
            lb=verify_dual(model,y,target)
            return y,lb
        except AssertionError:
            continue
    return None,None

def sparse_solve(rows,rhs):
    n=len(rows)
    R=[{j:(v if isinstance(v,F) else F(v)) for j,v in row.items() if v!=0} for row in rows]
    b=[v if isinstance(v,F) else F(v) for v in rhs]
    col_rows=[set() for _ in range(n)]
    for i,row in enumerate(R):
        for j in row: col_rows[j].add(i)
    pivrows=[]; pivcols=[]; used=set()
    for col in range(n):
        cand=[r for r in col_rows[col] if r not in used]
        if not cand: raise ArithmeticError(('singular',col))
        piv=min(cand,key=lambda r:len(R[r]))
        used.add(piv); pivrows.append(piv); pivcols.append(col)
        pv=R[piv][col]; inv=F(1)/pv
        prow2={j:v*inv for j,v in R[piv].items()}
        b[piv]*=inv; R[piv]=prow2
        for r in list(col_rows[col]):
            if r==piv or r in used: continue
            fac=R[r].get(col,F(0))
            if fac==0: continue
            rr=R[r]
            for j,v in prow2.items():
                nv=rr.get(j,F(0))-fac*v
                if nv:
                    if j not in rr: col_rows[j].add(r)
                    rr[j]=nv
                else:
                    if j in rr: del rr[j]; col_rows[j].discard(r)
            b[r]-=fac*b[piv]
    sol=[F(0)]*n
    for k in range(n-1,-1,-1):
        col=pivcols[k]; prow=R[pivrows[k]]; val=b[pivrows[k]]
        for j,v in prow.items():
            if j!=col: val-=v*sol[j]
        sol[col]=val
    return sol

def exact_basis_cert(model,target):
    rows=model['rows']; N=model['N']; M=len(rows)
    data=[];ri=[];ci=[];rup=np.zeros(M)
    for i,(d,u) in enumerate(rows):
        for k,v in d.items():
            if v!=0: ri.append(i);ci.append(k);data.append(float(v))
        rup[i]=float(u)
    A=csr_matrix((data,(ri,ci)),shape=(M,N))
    c=np.array([float(x) for x in model['c']])
    lp=highspy.HighsLp(); lp.num_col_=N; lp.num_row_=M
    lp.col_cost_=c; lp.col_lower_=np.zeros(N); lp.col_upper_=np.full(N,1e30)
    lp.row_lower_=np.full(M,-1e30); lp.row_upper_=rup
    Ac=A.tocsc(); lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_=Ac.indptr.astype(np.int32)
    lp.a_matrix_.index_=Ac.indices.astype(np.int32)
    lp.a_matrix_.value_=Ac.data
    h=highspy.Highs(); h.setOptionValue('output_flag',False); h.passModel(lp); h.run()
    basis=h.getBasis()
    kB=int(highspy.HighsBasisStatus.kBasic)
    cs=[int(v) for v in basis.col_status]; rs=[int(v) for v in basis.row_status]
    T=[j for j in range(N) if cs[j]==kB]
    S=[i for i in range(M) if rs[i]!=kB]
    if len(T)!=len(S): raise ArithmeticError(('basis size',len(T),len(S)))
    Tpos={j:ii for ii,j in enumerate(T)}
    rowsM=[None]*len(T); rhs=[None]*len(T)
    for jj,i in enumerate(S):
        d,ub0=rows[i]
        for j,v in d.items():
            ii=Tpos.get(j)
            if ii is not None:
                if rowsM[ii] is None: rowsM[ii]={}
                rowsM[ii][jj]=F(v)
    rowsM=[r if r is not None else {} for r in rowsM]
    for ii,j in enumerate(T): rhs[ii]=F(model['c'][j])
    sol=sparse_solve(rowsM,rhs)
    y=[]
    for jj,i in enumerate(S):
        val=sol[jj]
        if val>0: raise AssertionError(('pos basis dual',i,val))
        if val!=0: y.append([int(i),int(val.numerator),int(val.denominator)])
    lb=verify_dual(model,y,target)
    return y,lb

def to_signature(model,y):
    return [[model['labels'][ri],num,den] for ri,num,den in y]
