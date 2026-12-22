import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def max_Bmatch_single_big(q, m, A, extra_pairs=False):
    """MILP max matching for partition {a=q-A} U small parts <= K=(q-2)//2.
       Returns (M, n_dict, z) or None."""
    a=q-A
    if a<1: return None
    K=(q-2)//2
    if K<1: return None
    # variables: n_1..n_K, z, f_{b,c} for b in 1..K, c in 0..K with b-c in {A-1,A,A+1}
    nidx={b:i for i,b in enumerate(range(1,K+1))}
    zi=K
    vars_=[]
    for b in range(1,K+1):
        for c in range(0,K+1):
            if b-c in (A-1,A,A+1):
                vars_.append((b,c))
    fidx={p:K+1+i for i,p in enumerate(vars_)}
    nv=K+1+len(vars_)
    # objective maximize sum f -> minimize -sum f
    c=np.zeros(nv); 
    for i in range(len(vars_)): c[K+1+i]=-1
    integrality=np.ones(nv)
    lb=np.zeros(nv); ub=np.full(nv, np.inf)
    # n_b <= m-3 etc
    rows=[]; lo=[]; hi=[]
    # sum b n_b <= q+A-1
    row=np.zeros(nv)
    for b in range(1,K+1): row[nidx[b]]=b
    rows.append(row); lo.append(-np.inf); hi.append(q+A-1)
    # sum n_b + z = m-2
    row=np.zeros(nv)
    for b in range(1,K+1): row[nidx[b]]=1
    row[zi]=1
    rows.append(row); lo.append(m-2); hi.append(m-2)
    # z >=1
    lb[zi]=1
    # flow source: sum_c f_{b,c} <= n_b
    for b in range(1,K+1):
        row=np.zeros(nv); row[nidx[b]]=-1
        for cc in range(0,K+1):
            if (b,cc) in fidx: row[fidx[(b,cc)]]=1
        rows.append(row); lo.append(-np.inf); hi.append(0)
    # target positive c: sum_b f_{b,c} <= n_c
    for cc in range(1,K+1):
        row=np.zeros(nv); row[nidx[cc]]=-1
        for b in range(1,K+1):
            if (b,cc) in fidx: row[fidx[(b,cc)]]=1
        rows.append(row); lo.append(-np.inf); hi.append(0)
    # target zero: sum_b f_{b,0} <= z
    row=np.zeros(nv); row[zi]=-1
    for b in range(1,K+1):
        if (b,0) in fidx: row[fidx[(b,0)]]=1
    rows.append(row); lo.append(-np.inf); hi.append(0)
    A_mat=np.array(rows)
    res=milp(c, constraints=LinearConstraint(A_mat, lo, hi), integrality=integrality, bounds=Bounds(lb,ub), options={'time_limit':30})
    if not res.success: return None
    x=np.rint(res.x).astype(int)
    M=int(round(-res.fun))
    nd={b:int(x[nidx[b]]) for b in range(1,K+1) if x[nidx[b]]>0}
    z=int(x[zi])
    return M, nd, z, res.fun

if __name__=='__main__':
    import sys
    m=int(sys.argv[1]) if len(sys.argv)>1 else 20
    qmax=int(sys.argv[2]) if len(sys.argv)>2 else 80
    for q in [30,40,50,60,80,100,120]:
        if q>qmax: continue
        fails=[]
        for A in range(3, q//2+1):
            r=max_Bmatch_single_big(q,m,A)
            if r is None: continue
            M,nd,z,fun=r
            floor=(m*(q+A-1))//(q+q+A-1)  # upper bound floor at D=q+A-1 max?
            # actually Delta<=2q-1, floor increasing in Delta, so max floor at 2q-1
            floor=(m*(2*q-1))//(q+2*q-1)
            if M>floor:
                fails.append((A,M,floor,nd,z))
        print('q',q,'m',m,'floor_max',floor,'fails(A,M,floor,counts,z):',fails[:10], 'num',len(fails),flush=True)
