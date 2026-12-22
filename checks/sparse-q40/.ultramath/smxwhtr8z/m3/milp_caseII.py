import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

def max_Bmatch_single_big(q, m, A):
    a=q-A
    if a<1: return None
    K=(q-2)//2
    if K<1: return None
    # vars: n_1..n_K, z, f_{b,c}
    nidx={b:i for i,b in enumerate(range(1,K+1))}
    zi=K
    vars_=[(b,c) for b in range(1,K+1) for c in range(0,K+1) if b-c in (A-1,A,A+1)]
    fidx={p:K+1+i for i,p in enumerate(vars_)}
    nv=K+1+len(vars_)
    c=np.zeros(nv); c[K+1:]=-1
    integrality=np.ones(nv)
    lb=np.zeros(nv); ub=np.full(nv,np.inf); lb[zi]=1
    rows=[]; lo=[]; hi=[]
    row=np.zeros(nv)
    for b in range(1,K+1): row[nidx[b]]=b
    rows.append(row); lo.append(-np.inf); hi.append(q+A-1)
    row=np.zeros(nv)
    for b in range(1,K+1): row[nidx[b]]=1
    row[zi]=1
    rows.append(row); lo.append(m-2); hi.append(m-2)
    for b in range(1,K+1):
        row=np.zeros(nv); row[nidx[b]]=-1
        for cc in range(0,K+1):
            if (b,cc) in fidx: row[fidx[(b,cc)]]=1
        rows.append(row); lo.append(-np.inf); hi.append(0)
    for cc in range(1,K+1):
        row=np.zeros(nv); row[nidx[cc]]=-1
        for b in range(1,K+1):
            if (b,cc) in fidx: row[fidx[(b,cc)]]=1
        rows.append(row); lo.append(-np.inf); hi.append(0)
    row=np.zeros(nv); row[zi]=-1
    for b in range(1,K+1):
        if (b,0) in fidx: row[fidx[(b,0)]]=1
    rows.append(row); lo.append(-np.inf); hi.append(0)
    res=milp(c,constraints=LinearConstraint(np.array(rows),lo,hi),integrality=integrality,bounds=Bounds(lb,ub),options={'time_limit':20})
    if not res.success: return None
    x=np.rint(res.x).astype(int)
    M=int(round(-res.fun))
    nd={b:int(x[nidx[b]]) for b in range(1,K+1) if x[nidx[b]]>0}
    z=int(x[zi]); sig=sum(b*v for b,v in nd.items()); D=a+sig
    floor=(m*D)//(q+D)
    return M,floor,D,nd,z

if __name__=='__main__':
    import sys
    m=int(sys.argv[1]) if len(sys.argv)>1 else 20
    for q in [30,40,50,60,80,100,140]:
        bad=[]; bestmargin=-999
        for A in range(3,q//2+1):
            if A <= 4*q/(m+2): continue
            r=max_Bmatch_single_big(q,m,A)
            if r is None: continue
            M,floor,D,nd,z=r
            if M-floor>bestmargin: bestmargin=M-floor; bestinfo=(A,M,floor,D,nd,z)
            if M>floor: bad.append((A,M,floor,D,nd,z))
        print('q',q,'m',m,'bad',len(bad),'bestmargin',bestmargin, bad[:3],flush=True)
