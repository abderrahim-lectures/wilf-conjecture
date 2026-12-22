import sys, itertools
from math import comb

def apery_from_kunz(m, x):
    # x length m-1, x[i-1] = Kunz x_i
    w=[0]+[i + m*x[i-1] for i in range(1,m)]
    return w

def semigroup_invariants(m, w):
    # w list length m, w[0]=0, w[i]=i+m*x_i
    c=max(w)-m+1
    q=(c+m-1)//m
    rho=q*m-c
    # Apéry set elements positive
    X=[w[i] for i in range(1,m)]
    Xset=set(X)
    # decomposable if w_i = w_j + w_k (j,k>=1) (sum of two nonzero S elements -> for Apéry implies sum of positive Apéry)
    # build sumset of positive Apéry
    D=set()
    Xpos=[w[i] for i in range(1,m)]
    for a in Xpos:
        for b in Xpos:
            v=a+b
            if v in Xset:
                D.add(v)
    P=[m]+[a for a in Xpos if a not in D]
    Pset=set(P)
    # levels I_j=[j*m-rho,(j+1)*m-rho)
    # function level
    def lev(v):
        # ceil((v+rho)/m)? I_j iff jm-rho <= v < (j+1)m-rho => (v+rho)/m in [j,j+1) => j=floor((v+rho)/m)
        return (v+rho)//m
    # check 0 level 0? 0+rho < m so level 0
    # profile p_j for j=1..q-1
    p=[0]*(q)
    for g in P:
        j=lev(g)
        if 1<=j<=q-1:
            p[j]+=1
        elif j not in (q,):
            pass
    n=sum(p[1:q])
    # alpha_j: j<=q-1 X elements; j=q X_q \ P
    alpha=[0]*(q+1)
    alpha[0]=1
    for a in Xpos:
        j=lev(a)
        if 1<=j<=q-1:
            alpha[j]+=1
        elif j==q:
            if a not in Pset:
                alpha[q]+=1
        # j=0 impossible positive
    # d_q = sum alpha
    dq=sum(alpha)
    L=sum((q-i)*alpha[i] for i in range(q))
    # Wait |L| formula sum_{i=0}^{q-1}(q-i) alpha_i.
    W0=n*L - q*dq + rho
    W=n*L - q*dq + rho + 0 # p_q? compute e*L-c
    e=len(P)
    W=e*L-c
    # beta
    A=[g for g in P if g<c]  # P cap L
    Aset=set(A)
    # min number of A summands for each Apéry element, DP coin change minimal count up to c+m
    # Since A includes m and Apéry representations don't use m if target Apéry, still min count works; m might reduce count? cannot represent Apéry with m because target-m in S if m used, so any representation with m would imply target is in S+m; if target Apéry impossible. Good.
    maxv=(q+1)*m  # enough
    INF=10**9
    dp=[INF]*(maxv+1)
    dp[0]=0
    for v in range(1,maxv+1):
        best=INF
        for a in A:
            if a<=v and dp[v-a]+1<best:
                best=dp[v-a]+1
        dp[v]=best
    beta={}
    for a in Xpos:
        j=lev(a)
        if j<=q-1:
            r=dp[a]
            # should be >=1 finite
            beta[(j,r)]=beta.get((j,r),0)+1
        elif j==q and a not in Pset:
            r=dp[a]
            beta[(j,r)]=beta.get((j,r),0)+1
    return dict(m=m,w=w,c=c,q=q,rho=rho,P=sorted(P),e=e,p=p,alpha=alpha,L=L,dq=dq,W0=W0,W=W,n=n,beta=beta)

def phi(q,n):
    val=-comb(n,3)
    for r in range(4,q):
        val-=comb(n+r-2,r)
    return val

def enum_kunz(m, xmax=8):
    # generate all Kunz vectors length m-1 with x_i>=1; filter depth q later
    x=[0]*(m)
    # recursively assign x[k] for k=1..m-1
    res=[]
    def rec(k):
        if k==m:
            yield tuple(x[1:])
            return
        # lower/upper bounds from Kunz inequalities among assigned indices
        lb=1
        ub=xmax
        # inequalities i+j=k (<m): x_i+x_j >= x_k
        for i in range(1,k):
            j=k-i
            if 1<=j<=m-1 and j<k:
                ub=min(ub, x[i]+x[j])
        # inequalities where x_k is summand and target residue <k (k+j>m)
        for j in range(1,k):
            t=k+j
            if t>m:
                idx=t-m
                # idx < k < j? j<k so idx=k+j-m < k; already assigned
                lb=max(lb, x[idx]-x[j]-1)
            elif t==m:
                pass
            # t<m target>k deferred
        # self-pair k+k
        if 2*k>m:
            idx=2*k-m
            # 2*x_k+1 >= x_idx
            lb=max(lb, (x[idx]-1+1)//2)  # ceil((x_idx-1)/2)
        for v in range(lb, ub+1):
            x[k]=v
            yield from rec(k+1)
    yield from rec(1)

if __name__=='__main__':
    mmin=int(sys.argv[1]) if len(sys.argv)>1 else 4
    mmax=int(sys.argv[2]) if len(sys.argv)>2 else 8
    qtarget=int(sys.argv[3]) if len(sys.argv)>3 else 6
    ptop=int(sys.argv[4]) if len(sys.argv)>4 else 0
    total=0; count=0
    minW0=10**9; minF=10**9; minW=10**9
    bestW0=None; bestF=None; bestW=None
    profiles={}
    for m in range(mmin,mmax+1):
        for xt in enum_kunz(m, xmax=6):
            w=[0]+[i+m*xt[i-1] for i in range(1,m)]
            inv=semigroup_invariants(m,w)
            if inv['q']!=qtarget: continue
            if inv['p'][qtarget-1]!=ptop: continue
            total+=1
            n=inv['n']; Ph=phi(qtarget,n)
            gapW0=inv['W0']-Ph
            gapF=inv['W0']-inv['rho']-Ph
            gapW=inv['W']-Ph # irrelevant
            key=tuple(inv['p'][1:qtarget])
            rec=profiles.get(key)
            cur=(gapW0,gapF,inv['rho'],inv['W0'],inv['W'],inv['L'],inv['dq'],m,inv['P'],inv['alpha'],inv['beta'])
            if rec is None or gapW0<rec[0]:
                profiles[key]=cur
            if gapW0<minW0:
                minW0=gapW0; bestW0=(m,inv)
            if gapF<minF:
                minF=gapF; bestF=(m,inv)
            if inv['W']<minW:
                minW=inv['W']; bestW=(m,inv)
        print(f"m={m} done total={total}",file=sys.stderr)
    print("total",total,"minW0gap",minW0,"minFgap",minF,"minW",minW)
    print("bestW0",bestW0[0],{k:bestW0[1][k] for k in ['c','q','rho','P','e','p','alpha','L','dq','W0','W','n','beta']})
    print("bestF",bestF[0],{k:bestF[1][k] for k in ['c','q','rho','P','e','p','alpha','L','dq','W0','W','n','beta']})
    print("profiles",len(profiles))
    for key in sorted(profiles):
        rec=profiles[key]
        print("PROF",key,"gapW0",rec[0],"gapF",rec[1],"rho",rec[2],"m",rec[7],"P",rec[8],"alpha",rec[9],"beta",rec[10])
