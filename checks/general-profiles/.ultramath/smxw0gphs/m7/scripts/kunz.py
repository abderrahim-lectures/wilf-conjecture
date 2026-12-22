from math import comb

def valid_kunz(x, m):
    # x tuple length m-1, entries >=1
    if len(x)!=m-1: return False
    for i in range(1,m):
        if x[i-1]<1: return False
        for j in range(1,m):
            s=i+j
            if s<m:
                if x[i-1]+x[j-1] < x[s-1]: return False
            elif s>m:
                if x[i-1]+x[j-1]+1 < x[s-m-1]: return False
    return True

def gen_kunz_q(m, q):
    # all Kunz vectors with max coordinate exactly q
    x=[0]*m
    def rec(k, maxv):
        if k==m:
            if maxv==q:
                yield tuple(x[1:])
            return
        lb=1; ub=q
        # upper bounds: i+j=k (<m)
        for i in range(1,k):
            j=k-i
            if 1<=j<=m-1 and j<k:
                ub=min(ub, x[i]+x[j])
        # upper bounds from i+j>m target already assigned? none (target >? )
        # lower bounds: k is summand
        for j in range(1,m):
            s=k+j
            if s>m:
                t=s-m
                if t<k and t>=1:
                    lb=max(lb, x[t]-x[j]-1)
            elif s<m:
                pass # handled as upper bound on target later
        if lb<1: lb=1
        for v in range(lb, ub+1):
            x[k]=v
            yield from rec(k+1, max(maxv,v))
        x[k]=0
    yield from rec(1,0)

def invariants_kunz(x, m):
    # x tuple length m-1, valid Kunz vector
    assert valid_kunz(x,m), (m,x)
    w=[0]+[i + m*x[i-1] for i in range(1,m)]
    c=max(w)-m+1
    q=(c+m-1)//m
    rho=q*m-c
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s >= w[s%m]
    lim=c+m
    S=[s for s in range(lim) if inS(s)]
    Sset=set(S)
    P=[]
    for s in S:
        if s==0: continue
        dec=False
        for a in S:
            if a==0: continue
            if a> s-a: break
            if (s-a) in Sset:
                dec=True; break
        if not dec: P.append(s)
    Pset=set(P)
    X=[s for s in S if s>0 and not inS(s-m)]
    assert len(X)+1==m
    L=[s for s in S if s<c]
    def lev(s): return (s+rho)//m
    p=[0]*(q+2); Xj=[0]*(q+2)
    for z in P:
        j=lev(z)
        if 0<=j<=q+1: p[j]+=1
    for z in X:
        j=lev(z)
        if 0<=j<=q+1: Xj[j]+=1
    # alpha: alpha_0=1, alpha_j=|X_j| j=1..q-1, alpha_q=|X_q\P|
    alpha=[1]+[Xj[j] for j in range(1,q)]+[Xj[q]-p[q]]
    D=[s for s in S if s>0 and s not in Pset]
    dq=sum(1 for s in D if lev(s)==q)
    n=sum(p[1:q])
    assert dq==sum(alpha), (dq,alpha)
    assert len(L)==sum((q-i)*alpha[i] for i in range(q)), (len(L),alpha,x,m,q,c)
    assert 1+alpha[1]==p[1], (p[1],alpha)
    assert sum(alpha)+p[q]==m, (sum(alpha),p[q],m)
    W0=n*len(L)-q*dq+rho
    W=len(P)*len(L)-c
    return dict(m=m,q=q,x=x,w=w,c=c,rho=rho,P=P,p=p,alpha=alpha,L=len(L),dq=dq,n=n,W0=W0,W=W,pq=p[q],S=S)

def Phi(q,n):
    return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))

def trunc_T(inv):
    # T=(S cap [0,c-m)) U [c-m,inf); valid when q>=3
    m=inv['m']; c=inv['c']; q=inv['q']; rho=inv['rho']
    if q<3: return None
    w=inv['w']
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s >= w[s%m]
    limit=c+m
    ST=set(s for s in range(c-m) if inS(s)) | set(range(c-m,limit))
    ST=sorted(ST); STset=set(ST)
    PT=[]
    for s in ST:
        if s==0: continue
        dec=False
        for a in ST:
            if a==0: continue
            if a> s-a: break
            if (s-a) in STset:
                dec=True; break
        if not dec: PT.append(s)
    PTS=set(PT)
    XT=[s for s in ST if s>0 and (s-m not in STset)]
    assert len(XT)+1==m, (len(XT),m)
    cT=max(XT)-m+1
    qT=(cT+m-1)//m
    rhoT=qT*m-cT
    def lev(s): return (s+rhoT)//m
    pT=[0]*(qT+2); Xj=[0]*(qT+2)
    for z in PT:
        j=lev(z)
        if 0<=j<=qT+1: pT[j]+=1
    for z in XT:
        j=lev(z)
        if 0<=j<=qT+1: Xj[j]+=1
    alphaT=[1]+[Xj[j] for j in range(1,qT)]+[Xj[qT]-pT[qT]]
    DT=[s for s in ST if s>0 and s not in PTS]
    dqT=sum(1 for s in DT if lev(s)==qT)
    nT=sum(pT[1:qT])
    LT=sum((qT-i)*alphaT[i] for i in range(qT))
    W0T=nT*LT-qT*dqT+rhoT
    return dict(m=m,q=qT,c=cT,rho=rhoT,n=nT,p=pT,alpha=alphaT,W0=W0T,L=LT,dq=dqT,pqT=pT[qT])
