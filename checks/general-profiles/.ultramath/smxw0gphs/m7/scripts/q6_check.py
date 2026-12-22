from math import comb
from collections import defaultdict

def gen_kunz_q(m, q, limit=None):
    # all Kunz vectors x[1..m-1] with 1<=x_i<=q, max = q
    # enumerate with pruning by Kunz inequalities
    x=[0]*m
    res=[]
    def rec(i, maxv):
        if i==m:
            if maxv==q:
                yield tuple(x[1:])
            return
        # lower bound
        lb=1
        for a in range(1,i//2+1):
            # x[a]+x[i-a] >= x[i] is upper bound on x[i]
            pass
        ub=q
        for a in range(1,i//2+1):
            b=i-a
            if b<=m-1 and b<i:
                ub=min(ub, x[a]+x[b])
        # wrap constraints a+i = m + t with t < i: x[a]+x[i]+1 >= x[t] => lower bound
        # a from max(1,m-i) to i? Actually x[a]+x[i]+1 >= x[a+i-m] for a=1..m-1, a+i>m
        for a in range(max(1,m-i), i):
            t=a+i-m
            if t>=1:
                lb=max(lb, x[t]-x[a]-1)
        for v in range(lb, ub+1):
            x[i]=v
            yield from rec(i+1, max(maxv,v))
        x[i]=0
    yield from rec(1,0)

def invariants_kunz(x, m, q):
    w=[0]+[i + m*x[i-1] for i in range(1,m)]
    c=max(w)-m+1
    rho=q*m-c
    assert q*m-m < c <= q*m, (m,q,c,rho,x)
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s >= w[s%m]
    lim=c+m+1
    S=[s for s in range(lim) if inS(s)]
    Sset=set(S)
    # primitives in S up to c+m
    P=[]
    for s in S:
        if s==0: continue
        dec=False
        for a in range(m, s//2+1):
            if a in Sset and (s-a) in Sset:
                dec=True; break
        if not dec: P.append(s)
    Pset=set(P)
    X=[s for s in S if s>0 and not inS(s-m)]
    L=[s for s in S if s<c]
    def inI(s,j): return j*m-rho <= s < (j+1)*m-rho
    p=[0]*(q+2)
    for z in P:
        j=(z+rho)//m
        if 0<=j<=q+1: p[j]+=1
    Xj=[0]*(q+2)
    for z in X:
        j=(z+rho)//m
        if 0<=j<=q+1: Xj[j]+=1
    alpha=[1]+[Xj[j] for j in range(1,q)] + [Xj[q]-p[q]]
    D=[s for s in S if s>0 and s not in Pset]
    dq=sum(1 for s in D if inI(s,q))
    n=sum(p[1:q])
    assert dq==sum(alpha), (dq,alpha,p,S[:20],m,q)
    assert len(L)==sum((q-i)*alpha[i] for i in range(q)), (len(L),alpha)
    assert 1+alpha[1] == p[1], (p[1],alpha[1])
    W0=n*len(L)-q*dq+rho
    W=len(P)*len(L)-c
    assert W0==n*len(L)-c+q*p[q]
    return dict(m=m,q=q,x=x,w=w,c=c,rho=rho,P=P,p=p,alpha=alpha,L=len(L),dq=dq,n=n,W0=W0,W=W,pq=p[q])

def Phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))

def trunc_T(inv):
    # T = (S cap [0,c-m)) U [c-m, inf)
    m=inv['m']; c=inv['c']; q=inv['q']; rho=inv['rho']
    # rebuild S from Kunz x
    x=inv['x']
    w=[0]+[i + m*x[i-1] for i in range(1,m)]
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s >= w[s%m]
    limit=c+m+1
    ST=set(s for s in range(c-m) if inS(s)) | set(range(c-m,limit))
    ST=sorted(ST)
    STset=set(ST)
    PT=[]
    for s in ST:
        if s==0 or s>c+m: continue
        dec=False
        for a in range(m, s//2+1):
            if a in STset and (s-a) in STset:
                dec=True; break
        if not dec: PT.append(s)
    PTS=set(PT)
    XT=[s for s in ST if s>0 and (s-m not in STset)]
    cT=max(XT)-m+1
    qT=(cT+m-1)//m
    rhoT=qT*m-cT
    def inI(s,j): return j*m-rhoT <= s < (j+1)*m-rhoT
    pT=[0]*(qT+2)
    for z in PT:
        j=(z+rhoT)//m
        if 0<=j<=qT+1: pT[j]+=1
    Xj=[0]*(qT+2)
    for z in XT:
        j=(z+rhoT)//m
        if 0<=j<=qT+1: Xj[j]+=1
    alphaT=[1]+[Xj[j] for j in range(1,qT)] + [Xj[qT]-pT[qT]]
    DT=[s for s in ST if s>0 and s not in PTS]
    dqT=sum(1 for s in DT if inI(s,qT))
    nT=sum(pT[1:qT])
    LT=sum((qT-i)*alphaT[i] for i in range(qT))
    W0T=nT*LT-qT*dqT+rhoT
    return dict(m=m,q=qT,c=cT,rho=rhoT,n=nT,p=pT,alpha=alphaT,W0=W0T,p_last=pT[qT],cT=cT,pqT=pT[qT])

if __name__=='__main__':
    import sys
    mmin=int(sys.argv[1]) if len(sys.argv)>1 else 3
    mmax=int(sys.argv[2]) if len(sys.argv)>2 else 7
    q=6
    worst=[]
    count=0; profcnt=defaultdict(int)
    for m in range(mmin,mmax+1):
        cnt=0
        for x in gen_kunz_q(m,q):
            inv=invariants_kunz(x,m,q)
            if inv['p'][5]!=0: continue
            count+=1; cnt+=1
            T=trunc_T(inv)
            if T['q']!=5 or T['cT']!=inv['c']-m or T['rho']!=inv['rho'] or T['n']!=inv['n']:
                print("T mismatch",inv['m'],inv['c'],inv['q'],inv['rho'],T); raise SystemExit
            n=inv['n']
            RT=inv['W0']-T['W0']+Phi(q-1,n)-Phi(q,n)
            prof=tuple(inv['p'][1:q])
            profcnt[prof]+=1
            if len(worst)<30 or RT<worst[-1][0]:
                worst.append((RT,m,inv['x'],prof,n,inv['W0'],T['W0'],inv['rho'],inv['c'],inv['L'],inv['dq']))
                worst.sort()
                worst=worst[:30]
            if RT<0:
                print("NEG RT",RT,m,inv['x'],prof,n,inv['W0'],T['W0'],inv['rho'],inv['c'],inv['alpha'],T['alpha'])
                # don't stop, collect
        print('m',m,'count p5=0',cnt, file=sys.stderr)
    print('total',count,'profiles',len(profcnt))
    print('worst RT:')
    for z in worst: print(z)
    # profile margin stats
    stats=defaultdict(lambda:[10**9,None,0])
    for m in range(mmin,mmax+1):
        for x in gen_kunz_q(m,q):
            inv=invariants_kunz(x,m,q)
            if inv['p'][5]!=0: continue
            n=inv['n']; marg=inv['W0']-Phi(q,n)
            prof=tuple(inv['p'][1:q])
            if marg<stats[prof][0]: stats[prof]=[marg,(m,x,n,inv['W0'],inv['rho'],inv['L'],inv['dq'],inv['alpha']),0]
            stats[prof][2]+=1
    for prof in sorted(stats): print('PROF',prof,'minmargin',stats[prof][0],'ex',stats[prof][1],'count',stats[prof][2])
