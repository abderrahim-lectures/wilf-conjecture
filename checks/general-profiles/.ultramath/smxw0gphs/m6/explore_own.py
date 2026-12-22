from itertools import combinations_with_replacement
from math import comb

def phi(q,n):
    # Phi_q(n) = -C(n,3)-sum_{r=4}^{q-1} C(n+r-2,r)
    v = -comb(n,3) if n>=3 else 0
    for r in range(4,q):
        # comb(n+r-2,r), zero if n+r-2<r => n<2; n>=1
        if n+r-2 >= r:
            v -= comb(n+r-2,r)
    return v

def gen_depth(m,q):
    xs=[]; x=[0]*m
    def rec(i):
        if i==m:
            if max(x[1:])==q: xs.append(tuple(x))
            return
        for v in range(1,q+1):
            x[i]=v
            good=True
            for a in range(1,i//2+1):
                if x[a]+x[i-a]<v: good=False;break
            if not good: continue
            for a in range(1,i+1):
                s=a+i
                if s>=m and x[a]+x[i]+1 < x[s-m]: good=False;break
            if good:
                rec(i+1)
        x[i]=0
    rec(1)
    return xs

def inv_kunz(x,m,q=None):
    w=[0]+[i+m*x[i] for i in range(1,m)]
    c=max(w)-m+1
    if q is None: q=(c+m-1)//m
    rho=q*m-c
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s>=w[s%m]
    lim=c+m
    S=[s for s in range(lim) if inS(s)]
    P=[]
    # minimal generators: m and Apéry w_i with strict inequalities
    Pappend=P.append
    Pappend(m)
    for i in range(1,m):
        wi=w[i]
        gen=True
        for j in range(1,m):
            k=(i-j)%m
            if k==0: continue
            wk=w[k]
            if w[j]+wk==wi:
                gen=False;break
        if gen: Pappend(wi)
    # sort
    P=sorted(set(P))
    L=[s for s in S if s<c]
    X=[s for s in S if s>0 and not inS(s-m)]
    PinL=[p for p in P if p<c]
    n=len(PinL)
    # profile via levels
    p=[0]*(q+1)
    for pp in P:
        # level floor((pp+rho)/m) if in 0..q
        j=(pp+rho)//m
        if 0<=j<=q: p[j]+=1
    Pj=[[] for _ in range(q+1)]
    for pp in P:
        j=(pp+rho)//m
        if 0<=j<=q: Pj[j].append(pp)
    # D_q via sumset of positive S? d_q = m - p_q check, and brute D
    # Brute D: positive S elems up to c+m; sums in I_q
    # use d_q=m-p_q theorem
    p_q=len(Pj[q])
    dq=m-p_q
    W0=n*len(L)-q*dq+rho
    W=len(P)*len(L)-c
    # alpha levels all Apéry
    Xj=[[] for _ in range(q+1)]
    for xx in X:
        j=(xx+rho)//m
        if 0<=j<=q: Xj[j].append(xx)
    alpha=[len(Xj[j]) for j in range(q)]+[len([z for z in Xj[q] if z not in set(P)])]
    return dict(m=m,c=c,q=q,rho=rho,x=x,w=w,P=P,PinL=PinL,L=L,n=n,Pj=Pj,p=p,dq=dq,W0=W0,W=W,X=X,Xj=Xj,alpha=alpha)

if __name__=='__main__':
    import sys
    maxm=int(sys.argv[1]) if len(sys.argv)>1 else 7
    qs=[int(z) for z in sys.argv[2:]] or [4,5,6,7]
    global_min={}
    for q in qs:
        count=0; violations=[]; best=(10**9,None); profmin={}
        for m in range(2,maxm+1):
            xs=gen_depth(m,q)
            for x in xs:
                inv=inv_kunz(x,m,q)
                if inv['q']!=q: continue
                count+=1
                gap=inv['W0']-phi(q,inv['n'])
                if gap<best[0]: best=(gap,(m,tuple(inv['p'][1:q]),inv['rho'],inv['n'],inv['W0'],inv['W'],x))
                if gap<0: violations.append((m,tuple(inv['p'][1:q]),inv['rho'],inv['n'],inv['W0'],inv['W'],x))
                prof=tuple(inv['p'][1:q])
                if prof not in profmin or inv['W0']<profmin[prof][0]: profmin[prof]=(inv['W0'],inv['W0']-phi(q,inv['n']),m,inv['rho'],inv['n'])
                # sanity W=W0+p_q(|L|-q)?
                assert inv['W']==inv['W0']+inv['p'][q]*(len(inv['L'])-q), (x,m,inv)
        print(f'q={q} maxm={maxm} count={count} violations={len(violations)} best_gap={best[0]} best={best[1]}')
        if violations: print(violations[:10])
        # print profiles with negative or min gap
        negprof=sorted([(v[1],k,v) for k,v in profmin.items() if v[1]<0], key=lambda t:t[0])[:20]
        print(' negative profiles:',negprof)
