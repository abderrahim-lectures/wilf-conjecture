from math import comb
from collections import Counter, defaultdict

def gen_kunz_max(m, Q):
    """Kunz vectors x[1..m-1] with 1<=x_i<=Q and max=Q."""
    res=[]
    x=[0]*m
    def rec(i):
        if i==m:
            if Q in x[1:]:
                res.append(tuple(x[1:]))
            return
        for v in range(1,Q+1):
            x[i]=v
            ok=True
            # r+s=i < m
            for a in range(1,i//2+1):
                if x[a]+x[i-a] < v:
                    ok=False; break
            if not ok: continue
            # wrap: a+i >= m, constraint x[a]+x[i]+1 >= x[a+i-m]
            for a in range(max(1,m-i), i+1):
                if x[a]+x[i]+1 < x[a+i-m]:
                    ok=False; break
            if ok:
                rec(i+1)
        x[i]=0
    rec(1)
    return res

def inv_from_kunz(x,m,q=None):
    # x tuple length m-1 indexed residues 1..m-1
    w=[0]+[r + m*x[r-1] for r in range(1,m)]
    c=max(w)-m+1
    if q is None: q=(c+m-1)//m
    rho=q*m-c
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s >= w[s%m]
    lim=c+m
    S=[s for s in range(lim) if inS(s)]
    Sset=set(S)
    # primitive: s in S positive, not sum of two positive S elements (both <s)
    P=[]
    for s in S:
        if s==0: continue
        dec=False
        for a in S:
            if a==0: continue
            if a>=s: break
            if s-a>0 and inS(s-a):
                dec=True; break
        if not dec:
            P.append(s)
    Pset=set(P)
    X=[s for s in S if s>0 and not inS(s-m)]
    # X should be primitive? Apéry elements can be decomposable, yes
    L=[s for s in S if s<c]
    n=sum(1 for p in P if p<c)
    D=[s for s in S if s>0 and s not in Pset]  # positive non-primitives, note includes >=c? S list only <c+m
    def inI(s,j): return j*m-rho <= s < (j+1)*m-rho
    dq=sum(1 for s in D if inI(s,q))
    p=[sum(1 for z in P if inI(z,j)) for j in range(q+2)]
    Xj=[sum(1 for z in X if inI(z,j)) for j in range(q+2)]
    # alpha_j j<=q-1 = |X_j|; alpha_q = |X_q \ P| = Xj[q]-p[q]
    alpha=[Xj[j] for j in range(q)] + [Xj[q]-p[q]]
    W0=n*len(L)-q*dq+rho
    W=len(P)*len(L)-c
    return dict(m=m,x=x,w=w,c=c,q=q,rho=rho,S=S,P=P,L=L,X=X,n=n,D=D,dq=dq,p=p,Xj=Xj,alpha=alpha,W0=W0,W=W,inS=inS)

def Phi(q,n):
    return -comb(n,3) - sum(comb(n+r-2,r) for r in range(4,q))

if __name__=='__main__':
    import sys
    maxm=int(sys.argv[1]) if len(sys.argv)>1 else 8
    Q=int(sys.argv[2]) if len(sys.argv)>2 else 6
    total=0
    mins={}
    prof_counts=Counter()
    worst=[]
    for m in range(2,maxm+1):
        xs=gen_kunz_max(m,Q)
        cnt=0
        for x in xs:
            inv=inv_from_kunz(x,m,Q)
            if inv['q']!=Q: continue
            cnt+=1; total+=1
            n=inv['n']; prof=tuple(inv['p'][1:Q])
            prof_counts[prof]+=1
            margin=inv['W0']-Phi(Q,n)
            if n not in mins or margin<mins[n][0]:
                mins[n]=(margin,m,x,prof,inv['W0'],inv['rho'],inv['dq'],len(inv['L']))
            worst.append((margin,n,m,x,prof))
        print('m',m,'q',Q,'count',cnt)
    print('total',total)
    print('mins by n')
    for n in sorted(mins): print(n,mins[n][:4], 'W0 rho dq |L|', mins[n][4:])
    print('top 20 worst')
    for z in sorted(worst)[:20]: print(z)
