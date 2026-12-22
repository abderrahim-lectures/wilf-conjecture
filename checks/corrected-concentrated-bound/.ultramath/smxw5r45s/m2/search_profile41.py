import random, sys
from math import comb

def compute_S(gens, limit):
    # reachable sums <=limit via unbounded knapsack boolean
    flag=[False]*(limit+1); flag[0]=True
    for g in gens:
        for x in range(g, limit+1):
            if flag[x-g]: flag[x]=True
    return flag

def analyze(m,rho,t1,t2,t3,s):
    c=8*m-rho
    gens=[m,m+t1,m+t2,m+t3,2*m+s]
    if len(set(gens))<5: return None
    # primitive conditions: y-m=m+s not in S, x_i-m=t_i not in S
    # Minimal generators: check each gen is not sum of others below it
    # build S up to c+m
    flag=compute_S(gens, c+m-1)
    if not all(flag[g] for g in gens): return None
    # check x_i-m not in S (t_i not in S) and y-m=m+s not in S
    if any(flag[t] for t in (t1,t2,t3)): return None
    if flag[m+s]: return None
    # check each gen not decomposable
    gs=sorted(set(gens))
    for idx,g in enumerate(gs):
        others=gs[:idx]
        # can g be sum of >=2 positive elements of S? check any a in S, 0<a<g, g-a in S
        decom=False
        for a in range(1,g):
            if flag[a] and flag[g-a]: decom=True; break
        if decom: return None
    # conductor c: c-1 not in S, all >=c up to c+m in S (and c+m-1 is Ap max)
    if flag[c-1]: return None
    if not all(flag[x] for x in range(c, c+m)): return None
    # also verify no elements in (c-1) etc
    # compute P∩L, alpha levels, W0 etc from definitions
    Spos=[x for x in range(1,c) if flag[x]]
    P=[]
    for x in Spos:
        if not any(flag[a] and flag[x-a] for a in range(1,x)):
            P.append(x)
    # P should be gens? below c
    if sorted(P)!=sorted(gens): return None
    # Apéry
    Ap=[]
    for x in range(0,c+m):
        if flag[x] and (x==0 or not flag[x-m]):
            Ap.append(x)
    # levels I_j=[j*m-rho,(j+1)m-rho)
    def level(x):
        # find j with jm-rho <= x < (j+1)m-rho
        j=(x+rho)//m
        return j
    alpha=[0]*9
    for x in Ap:
        j=level(x)
        if j<=7: alpha[j]+=1
        else: alpha[8]+=1
    # alpha_q = |X_q \ P|; Ap in level 8? max Ap=c+m-1; level of c+m-1 =8
    p=[0]*7
    for x in P:
        j=level(x)
        if 1<=j<=7: p[j-1]+=1
        else: print("bad primitive level",x,j)
    n=len(P)
    dq=sum(alpha)
    L=sum((8-i)*alpha[i] for i in range(8))
    W0=n*L-8*dq+rho
    Phi= n*n-comb(n+6,7)
    G=W0-Phi
    return dict(m=m,rho=rho,c=c,n=n,p=tuple(p),L=L,dq=dq,W0=W0,Phi=Phi,G=G,alpha=alpha,t=(t1,t2,t3,s))

def search_random(mmax=120, trials=200000):
    best=None
    for tr in range(trials):
        m=random.randint(8,mmax)
        # rho in 1..floor((m-1)/7) for open (0,1/7)
        rmax=(m-1)//7
        if rmax<1: continue
        rho=random.randint(1,rmax)
        t=[random.randint(1,m-rho-1) for _ in range(3)]
        s=random.randint(1,m-rho-1)
        res=analyze(m,rho,*t,s)
        if res is not None:
            if best is None or res['G']<best['G']:
                best=res; print('best',res,flush=True)
            if res['G']<0:
                print('COUNTEREXAMPLE',res,flush=True); return res
    print('done best',best)
    return best

if __name__=='__main__':
    search_random(int(sys.argv[1]) if len(sys.argv)>1 else 80, int(sys.argv[2]) if len(sys.argv)>2 else 20000)
