#!/usr/bin/env python3
"""Generate exact q=4 signature rows from small Kunz vectors as positive controls
for the level-freezing search. Exact integer arithmetic only."""
from itertools import product
from math import comb

def kunz_semigroup(m, xs):
    # xs[r-1] = Kunz coordinate k_r >=1, Apery w_r = r + m*k_r, w_0=0
    w=[0]+[r + m*xs[r-1] for r in range(1,m)]
    S=set()
    maxw=max(w)
    c=maxw-m+1
    # membership: n in S iff n>=0 and n>=w[n%m] (for n>0); 0 in S
    for n in range(0, c+m*2):
        if n==0 or n>=w[n%m]:
            S.add(n)
    return S,w,c

def check_kunz(m,xs):
    # Kunz inequalities: k_i + k_j >= k_{i+j} if i+j<m; k_i+k_j+1 >= k_{i+j-m} if i+j>m?
    # Standard: k_i + k_j + 1 >= k_{i+j-m} for i+j>m; k_i+k_j >= k_{i+j} for i+j<m
    for i in range(1,m):
        for j in range(1,m):
            if i+j<m:
                if xs[i-1]+xs[j-1] < xs[i+j-1]: return False
            elif i+j>m:
                if xs[i-1]+xs[j-1]+1 < xs[i+j-m-1]: return False
            else: # i+j==m
                if xs[i-1]+xs[j-1]+1 < 1: return False
    return True

def invariants(S,w,c,m):
    q=(c+m-1)//m
    rho=q*m-c
    P=[]
    # minimal generators: s in S positive, not sum of two positive S elements
    maxp=c+m-1
    for s in range(m, maxp+1):
        if s not in S: continue
        prim=True
        for a in range(m, s//2+1):
            if a in S and (s-a) in S:
                prim=False; break
        if prim: P.append(s)
    e=len(P)
    L=[x for x in S if x<c]
    n=sum(1 for p in P if p<c)
    # Apéry levels I_j=[jm-rho,(j+1)m-rho), alpha_j for j<=q-1, alpha_q=|X_q\P|
    X=set(w)
    alpha=[0]*(q+1)
    alpha[0]=1
    for j in range(1,q):
        lo=j*m-rho; hi=(j+1)*m-rho
        alpha[j]=sum(1 for x in X if lo<=x<hi)
    lo=q*m-rho; hi=(q+1)*m-rho
    alpha[q]=sum(1 for x in X if lo<=x<hi and x not in P)
    plev=[0]*(q+1)
    for j in range(1,q):
        lo=j*m-rho; hi=(j+1)*m-rho
        plev[j]=sum(1 for x in P if lo<=x<hi)
    pq=sum(1 for x in P if q*m-rho<=x<(q+1)*m-rho)
    Llen=len(L)
    W0=n*Llen-q*(m-pq)+rho
    W=e*Llen-c
    return dict(q=q,rho=rho,m=m,e=e,n=n,L=Llen,alpha=alpha,p=plev,pq=pq,W0=W0,W=W)

def row_from_semigroup(m,xs):
    S,w,c=kunz_semigroup(m,xs)
    iv=invariants(S,w,c,m)
    q=iv['q']; alpha=iv['alpha']; p=iv['p']; pq=iv['pq']
    if q<3: return None
    # row format: L, alpha_1..alpha_{q-1}, p_2..p_{q-1}, n,D,delta,alpha_q,pq,m,e,rho,0,0
    L=iv['L']; n=iv['n']; H=1+sum(alpha[1:q]); D=H-n
    delta=sum((q-1-i)*alpha[i] for i in range(1,q-1))
    row=[L]+alpha[1:q]+[p[j] for j in range(2,q)]+[n,D,delta,alpha[q],pq,m,iv['e'],iv['rho'],0,0]
    return row,iv

if __name__=='__main__':
    import sys
    # search small m for q=4 realizable signatures, write controls file
    out=[]
    for m in range(5,13):
        found=0
        # enumerate Kunz coordinates 1..3 (small)
        for xs in product(range(1,4), repeat=m-1):
            if not check_kunz(m,xs): continue
            r=row_from_semigroup(m,xs)
            if r is None: continue
            row,iv=r
            if iv['q']==4:
                out.append((row,iv,xs))
                found+=1
                if found>=2: break
        if out: break
    fn=sys.argv[1] if len(sys.argv)>1 else 'data/q4_controls.txt'
    with open(fn,'w') as f:
        for row,iv,xs in out:
            f.write(' '.join(map(str,row))+'\n')
            print('m',iv['m'],'rho',iv['rho'],'n',iv['n'],'e',iv['e'],'L',iv['L'],'W',iv['W'],'alpha',iv['alpha'],'p',iv['p'],'pq',iv['pq'],'xs',xs)
