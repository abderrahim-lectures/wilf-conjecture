#!/usr/bin/env python3
import sys, time
from math import comb
sys.path.insert(0,'scripts')
import check_R9 as C9
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth

def trunc(w, m, q):
    """Given Apery w for depth q, return (wT, cT, rhoT) for T depth q-1."""
    c = max(w) - m + 1
    cT = c - m
    rho = q*m - c
    rhoT = (q-1)*m - cT
    assert rhoT == rho
    wT = [0]*m
    for i in range(1,m):
        if w[i] < cT: wT[i] = w[i]
        else:
            k = (cT - i + m - 1)//m
            wT[i] = i + k*m
    assert max(wT) - m + 1 == cT
    return wT

def invariants(w, m, q):
    c = max(w)-m+1; rho=q*m-c
    assert 0 <= rho < m
    def lev(z): return (z+rho)//m
    prim=[False]*m
    for i in range(1,m):
        d=w[i]; ok=True
        for r in range(1,m):
            wr=w[r]
            if wr>=d: continue
            s=(i-r)%m
            if s==0: continue
            if wr+w[s]<=d and (d-wr-w[s])%m==0: ok=False;break
        prim[i]=ok
    P=[m]+[w[i] for i in range(1,m) if prim[i]]
    n=sum(1 for z in P if z<c)
    alpha=[0]*(q+1); alpha[0]=1
    for i in range(1,m):
        j=lev(w[i])
        if j<=q-1: alpha[j]+=1
        elif j==q:
            if not prim[i]: alpha[q]+=1
        else: raise AssertionError(('lev',j,q))
    Lsize=sum((q-i)*alpha[i] for i in range(q)); dq=sum(alpha)
    W0=n*Lsize-q*dq+rho
    Phi=n*n-comb(n+q-2,q-1)
    G=W0-Phi
    return dict(n=n, alpha=alpha, c=c, rho=rho, W0=W0, G=G, W_strong=W0-rho-Phi)

def defect(w,m,q):
    d=invariants(w,m,q)
    n=d['n']; C=sum(d['alpha'][:q]); aq=d['alpha'][q]
    R=(n-1)*C - q*aq + comb(n+q-3,q-1)
    return R, d

if __name__=='__main__':
    ms=[int(a) for a in sys.argv[1:]] or [4,5,6]
    for m in ms:
        xs=gen_depth(m,9)
        stats={}
        for x in xs:
            w=[0]+[i+m*x[i] for i in range(1,m)]
            d9=invariants(w,m,9)
            if d9['alpha'] is None: pass
            # p8=0 check via primitives at level 8? Need p array; reuse compute
            d = C9.compute(x,m,9)
            if d['p'][8] != 0: continue
            # compute chain R9, R8, R7, R6, R5
            ws=[w]
            for q in [9,8,7,6,5]:
                ws.append(trunc(ws[-1],m,q))
            Rs=[]
            for idx,q in enumerate([9,8,7,6,5]):
                R,dd=defect(ws[idx],m,q)
                Rs.append(R)
            G9=d9['G']
            # verify recursion
            Gs=[invariants(ws[i],m,9-i)['G'] for i in range(5)]  # q=9,8,7,6,5
            # G at q=4? stop at q=5 (ws[4]), then G5 proved
            s1=Rs[0]+Rs[1]
            s2=s1+Rs[2]
            s3=s2+Rs[3]
            for key,val in [('R9',Rs[0]),('R9+R8',s1),('R9+R8+R7',s2),('R9+R8+R7+R6',s3)]:
                if key not in stats or val<stats[key][0]:
                    stats[key]=(val, d['n'], d['p'], x, Rs, Gs)
        print('m',m)
        for k,v in stats.items(): print('  ',k,'min',v[0],'n',v[1],'p',v[2],'x',v[3],'Rs',v[4],'Gs',v[5])
