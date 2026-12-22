#!/usr/bin/env python3
import sys, time
from math import comb
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth

def compute(x, m, q=9):
    w = [0] + [i + m*x[i] for i in range(1, m)]
    c = max(w) - m + 1
    rho = q*m - c
    assert 0 <= rho < m
    def lev(z): return (z + rho)//m
    prim = [False]*m
    for i in range(1, m):
        d = w[i]
        isprim = True
        for r in range(1, m):
            wr = w[r]
            if wr >= d: continue
            s = (i - r) % m
            if s == 0: continue
            ws = w[s]
            if wr + ws <= d and (d - wr - ws) % m == 0:
                isprim = False; break
        prim[i] = isprim
    P = [m] + [w[i] for i in range(1,m) if prim[i]]
    n = sum(1 for z in P if z < c)
    p = [0]*(q+1)
    for z in P:
        j = lev(z)
        if 0 <= j <= q: p[j] += 1
        else: raise AssertionError(('lev', j, z))
    alpha = [0]*(q+1)
    alpha[0] = 1
    for i in range(1,m):
        j = lev(w[i])
        if j <= q-1:
            alpha[j] += 1
        elif j == q:
            if not prim[i]: alpha[q] += 1
        else:
            raise AssertionError(('level out', j, i, w[i], c, rho))
    Lsize = sum((q-i)*alpha[i] for i in range(q))
    dq = sum(alpha)
    W0 = n*Lsize - q*dq + rho
    Phi9 = n*n - comb(n+7,8)
    G9 = W0 - Phi9
    C = sum(alpha[:q])
    R9 = (n-1)*C - q*alpha[q] + comb(n+q-3, q-1)
    # T depth 8
    cT = c - m
    rhoT = 8*m - cT
    assert rhoT == rho
    wT = [0]*m
    for i in range(1,m):
        if w[i] < cT: wT[i] = w[i]
        else:
            k = (cT - i + m - 1)//m
            wT[i] = i + k*m
    assert max(wT) - m + 1 == cT
    def comp(w, mm, qq):
        cc = max(w)-mm+1; rr = qq*mm-cc
        def lv(z): return (z+rr)//mm
        pr=[False]*mm
        for i in range(1,mm):
            d=w[i]; ok=True
            for r in range(1,mm):
                wr=w[r]
                if wr>=d: continue
                s=(i-r)%mm
                if s==0: continue
                if wr+w[s]<=d and (d-wr-w[s])%mm==0: ok=False;break
            pr[i]=ok
        PP=[mm]+[w[i] for i in range(1,mm) if pr[i]]
        nn=sum(1 for z in PP if z<cc)
        aa=[0]*(qq+1); aa[0]=1
        for i in range(1,mm):
            j=lv(w[i])
            if j<=qq-1: aa[j]+=1
            elif j==qq:
                if not pr[i]: aa[qq]+=1
            else: raise AssertionError(('T level',j))
        LL=sum((qq-i)*aa[i] for i in range(qq)); dd=sum(aa)
        WW0=nn*LL-qq*dd+rr
        return nn, aa, WW0, cc, rr
    nT, aT, W0T, cT2, rT = comp(wT, m, 8)
    Phi8 = nT*nT - comb(nT+6,7)
    G8T = W0T - Phi8
    if p[8] == 0:
        assert nT == n, (nT,n)
        assert G9 == G8T + R9, (G9, G8T, R9)
    return dict(n=n, p=p[:q], alpha=alpha, c=c, rho=rho, W0=W0, G9=G9, R9=R9, G8T=G8T, C=C, alphaq=alpha[q])

if __name__ == '__main__':
    ms = [int(a) for a in sys.argv[1:]] or [5,6,7,8]
    for m in ms:
        t0=time.time()
        xs = gen_depth(m, 9)
        cnt=0; negR=0; minR=None; minG=None; ex=[]
        for x in xs:
            d = compute(x, m, 9)
            if d['p'][8] != 0: continue
            cnt += 1
            if d['R9'] < 0:
                negR += 1
                if len(ex)<10: ex.append((x,d['n'],d['p'],d['R9'],d['G8T'],d['G9']))
            if minR is None or d['R9'] < minR[0]: minR=(d['R9'], d['n'], d['p'], x, d['G8T'], d['G9'])
            if minG is None or d['G9'] < minG[0]: minG=(d['G9'], d['n'], d['p'], x, d['R9'])
        print(f'm={m}: depth9 total={len(xs)} p8=0={cnt} negR9={negR} time={time.time()-t0:.1f}')
        print('   min R9:', minR)
        print('   min G9:', minG)
        for e in ex: print('   NEG:', e)
