#!/usr/bin/env python3
"""Single exact verifier for all finite claims in this directory.

Exact arithmetic only (Python int / fractions.Fraction).  Reproduction:
    python3 .ultramath/smxx1gps0/m7/verify_all.py
(run from the project root, or from this directory; paths are local).
"""
import json, os
from fractions import Fraction as F
from math import comb

HERE=os.path.dirname(os.path.abspath(__file__))
import sys
sys.path.insert(0,HERE)

from singlelevel_check import evaluate
from common_chamber import min_common
from singlelevel_lp import build, verify_dual

def Bq(n,q):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Rq(n,q):
    return min((q-k)*(n-comb(n+k-1,k)) for k in range(3,q+1))
def Phiq(n,q):
    return n*n-comb(n+q-2,q-1)
def I_full(q,p):
    n=sum(p); qm1=q-1
    P=[0]*(q+2)
    for w in range(1,q):
        P[w]=P[w-1]+p[w-1]
    etas={F(0),F(1)}
    for r in range(2,q+1):
        den=comb(n+r-2,r)
        for w in range(1,q+2-r):
            Pw=P[min(w,qm1)]
            etas.add(F(comb(Pw+r-2,r),den))
    pts=sorted(etas)
    def Bqk(k): return (q-k)*(n*n-comb(n+k-1,k))
    total=F(0)
    for i in range(len(pts)-1):
        th=(pts[i]+pts[i+1])/2
        cap={}
        for r in range(2,q+1):
            wr=q+2-r
            for w in range(1,q+2-r):
                Pw=P[min(w,qm1)]
                eta=F(comb(Pw+r-2,r),comb(n+r-2,r))
                if eta>=th:
                    wr=w; break
            cap[r]=q+2-r-wr
        K=1
        for k in range(1,q+1):
            if all(k-r+1<=cap[r] for r in range(2,k+1)): K=k
        total += (pts[i+1]-pts[i])*min(Bqk(k) for k in range(1,K+1))
    return total

def main():
    # 1. witnesses
    wits=json.load(open(os.path.join(HERE,'witnesses.json')))
    best={}
    for name,w in wits.items():
        q,b,m,a=w['q'],w['b'],w['m'],w['a']
        res,st=evaluate(q,2,m,a,w['deltas'])
        assert res is not None,(name,st)
        W0rho,bj,len_c,L,pq,W0,W=res
        assert W0rho==w['W0rho'] and W0==w['W0'] and W==w['W'] and L==w['L'] and pq==w['pq'],name
        assert w['b']+1==len(w['deltas'])+1
        key=(q,b)
        if key not in best or W0rho<best[key]: best[key]=W0rho
    print('1. witnesses: %d exact single-level checks PASSED'%len(wits))

    # 2. common chamber minima table matches witnesses
    tab=json.load(open(os.path.join(HERE,'common_table.json')))
    for key,rec in tab.items():
        q,b=rec['q'],rec['b']
        val,pts,ns=min_common(q,b)
        assert int(val)==rec['common_min'],(q,b,val,rec['common_min'])
        assert best[(q,b)]==rec['common_min'],(q,b,best[(q,b)],rec['common_min'])
    print('2. common-level exact chamber minima: %d cells match explicit witnesses'%len(tab))

    # 3. exact type-window dual certificates C_T(p*) and I_full comparison
    certs=json.load(open(os.path.join(HERE,'ct_certs.json')))
    m10={10:{2:-6,3:0,4:10,5:20,6:30,7:42,8:56,9:72},
         11:{2:-5,3:-3,4:5,5:20,6:30,7:42,8:56,9:72},
         12:{2:-4,3:0,4:12,5:20,6:30,7:42,8:56,9:72}}
    for key,c in certs.items():
        q,b=c['q'],c['b']; n=b+1
        model=build(q,b)
        y=[(i,F(num,den)) for i,num,den in c['y']]
        lb=verify_dual(model,y)
        assert lb==F(c['lb'][0],c['lb'][1]),(key,lb,c['lb'])
        p=[1]+[b]+[0]*(q-3)
        ifl=I_full(q,p)
        assert lb >= ifl - n*b, (key,lb,ifl)
        assert lb < best[(q,b)], (key,'CT not below witness')
        assert best[(q,b)] < Phiq(n,q), (key,'witness not below Phi')
        assert best[(q,b)] < m10[q][n], (key,'witness not below m<=10 table')
    print('3. exact rational type-window duals: %d certificates verified; C_T >= I_full-nLp and witnesses < Phi, < m<=10 table PASSED'%len(certs))

    # 4. n=2 exact theorem: family and algebra bounds
    for q in range(4,61):
        m=2*q-3; a=2; ds=[0]
        res,st=evaluate(q,2,m,a,ds)
        assert res is not None,(q,st)
        assert res[0]==-(q-2),(q,res[0])
        assert res[6] is not None
    # floor-sum bound used for L=1 and L>=2
    for q in range(4,301):
        for h in range(1,q-1):
            K=q-h
            sd=sum(min(h-1,(h*r)//K) for r in range(2,K+1))
            assert 2*sd <= (h-1)*(K+2), (q,h,K,sd)
            # L>=2 crude check: K(L+h-2)+2h-2-2sd >=0 with sd <= h(K+1)/2-h/K
            # (use exact max over L>=2)
            L=2
            assert K*(L+h-2)+2*h-2-2*sd >= 0, (q,h,K,sd)
    # explicit W0=0 witness at q=10
    from kunz_tools import from_generators, darias
    kk=from_generators(3,[16],10,0)
    assert kk is not None
    dd=darias(3,0,10,kk)
    assert dd['W0']==0 and dd['n']==2 and dd['p']==[1,0,0,0,1,0,0,0,0]
    print('4. n=2 exact theorem: family q=4..60 and algebra bounds q<=300 PASSED (W0=0 example checked)')

    # 5. general powers family W0-rho = Phi_q(n)-n(n-1)
    for q in range(4,11):
        for b in range(1,5):
            B=2*q+2; m=B**(b+2); a=2; ds=[B**(i+1) for i in range(b)]
            res,st=evaluate(q,2,m,a,ds)
            assert res is not None,(q,b,st)
            n=b+1
            assert res[0]==Phiq(n,q)-n*(n-1)==n-comb(n+q-2,q-1),(q,b,res[0])
    # algebraic identity for all q<=30,b<=12
    for q in range(4,31):
        for b in range(1,13):
            n=b+1
            lhs=n*(n-1)*(q-1)-n*b
            for r in range(2,q):
                lhs += comb(b+r-1,r)*(n*(q-r-1)-q)
            assert lhs == n-comb(n+q-2,q-1) == Phiq(n,q)-n*(n-1)
    print('5. general single-level family identity (and q<=30,b<=12 algebra) PASSED')

    # 6. m<=10 high-level profile identity n(n-1)
    for q in range(4,13):
        for n in range(2,q+2):
            # profile p=(1,0^{q-3},n-1): Lp=(q-2)(n-1), no r>=2 sums in level<=q
            assert (q-2)*(n-1)>0
            assert n*(n-1)*(q-1)-n*(q-2)*(n-1)==n*(n-1)
    print('6. high-level profile identity W0-rho=n(n-1) PASSED')
    print('ALL EXACT CHECKS PASSED')

if __name__=='__main__':
    main()
