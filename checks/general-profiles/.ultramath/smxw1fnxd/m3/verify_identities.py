#!/usr/bin/env python3
"""Exact checks for swarm smxw1fnxd member m3 (deletion/truncation direction).
All arithmetic is Python integers; no floats in assertions.
"""
from math import comb, gcd
from fractions import Fraction
import itertools, random
from explore import analyze_c, delta_components

def Phi(q,n):
    return n*n - comb(n+q-2,q-1)

def slack_identity_check(r):
    q,n,rho=r['q'],r['n'],r['rho']
    K,S,_,nLp=delta_components(r)
    Delta=K+S
    # exact slack from definitions
    slack=r['W0']-Phi(q,n)
    assert slack == Delta + rho - nLp, (slack,Delta,rho,nLp)
    # d2/m2 equivalent form
    D=sum(r['b'][2:q+1])
    J=sum(j*r['b'][j] for j in range(2,q+1))
    assert r['d_q']==n+D==r['d_q_formula']
    assert slack == n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n+rho-nLp+(n-1)*q*D-n*J
    return slack,Delta,nLp

def truncation_check(P,c):
    r=analyze_c(P,c)
    q=r['q']; m=r['m']; cT=r['c']-m
    T=analyze_c([p for p in r['P_L'] if p<cT]+list(range(cT,cT+m)),cT)
    # T must have q-1 same rho,n and profile p1..p_{q-2}
    assert T['q']==q-1 and T['rho']==r['rho'] and T['n']==r['n']
    assert T['pvec'][:q-1]==r['pvec'][:q-1]  # last entry of S profile is 0 (or T ignores it)
    n=r['n']; H=n+sum(r['b'][2:q])
    Bq1=comb(n+q-3,q-1); bq=r['b'][q]
    R=(n-1)*H+Bq1-q*bq
    assert r['F']-T['F']==R, (r['F']-T['F'],R)
    return R,r,T

def max_deletion_test(r):
    """Return list of (x,level,slackU)."""
    P=r['P_L']; m=r['m']; c=r['c']; rho=r['rho']; q=r['q']
    xs=[x for x in P if x!=m]
    if not xs: return []
    h=max((x+rho)//m for x in xs)
    x=max([xx for xx in xs if (xx+rho)//m==h])
    u=analyze_c([p for p in P if p!=x],c)
    assert u['m']==m and u['c']==c and u['q']==q and u['rho']==rho and u['n']==r['n']-1
    return x,h,u

def main():
    print("=== identity checks on named examples ===")
    examples=[([19,26,27],90),([3,8],14),([22,24,27],90),
              ([10,36,37],65),([50,56,57],303),([7,10,46,50],44)]
    for P,c in examples:
        r=analyze_c(P,c)
        s,D,nLp=slack_identity_check(r)
        print(f"P={P} c={c}: q={r['q']} n={r['n']} rho={r['rho']} slack={s} Delta={D} nLp={nLp}")

    print("=== truncation identity ===")
    for P,c in [([10,36,37],65),([50,56,57],303),([3,8],14)]:
        R,r,T=truncation_check(P,c)
        print(f"P={P} c={c}: q={r['q']}->{T['q']} n={r['n']} R={R} slack {r['F']}->{T['F']}")

    print("=== d7 family q=7 shifted equality table ===")
    # D=7^(n-3), E={0,1,7,...,7^(n-3)}, e0=6D+1, m=7e0, rho=6e0,c=43e0,a=m+e0
    for n in [3,4,5]:
        D=7**(n-3); E=[0,1]+[7**i for i in range(1,n-2)] if n>=3 else [0]
        E=sorted(set(E))[:n-1]
        e0=6*D+1; m=7*e0; rho=6*e0; c=43*e0; a=m+e0
        P=[m]+[a+b for b in E]
        # use explicit Apéry/analysis; n=5 m=2065 still fast
        r=analyze_c(P,c)
        K,S,_,nLp=delta_components(r)
        assert r['q']==7 and r['n']==n and r['pvec'][:6]==[1,n-1,0,0,0,0]
        assert r['b'][2:8]==[0,comb(n,2),comb(n+1,3),comb(n+2,4),comb(n+3,5),comb(n+4,6)]
        assert K+S==0 and r['F']==r['rho']-nLp
        print(f"n={n}: m={m} c={c} rho={rho} slack={r['F']} rho-nLp={rho-nLp} Delta={K+S}")

    print("=== exceptional shifted table bound: (4/5)*C(n+5,6) >= n(n-1) ===")
    for n in range(2,30):
        lhs=Fraction(4,5)*comb(n+5,6); rhs=n*(n-1)
        assert lhs>=rhs
    print("checked n=2..29 OK")

    print("=== max-primitive deletion random sample, q=7, n>=3 ===")
    # local random generator (same distribution as sample_q7.py)
    from sample_q7 import random_semigroup_q
    rng=random.Random(20261220)
    cnt=0; violations=0; bad=[]
    for it in range(3000):
        r=random_semigroup_q(60,7,rng)
        if r is None or r['n']<3: continue
        cnt+=1
        x,h,u=max_deletion_test(r)
        K,S,_,nLp=delta_components(r); Ku,Su,_,nLpu=delta_components(u)
        dD=(K+S)-(Ku+Su); rhs=2*(h-1)*(r['n']-1)
        if u['F']>r['F']:
            violations+=1
            bad.append((r['n'],h,r['pvec'][:6],r['m'],r['c'],r['rho'],r['b'][2:8],u['F']-r['F']))
        if dD<rhs:
            # reported separately: should only happen on shifted equality table
            shifted = (r['b'][2:8]==[0,comb(r['n'],2),comb(r['n']+1,3),comb(r['n']+2,4),comb(r['n']+3,5),comb(r['n']+4,6)])
            print("  dD<rhs",dD,rhs,"n",r['n'],"prof",r['pvec'][:6],"shifted",shifted)
    print(f"random q=7 samples with n>=3: {cnt}; max-deletion slack violations: {violations}")
    for z in bad[:10]: print("  violation",z)

if __name__=='__main__':
    main()
