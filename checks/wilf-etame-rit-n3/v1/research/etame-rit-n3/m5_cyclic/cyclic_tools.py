#!/usr/bin/env python3
"""Exact cyclic/additive tools for residue injection on 3-variable downsets.

All computations use Python integers only.  No floating point is used in any
predicate or assertion in this package.
"""
import math
from itertools import product

def factor_prime_powers(m):
    """Return list of (p,e,q=p**e) for prime powers in m (m>1)."""
    out=[]; n=m; p=2
    while p*p<=n:
        if n%p==0:
            e=0; q=1
            while n%p==0:
                n//=p; e+=1; q*=p
            out.append((p,e,q))
        p += 1 if p==2 else 2
    if n>1:
        out.append((n,1,n))
    return out

def divisors(m):
    return [d for d in range(1,m+1) if m%d==0]

def prime_divisors(m):
    return [p for p,_,_ in factor_prime_powers(m)]

def phi_residue(u,a,m):
    return (u[0]*a[0]+u[1]*a[1]+u[2]*a[2]) % m

def residue_counts(X,a,q):
    c=[0]*q
    a0,a1,a2=a[0]%q,a[1]%q,a[2]%q
    for x,y,z in X:
        c[(a0*x+a1*y+a2*z)%q]+=1
    return c

def balanced_mod_q(X,q,m):
    """All a in (Z/q)^3 such that phi_a mod q hits every residue m/q times.
    Necessary whenever q|m and phi is injective mod m (in fact uniform counts)."""
    if m%q:
        raise ValueError('q must divide m')
    target=m//q
    sols=[]
    qm=[(x%q,y%q,z%q) for (x,y,z) in X]
    for a0 in range(q):
        for a1 in range(q):
            for a2 in range(q):
                cnt=[0]*q
                ok=True
                for x,y,z in qm:
                    r=(a0*x+a1*y+a2*z)%q
                    cnt[r]+=1
                    if cnt[r]>target:
                        ok=False; break
                if ok and all(v==target for v in cnt):
                    sols.append((a0,a1,a2))
    return sols

def balanced_mod_q_exists(X,q,m):
    return bool(balanced_mod_q(X,q,m))

def crt_two(r1,q1,r2,q2):
    """Unique r mod q1*q2 with r=r1 mod q1, r=r2 mod q2; gcd(q1,q2)=1."""
    inv=pow(q1,-1,q2)
    t=((r2-r1)*inv)%q2
    return r1+q1*t

def crt_triple_compatible(tq_list):
    """Combine list [(triple mod q, q), ...] pairwise coprime q."""
    out=[0,0,0]; mod=1
    for v,q in tq_list:
        for j in range(3):
            out[j]=crt_two(out[j],mod,v[j],q)
        mod*=q
    return tuple(out), mod

def injective_by_crt_balanced(X,m):
    """Exact injection search using unbalanced? No: restrict to balanced mod each
    prime power q|m (necessary), combine by CRT, then check full residues.
    Returns a triple or None.  Equal in power to exact search."""
    if len(X)!=m:
        raise ValueError('use |X|=m')
    fac=factor_prime_powers(m)
    # For m prime, balanced_mod_q is exact but loops q^3; caller may prefer
    # the bitmask direct routine.  This routine is intended for composite m.
    choices=[]
    for p,e,q in fac:
        sols=balanced_mod_q(X,q,m)
        if not sols:
            return None
        choices.append((sols,q))
    # If only one prime power, balanced mod m is already exact injection.
    if len(choices)==1:
        return choices[0][0][0] if choices[0][0] else None
    # Enumerate Cartesian product of candidate triples for each q.
    for combo in product(*[c[0] for c in choices]):
        a,_=crt_triple_compatible([(combo[i],choices[i][1]) for i in range(len(choices))])
        seen=set()
        ok=True
        for u in X:
            r=phi_residue(u,a,m)
            if r in seen:
                ok=False; break
            seen.add(r)
        if ok:
            return a
    return None

def centroid_vector(X,m):
    return tuple(sum(u[i] for u in X)%m for i in range(3))

def centroid_obstruction_cert(X,m):
    """For odd m, return (u, lambda, S) if S=lambda*u mod m with gcd(lambda,m)=1
    and u in X\\{0}; this proves non-injectivity mod m.
    For even m only returns certificates where m odd (RHS sum residues =0)."""
    if m%2==0:
        return None
    S=centroid_vector(X,m)
    for u in X:
        if u==(0,0,0): continue
        um=tuple(t%m for t in u)
        for lam in range(1,m):
            if math.gcd(lam,m)!=1: continue
            if all((lam*um[i]-S[i])%m==0 for i in range(3)):
                return (u,lam,S)
    return None

def moment_congruence_holds(X,a,m,q,k):
    """Check sum (a.u)^k mod q equals (m/q) sum r^k mod q; exact integer pow.
    Necessary for every q|m, k>=1 when phi_a maps X bijectively to Z_m."""
    if m%q: return False
    lhs=sum(pow(phi_residue(u,a,q),k,q) for u in X) % q
    mult=m//q
    rhs=(mult*sum(pow(r,k,q) for r in range(q)))%q
    return lhs==rhs

def is_downset(X):
    Xs=set(X)
    if (0,0,0) not in Xs: return False
    for u in Xs:
        for i in range(3):
            if u[i]>0:
                v=(u[0]-(i==0),u[1]-(i==1),u[2]-(i==2))
                if v not in Xs: return False
    return True

def simplex(d):
    return frozenset((i,j,k) for i in range(d+1) for j in range(d+1)
                     for k in range(d+1) if i+j+k<=d)

def Xd(d):
    q=d+1
    return frozenset([(i,0,k) for i in range(q) for k in range(q-i)] +
                     [(0,j,k) for j in range(q) for k in range(q-j)])

def Yd(d):
    assert d%2==1
    return Xd(d) | {(1,1,0)}

def xd_injection_triple(d):
    q=d+1
    return (1%(q*q), q%(q*q), (q+1)%(q*q))
