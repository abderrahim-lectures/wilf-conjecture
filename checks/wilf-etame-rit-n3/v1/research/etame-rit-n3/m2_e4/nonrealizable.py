#!/usr/bin/env python3
"""Exact non-realizability certificates for the three size-14 residue-injective shapes."""
import json, math
from fractions import Fraction
from realize import constraints_for_lift, lift_feasible
from certs import find_integrality_certificate
from lib import divset_invariants
from inject import find_injection

# Repaired shapes (from the exact size scan); all are degree-2 simplex + 4 degree-3 monomials.
X_A = frozenset([
 (0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),
 (1,0,0),(1,0,1),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1)])
X_Ap = frozenset([(x,z,y) for (x,y,z) in X_A])  # swap y,z (the second orbit member)
X_B = frozenset([
 (0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,2,0),(0,3,0),
 (1,0,0),(1,0,1),(1,1,0),(1,1,1),(2,0,0),(3,0,0)])
SHAPES=[('X_A',X_A),('X_Ap',X_Ap),('X_B',X_B)]

def all_injections(X,m):
    Xl=list(X); out=[]
    for a in range(m):
        for b in range(m):
            for c in range(m):
                if len({(u[0]*a+u[1]*b+u[2]*c)%m for u in Xl})==m:
                    out.append((a,b,c))
    return out

def verify_certificate(A,b,cert):
    i,j,C=cert['i'],cert['j'],cert['C']; u,v,U,V=cert['u'],cert['v'],cert['U'],cert['V']
    assert i!=j and C>0
    assert len(u)==len(A)==len(v)
    assert all(isinstance(x,int) and x>=0 for x in u+v)
    # exact row combination identities: u^T A = C(e_i-e_j), v^T A = -C(e_i-e_j)
    for t in range(3):
        rhs_u = C if t==i else (-C if t==j else 0)
        rhs_v = -C if t==i else (C if t==j else 0)
        assert sum(u[r]*A[r][t] for r in range(len(A)))==rhs_u
        assert sum(v[r]*A[r][t] for r in range(len(A)))==rhs_v
    assert U==sum(u[r]*b[r] for r in range(len(A)))
    assert V==sum(v[r]*b[r] for r in range(len(A)))
    # integer delta would satisfy -V <= C*delta <= U
    lo = -((-(-V))//C)  # ceil(-V/C) careful
    lo = -(V//C) if V%C==0 else -((V)//C) # let's use Fraction below exactly
    lo = math.ceil(Fraction(-V,C))
    hi = math.floor(Fraction(U,C))
    assert lo>hi, ('certificate does not exclude integers',lo,hi,U,V,C)
    return True

def analyze_shape(name,X):
    m=len(X)
    assert m==14
    assert all(tuple(u) for u in X) and (0,0,0) in X
    # downset
    for u in X:
        for t in range(3):
            if u[t]>0:
                w=list(u); w[t]-=1
                assert tuple(w) in X
    assert sum(1 for u in X if sum(u)==1)==3
    inv=divset_invariants(X)
    maxm=[u for u in X if not any(tuple(u[t]+(1 if s==t else 0) for t in range(3)) in X for s in range(3))]
    assert inv['D']==10 and inv['vm']==6 and inv['margin']==4 and len(maxm)==4
    inj=all_injections(X,m)
    certs=[]
    for phi in inj:
        A,b,info=constraints_for_lift(X,phi,m)
        cert=find_integrality_certificate(A,b)
        assert cert is not None, (name,phi,'no certificate found')
        assert verify_certificate(A,b,cert)
        certs.append({'phi':list(phi),'cert':cert,'constraints':{'A':A,'b':b}})
    return dict(name=name,m=m,margin=inv['margin'],vm=inv['vm'],D=inv['D'],corners=len(maxm),
                n_injections=len(inj),certificates=certs)

if __name__=='__main__':
    out=[]
    for name,X in SHAPES:
        res=analyze_shape(name,X)
        print(name,'m',res['m'],'margin',res['margin'],'vm',res['vm'],'D',res['D'],
              'corners',res['corners'],'#injective phi',res['n_injections'],'ALL CERTIFIED')
        out.append(res)
    # positive controls: B_4 is realizable; certificate search must fail
    from book_family import book
    X4=book(4); m4=16; phi4=(1,4,5)
    A4,b4,_=constraints_for_lift(X4,phi4,m4)
    assert find_integrality_certificate(A4,b4) is None
    assert lift_feasible(X4,phi4,m4) is True
    # tiny realizable control m=4
    X2=book(2); phi2=(1,2,3)
    assert lift_feasible(X2,phi2,4) is True
    # negative control: a wild non-injective 3-var shape has no injection
    WILD=frozenset([(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,1,0)])
    assert divset_invariants(WILD)['margin']<0
    assert find_injection(WILD,3,len(WILD)) is None
    with open('nonrealizable_certificates.json','w') as f:
        json.dump(out,f,indent=1)
    print('CONTROLS PASSED: B_4 realizable, m=4 realizable, wild shape non-injective; certificates saved')
