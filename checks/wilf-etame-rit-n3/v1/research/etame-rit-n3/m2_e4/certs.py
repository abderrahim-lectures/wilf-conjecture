#!/usr/bin/env python3
"""Search exact integrality certificates for infeasibility of Kunz lifts."""
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from math import gcd
from functools import reduce

def rational_vec(x, maxden=10**6):
    return [max(Fraction(0), Fraction(float(v)).limit_denominator(maxden)) for v in x]

def clear_den(fracs):
    den=1
    for f in fracs:
        den=den*f.denominator//gcd(den,f.denominator)
    ints=[int(f*den) for f in fracs]
    g=0
    for v in ints: g=gcd(g,abs(v))
    if g>1: ints=[v//g for v in ints]; den//=g
    return ints, den

def find_integrality_certificate(A,b):
    """Find (i,j,C,mult_u,mult_v,L) proving no integer k satisfies A k <= b:
       u^T A = C(e_i-e_j), v^T A = C(e_j-e_i), u,v>=0 integer,
       u^T b = L, v^T b = -L, and C does not divide L (or no multiple of C in interval)."""
    n=len(A); Aarr=np.array(A,dtype=float); barr=np.array(b,dtype=float)
    for i in range(3):
        for j in range(3):
            if i==j: continue
            vec=np.zeros(3); vec[i]=1; vec[j]=-1
            res=linprog(c=np.zeros(n), A_eq=Aarr.T, b_eq=vec, bounds=[(0,None)]*n, method='highs')
            if not res.success: continue
            y=rational_vec(res.x)
            # exact check y^T A = vec
            if any(sum(y[r]*A[r][t] for r in range(n)) != Fraction(1 if t==i else (-1 if t==j else 0)) for t in range(3)):
                continue
            u_int,Cu=clear_den(y)
            # also need v for opposite: y itself gives C*(e_i-e_j); for opposite use -? need separate
            res2=linprog(c=np.zeros(n), A_eq=Aarr.T, b_eq=-vec, bounds=[(0,None)]*n, method='highs')
            if not res2.success: continue
            z=rational_vec(res2.x)
            if any(sum(z[r]*A[r][t] for r in range(n)) != Fraction(-1 if t==i else (1 if t==j else 0)) for t in range(3)):
                continue
            v_int,Cv=clear_den(z)
            # scale both to same C? inequalities C1 delta <= U, C2(-delta)<=V -> delta<=U/C1, -delta<=V/C2 => delta >= -V/Cv? combine:
            # take C=lcm(Cu,Cv); multiply u by C/Cu, v by C/Cv
            L=Cv; # lcm
            # compute lcm
            from math import lcm
            C=lcm(Cu,Cv)
            uu=[val*(C//Cu) for val in u_int]
            vv=[val*(C//Cv) for val in v_int]
            # verify exact
            zl=[sum(uu[r]*A[r][t] for r in range(n)) for t in range(3)]
            zr=[sum(vv[r]*A[r][t] for r in range(n)) for t in range(3)]
            if zl!=[C if t==i else (-C if t==j else 0) for t in range(3)]: continue
            if zr!=[-C if t==i else (C if t==j else 0) for t in range(3)]: continue
            U=sum(uu[r]*b[r] for r in range(n))
            V=sum(vv[r]*b[r] for r in range(n))
            # inequalities: C delta <= U ; -C delta <= V => delta >= -V/C ; need no integer delta with -V/C <= delta <= U/C
            # find ceil(-V/C) <= floor(U/C)
            lo=(-V + C -1)//C if (-V)%C else (-V)//C  # Python floor? use ceildiv
            import math
            lo=math.ceil(Fraction(-V,C)); hi=math.floor(Fraction(U,C))
            if lo>hi:
                return dict(i=i,j=j,C=C,u=uu,v=vv,U=U,V=V)
    return None
