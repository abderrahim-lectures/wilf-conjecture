#!/usr/bin/env python3
"""Build the lifted monomial ideal J_w in P=k[Y_b : b in B=A\\{m}] attached
to Q_w by killing monomials whose image in Q_w is zero.  Under collision-free
hypotheses P/J_w = Q_w; in general P/J_w is the multiset cover.
Compute exact S4 quantities (lengths, pure bounds, CI, Prop 7.1 condition)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from itertools import combinations_with_replacement

def monomial_exponents_iterator(s, maxdeg):
    """All exponent tuples in N^s with total degree <= maxdeg."""
    def rec(i, rem, cur):
        if i == s:
            yield tuple(cur); return
        for e in range(rem + 1):
            cur.append(e)
            yield from rec(i + 1, rem - e, cur)
            cur.pop()
    yield from rec(0, maxdeg, [])

def build_band_monomial_ideal(S, w, maxdeg=None):
    m=S['m']; rho=S['rho']; q=S['q']; c=S['c'];
    inS=make_inS(S)
    A=sorted(set(S['P']) & set(range(c)))
    B=[b for b in A if b != m]
    s=len(B)
    if s==0:
        return B, tuple(), None
    if maxdeg is None:
        maxdeg = 2*q + 4
    gens=[]
    def killed_exp(exps):
        r=sum(exps)
        if r==0: return False
        nu=sum(e*b for e,b in zip(exps,B))
        # U divergence: nu in (r-1)Atilde? We need compute; approximate by
        # checking representation with fewer nonzero from Atilde; but for monomials
        # in B, if nu in (r-1)Atilde possible with adding 0 or other elements.
        # For now use J_Ap / high cutoff only; verify later against Q_w Hilbert.
        if inS(nu - m): return True
        if nu >= (r + w)*m - rho: return True
        return False
    # But need U condition too: nu in (r-1)Atilde.  Compute r-1 sumsets of Atilde.
    Atilde=[0]+A
    tilde=[set() for _ in range(maxdeg+2)]; tilde[0]={0}
    for r in range(1,maxdeg+2):
        tilde[r]={x+b for x in tilde[r-1] for b in Atilde}
    def killed_exp_full(exps):
        r=sum(exps)
        if r==0: return False
        nu=sum(e*b for e,b in zip(exps,B))
        if nu in tilde[r-1]: return True
        if inS(nu-m): return True
        if nu >= (r+w)*m - rho: return True
        return False
    # scan monomials by degree increasing; include minimal gens
    for r in range(1, maxdeg+1):
        for exps in combinations_with_replacement(range(s), r):
            v=[0]*s
            for i in exps: v[i]+=1
            v=tuple(v)
            if killed_exp_full(v):
                if not any(is_divisible(v,g) for g in gens):
                    gens.append(v)
    gens=minimise(gens)
    return B, gens, tilde

def analyze(S,w,maxdeg=None):
    B, gens, tilde = build_band_monomial_ideal(S,w,maxdeg)
    s=len(B)
    if s==0: return None
    I=gens
    # pure bounds should exist
    if not is_zero_dimensional(I,s):
        return dict(error='not_zero_dim', B=B, gens=I, maxdeg=maxdeg)
    RI=length_R_mod_I(I,s)
    II2=length_I_mod_I2(I,s)
    ab=pure_bounds(I,s)
    RJ=1
    for a in ab: RJ*=a
    I2=ideal_square(I)
    J=minimise([tuple(ab[i] if j==i else 0 for j in range(s)) for i in range(s)])
    IJ=ideal_product(I,J)
    return dict(B=B, s=s, gens=I, ell_R_I=RI, ell_I_I2=II2,
                pure_bounds=ab, ell_R_J=RJ, CI=is_complete_intersection(I,s),
                I2_eq_IJ=(set(I2)==set(IJ)),
                prop71=(II2 - s*RI == RJ - RI) if set(I2)==set(IJ) else None)

if __name__=='__main__':
    levels,counts=enumerate_numerical_semigroups_by_genus(6)
    shown=0
    for g in range(1,7):
        for gaps in levels[g]:
            S=semigroup_from_gaps(gaps)
            if S['n']<2 or S['q']<2: continue
            # only small boxes
            w=min(S['q'], max(1,S['q']-1))
            res=analyze(S,w,maxdeg=2*S['q']+2)
            if res is None: continue
            print('g',g,'gaps',sorted(gaps),'q,e,n,ell,dq',S['q'],S['e'],S['n'],S['ell'],S['dq'],
                  'w',w,'s',res.get('s'),'len',res.get('ell_R_I'),'II2',res.get('ell_I_I2'),
                  'pure',res.get('pure_bounds'),'CI',res.get('CI'),'eqIJ',res.get('I2_eq_IJ'),'prop71',res.get('prop71'))
            shown+=1
            if shown>=12: raise SystemExit
