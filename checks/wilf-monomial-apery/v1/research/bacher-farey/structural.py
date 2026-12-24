"""Structural exact invariants for Bacher's constructed semigroups without
enumerating the whole semigroup.  Exact integer arithmetic."""
import sys
from fractions import Fraction
from math import comb
sys.path.insert(0,'research/bacher-farey')
from bacher_lib import farey_predecessor, E0_forms, multichoose
from bounds import Phi, Bq, Lp, test_bounds

def bacher_minimal_structural(h, a, b, l, Delta=None):
    """Exact invariants of S_hat(h,a/b,Delta) (Delta a B_h set containing 0,
    |Delta| = l-1, d=max Delta) assuming Prop 9 (split, x=0, canonical).
    Returns same dict keys as analyse() plus E0,x,Delta."""
    if Delta is None:
        Delta = [0] + [(h+1)**i for i in range(l-2)]
    Delta = sorted(set(Delta))
    assert len(Delta) == l-1 and 0 in Delta
    ap, bp = farey_predecessor(a,b,h)
    d = max(Delta)
    m = (b+bp)*(h*d+1) - b*bp*d
    base = (a+ap)*(h*d+1) - a*bp*d
    Gamma = [base + delta for delta in Delta]
    if base <= m:
        raise ValueError(f"invalid Bacher parameters: base={base} <= m={m} (a/b={a}/{b} must give Gamma>m)")
    c = h*max(Gamma) + 1 - m
    q = (c + m - 1)//m
    rho = q*m - c
    # q must equal floor(h ap/bp) when x(0)=0
    q_struct = (h*ap)//bp
    assert q == q_struct, (h,a,b,l,q,q_struct)
    r = E0_forms(h,a,b,l)
    E0 = r['E10']
    s_i = r['s_i']; s = r['s']
    ell = sum(((h-i)*ap)//bp * s_i[i] for i in range(h))
    # profile from levels of Gamma
    def level(x): return (x+rho)//m
    prof = [0]*(q-1)
    prof[0] = 1  # m itself lies in I_1 = [m-rho, 2m-rho)
    for g in Gamma:
        j = level(g)
        assert 1 <= j <= q-1, (g,j,q,m,rho)
        prof[j-1] += 1
    n = l
    p_q = m - s
    e = n + p_q
    W0 = n*ell - q*s + rho
    W = e*ell - c
    assert W0 == E0 + l*0 + rho, (h,a,b,l,W0,E0,rho)
    assert W == W0 + p_q*(ell-q)
    d_out = {'m':m,'c':c,'q':q,'rho':rho,'n':n,'e':e,'ell':ell,
             'd_q':s,'p_q':p_q,'profile':prof,'W0':W0,'W':W,
             'Apery':None,'Pleft':[m]+Gamma,'P':[m]+Gamma,
             'L':None,'E0':E0,'x':0,'Delta':Delta,'ap':ap,'bp':bp}
    return d_out

def bacher_family_m(h, a, b, l, m, Delta=None, x=None):
    """Semigroup S = <m, Gamma>_c in the b=h split family (or general split
    with given m): c = h*max(Gamma)+1-m?  For b=h, c=(a-1)m.
    Here we use the split-family form of Section 5.1: c=(a-1)*m when b=h."""
    raise NotImplementedError
