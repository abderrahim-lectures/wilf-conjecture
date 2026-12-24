"""Project bounds and obstruction predicates (exact integer/rational)."""
from math import comb
from fractions import Fraction

def Phi(q, n):
    return n*n - comb(n+q-2, q-1)

def Bq(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def Bq_argmin(q, n):
    vals = [(q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1)]
    mn = min(vals)
    return [k+1 for k,v in enumerate(vals) if v == mn]

def Lp(profile):
    # profile = [p_1,...,p_{q-1}]
    return sum((j-1)*profile[j-1] for j in range(1, len(profile)+1))

def M_val(s):
    """M(s) = max_{1<=r<=s-1} r(s-r)/(r+1), exact Fraction; 0 if s<=1."""
    if s <= 1: return Fraction(0)
    return max(Fraction(r*(s-r), r+1) for r in range(1, s))

def test_bounds(d):
    """d is analyse() output. Returns dict of values and violations."""
    q, n, rho, W0, W = d['q'], d['n'], d['rho'], d['W0'], d['W']
    ell, p_q, e = d['ell'], d['p_q'], d['e']
    prof = d['profile']
    lp = Lp(prof)
    B = Bq(q, n)
    band = W0 - rho + n*lp
    comp_lhs = ell*W0
    comp_rhs = (ell - q)*(n*ell - d['c'])
    res = {
        'Phi': Phi(q,n), 'B': B, 'B_argmin': Bq_argmin(q,n),
        'Lp': lp, 'band_lhs': band, 'band_margin': band - B,
        'Phi_ok': W0 >= Phi(q,n), 'B_ok': W0 >= B,
        'band_ok': band >= B,
        'strict_ok': (band >= B+1) if (q>=7 and 2<=n<=q-1) else None,
        'completion_lhs': comp_lhs, 'completion_rhs': comp_rhs,
        'completion_gap': q*W,  # identity qW = |L|W0 - (|L|-q)(n|L|-c)
        'completion_ok': comp_lhs >= comp_rhs,
        'obstruction_n_ge_5': n >= 5,
        'obstruction_pq_lt_M': p_q < M_val(n-1),
        'obstruction_e_le_2n_2': e <= 2*n - 2,
        'obstruction_e_lt_m_over_3': 3*e < d['m'],
        'obstruction_ell_ge_3q': ell >= 3*q,
    }
    return res
