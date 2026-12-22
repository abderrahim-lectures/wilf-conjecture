"""Exact cell verification for the n=2, q=7 theorem (u=2 case; u=3..6 handled by hand).

For u=2: x = 2m + delta, beta = delta/m in [-alpha, 1-alpha), alpha = rho/m.
e_k = floor(k*beta + alpha),  K = max{k>=2 : 2k + e_k <= 7} (<=6),  K <= m/gcd(m,delta) - 1 <= m-1.
slack = 13 + rho - sum_{k=2}^K (4k - 7 + 2 e_k)   (since 17-2u = 13).
Sufficient:  sum_{k=2}^K (4k-7+2e_k) <= 10 + rho  (gives slack >= 3).
Using rho = alpha*m >= alpha*(K+1) it suffices to check, on every nonempty cell
   C(e_2,...,e_K) = {(beta,alpha): alpha in [0,1), beta in [-alpha, 1-alpha), e_k = floor(k beta + alpha)},
that   2*sum_k e_k + 2K^2 - 5K - 7 <= alpha*(K+1).
Cells are 2-d convex polygons (intersected with the strip); we minimise the linear function
   alpha*(K+1) - 2*sum e_k - (2K^2-5K-7)
over the closed cell by exact vertex enumeration.
"""
from fractions import Fraction as F
from itertools import product

def cell_vertices(e, K, alpha0):
    """Vertices of {alpha = alpha0} cap {j <= k*beta + alpha < j+1 for k=2..K}, beta in [-alpha, 1-alpha).
    Returns list of (beta) feasible values (as Fractions) for this fixed alpha0 -- used only on
    vertical lines through cell vertices of the alpha-coordinate."""
    # For fixed alpha0: beta must satisfy for all k: (e_k - alpha0)/k <= beta < (e_k+1-alpha0)/k
    lo = -alpha0; hi = 1 - alpha0
    for k in range(2, K+1):
        lo = max(lo, (F(e[k-2]) - alpha0)/k)
        hi = min(hi, (F(e[k-2]+1) - alpha0)/k)
    if lo < hi:
        return lo, hi
    return None

def critical_alphas(K):
    """alpha values where the cell structure can change: alpha = 0, and where for some k,j
    (j-alpha)/k = -alpha or = 1-alpha  =>  alpha = j/(k+1) or alpha = (j - k)/(k - 1)."""
    pts = {F(0), F(1)}
    for k in range(2, K+1):
        for j in range(-2, k+2):
            pts.add(F(j, k+1))
            if k > 1:
                pts.add(F(j - k, k - 1))
            pts.add(F(j, k))
    return sorted(x for x in pts if 0 <= x <= 1)

def check(Kmax=6):
    bad = []
    for K in range(2, Kmax+1):
        # e_k <= 7-2k  (need e_K <= 7-2K);  e_k >= -(k-1)
        ranges = [range(-(k-1), 7-2*k + 1) for k in range(2, K+1)]
        for e in product(*ranges):
            # K must be the max: need 2(K+1) + e_{K+1} > 7 automatically (floor <= 7-2(K+1) excluded)
            rhs_const = 2*sum(e) + 2*K*K - 5*K - 7
            # minimise alpha*(K+1) - rhs_const over the cell
            # the cell is convex polygon in (beta,alpha); alpha ranges over an interval whose
            # endpoints are among critical_alphas(K).  On each alpha-interval the cell is a cone,
            # and the minimum of a linear function of alpha alone is at an endpoint.
            alphas = critical_alphas(K)
            # collect feasible alpha endpoints: alpha such that cell nonempty
            feasible = []
            for a in alphas:
                r = cell_vertices(e, K, a)
                if r is not None:
                    feasible.append(a)
            # also check midpoints of consecutive feasible critical alphas
            extra = []
            for i in range(len(alphas)-1):
                m = (alphas[i] + alphas[i+1])/2
                if cell_vertices(e, K, m) is not None:
                    extra.append(m)
            feas = sorted(set(feasible + extra))
            if not feas:
                continue
            # linear in alpha -> min at min feasible alpha
            amin = min(feas)
            val = amin*(K+1) - rhs_const
            if val < 0:
                bad.append((K, e, amin, val))
    return bad

if __name__ == '__main__':
    bad = check(6)
    print("u=2 cell check: cells violating 2*sum e + 2K^2-5K-7 <= alpha*(K+1):", len(bad))
    for b in bad[:20]:
        print("   K=%d e=%s alpha_min=%s deficit=%s" % b)
