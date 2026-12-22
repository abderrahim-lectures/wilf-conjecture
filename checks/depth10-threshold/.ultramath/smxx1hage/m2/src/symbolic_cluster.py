"""Symbolic two-cluster level counting.

Primitives below c:
  - m (level 1, not used in sums)
  - a extra level-1 primitives with offsets ~ alpha*m  (0<alpha<1)
  - b level-2 primitives with offsets ~ beta*m    (0<=beta<1)
All multiset sums are assumed distinct (superincreasing perturbations) and
Apéry when their generic level L(r,s)=floor(r*(1+alpha)+s*(2+beta)) <= q.
Returns exact alpha_j, p_j, W0, etc. as Fractions/ints.
"""
from fractions import Fraction
from math import comb

def multiset_count(a, r, b, s):
    # number of multisets with r chosen from a types and s from b types
    if r == 0:
        c1 = 1
    elif a == 0:
        c1 = 0
    else:
        c1 = comb(a+r-1, r)
    if s == 0:
        c2 = 1
    elif b == 0:
        c2 = 0
    else:
        c2 = comb(b+s-1, s)
    return c1*c2

def eval_cluster(q, a, b, alpha, beta, maxr=None, maxs=None, verbose=False):
    """Returns dict or None.  alpha,beta Fractions in [0,1)."""
    alpha = Fraction(alpha); beta = Fraction(beta)
    # bound r,s: level grows >= r*1 + s*2; only need r<=q, s<=q//2
    if maxr is None: maxr = q
    if maxs is None: maxs = q//2 + 1
    alpha_levels = [0]*(q+1)   # alpha_j (Apéry elements at level j)
    # primitives: (1,0) has a elements at level 1; (0,1) has b at level 2
    # We count ALL nonzero multisets with L<=q; primitives among them:
    # (1,0) primitives if alpha offset in (0,1): level floor(1+alpha)=1
    # (0,1): level floor(2+beta)=2
    counts = {}  # (r,s) -> count
    for r in range(maxr+1):
        for s in range(maxs+1):
            if r == 0 and s == 0: continue
            c = multiset_count(a,r,b,s)
            if c == 0: continue
            Lval = r*(1+alpha) + s*(2+beta)
            L = int(Lval)  # floor for nonnegative Fraction
            if L <= q:
                counts[(r,s)] = (c, L)
                alpha_levels[L] += c
    # primitives below level q: (1,0) if a>0 (level 1), (0,1) if b>0 (level 2)
    p = [0]*(q+1)
    p[1] = a + 1  # m plus a level-1 offsets (assuming alpha in (0,1) so floor(1+alpha)=1)
    p[2] = b
    # verify support {1,2}: p_j=0 for 3..q-1 by construction
    # alpha_j for j<=q-1 counts all Apéry elements at level j; alpha_1 = a (m at level0? wait)
    # Convention: alpha_0=1 (0 in X); alpha_j = |X cap I_j| for j=1..q-1.
    # Level 1 Apéry elements: the a primitives m+u (offset alpha*m) -> alpha_1 = a.
    # Level 2: b primitives plus sums with L=2 (e.g. 2 level-1 sums if floor(2+2alpha)=2)
    # Our alpha_levels[L] already counts all nonzero sums with L<=q.
    # For L=1: only (1,0) count a. Good.
    alpha = alpha_levels  # length q+1
    d_q = sum(alpha)  # 1 + sum_{j=1}^{q-1} alpha_j + alpha_q = 1 + alpha_levels sums? 
    # Careful: alpha[0]=0 in this array; alpha_0=1 separately.
    d_q = 1 + sum(alpha[1:q]) + alpha[q]
    ell = sum((q-i)*alpha[i] for i in range(q)) + q  # alpha_0=1 contributes q
    n = 1 + a + b
    W0 = n*ell - q*d_q
    return dict(q=q,a=a,b=b,alpha=alpha,p=p,n=n,ell=ell,d_q=d_q,W0=W0)

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

if __name__ == "__main__":
    # test against known: q=7, a=0,b=2, alpha=1/2,beta=0 (level-2 offsets m/2)
    # wait our beta is offset of 2m primitive: w=2m+m/2 -> beta=1/2!
    # alpha is offset of level-1 primitive m+alpha m -> w = (1+alpha)m, for q=7 family w=2m+m/2 -> that is level 2 with beta=1/2.
    for (q,a,b,al,be) in [(7,0,2,Fraction(0),Fraction(1,2)),
                          (7,0,3,Fraction(0),Fraction(1,2)),
                          (10,0,2,Fraction(0),Fraction(11,16)),
                          (12,0,2,Fraction(0),Fraction(1,2)),
                          (5,6,0,Fraction(1,3),Fraction(0))]:
        res = eval_cluster(q,a,b,al,be)
        print(q,a,b,al,be,"alpha",res['alpha'],"ell",res['ell'],"d_q",res['d_q'],"W0",res['W0'],"Bq",Bq(q,res['n']))
