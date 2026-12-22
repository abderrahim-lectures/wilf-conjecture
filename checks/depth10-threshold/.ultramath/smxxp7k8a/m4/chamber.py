from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

def cj(n,q,j):
    return n*(q-j)-q

def eval_chamber(q, alpha, ws):
    """Generic large-m chamber for rho/m ~ alpha, offsets w_i (Fractions).
    Element a_i has a_i+rho = (u_i + z_i)m where w_i = u_i - alpha + z_i,
    u_i = floor(w_i + alpha), z_i in [0,1), a_i>m requires w_i>1 if u_i=1.
    Returns (value, Lp, b, u)."""
    n = len(ws)+1
    u = []
    for w in ws:
        # u = floor(w+alpha)
        x = w + alpha
        ui = x.numerator // x.denominator
        if ui < 1 or ui > q-1: return None
        if ui == 1:
            # z = w+alpha-1 must satisfy z>alpha i.e. w>1
            if not w > 1: return None
        u.append(ui)
    Lp = sum(ui-1 for ui in u)
    const = n*(n-1)*(q-1) - n*Lp
    b = {}
    total = 0
    # enumerate multisets of indices of size r=2..q (higher r could still have J<=q? sum w > r >? w>1 so r>=q -> sum>q; J>q)
    b_elems = list(ws)
    for r in range(2, q+1):
        for mult in combinations_with_replacement(range(len(ws)), r):
            s = sum((ws[i] for i in mult), F(0))
            J = (s + alpha).numerator // (s + alpha).denominator
            if J <= q and J >= 2:
                total += cj(n,q,J)
                b[J] = b.get(J,0)+1
    return const + total, Lp, b, tuple(u)

def H_beta(q,n,beta):
    # Family B(beta) value G_beta(q,n)
    C0=n*(n-1)*(q-2); obj=C0
    for r in range(2,q+1):
        x=(1+beta)*r
        j=1+ x.numerator//x.denominator
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def breakpoints(q):
    pts={F(0),F(1)}
    for r in range(2,q+1):
        for m in range(0,r+1):
            pts.add(F(m,r))
    return sorted(pts)

def min_beta(q,n):
    pts=breakpoints(q); best=None; bi=None; ba=None
    cands=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        cands.append((a+b)/2)
    for x in pts:
        if x<1: cands.append(x)
    for x in cands:
        v=H_beta(q,n,x)
        if best is None or v<best:
            best=v; bi=x
    return best,bi

if __name__ == "__main__":
    for q in [10,11,12]:
        for n in range(2,6):
            print(q,n,min_beta(q,n))
