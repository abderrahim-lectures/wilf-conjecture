from math import comb
from itertools import product
from fractions import Fraction
import sympy as sp

# grid entries (r,w), r=2..6, w=1..7-r
entries=[]
for r in range(2,7):
    for w in range(1,8-r):
        entries.append((r,w))
index={e:i for i,e in enumerate(entries)}
N=len(entries)
print('entries',N,entries)

def feasible(mask):
    # mask bit i = lambda_e in {0,1}
    def val(r,w):
        if w<=0: return 0
        if w>7-r: return 0
        return (mask>>index[(r,w)])&1
    # monotone in w: lambda(r,w)<=lambda(r,w+1)
    for r in range(2,7):
        W=7-r
        for w in range(1,W):
            if val(r,w)>val(r,w+1): return False
    # monotone in r: lambda(r,w)<=lambda(r-1,w) for r>=3, w<=W_r
    for r in range(3,7):
        for w in range(1,8-r):
            if val(r,w)>val(r-1,w): return False
    return True

feas=[]
for mask in range(1<<N):
    if feasible(mask): feas.append(mask)
print('feasible count',len(feas))

# symbolic n
n=sp.symbols('n', integer=True, positive=True)
def B(r):
    if r==1: return n # not used
    return sp.binomial(n+r-2,r) if False else sp.prod(n+r-2-i for i in range(r))/sp.factorial(r)
# sympy binomial works
def Bsym(r): return sp.binomial(n+r-2,r)

# For mask compute F=6 alpha6 -(n-1)C -B5
def F_poly(mask):
    def lam(r,w):
        if w<=0: return 0
        W=7-r
        if w>W: return 0
        return (mask>>index[(r,w)])&1
    alpha6=0; Cvar=0
    for r in range(2,7):
        W=7-r
        alpha6 += lam(r,W)*Bsym(r) - lam(r,W-1)*Bsym(r)
        if r<=5:
            Cvar += lam(r,W-1)*Bsym(r)
    # C = n + Cvar (1 + u_sum(n-1))
    return sp.expand(6*alpha6 - (n-1)*(n+Cvar) - Bsym(5))

# Check all feasible masks F(n)<=0 for n>=7; find max patterns
def check():
    bad=[]
    maxzero=[]
    for mask in feas:
        F=F_poly(mask)
        # evaluate at n=7..60
        vals=[int(F.subs(n,k)) for k in range(7,61)]
        if max(vals)>0:
            bad.append((mask,F,max(vals)))
        elif max(vals)==0:
            maxzero.append(mask)
    print('bad masks',len(bad),'zero masks',len(maxzero))
    if bad:
        # print one polynomial
        print('example bad',bad[0][1], 'vals', [bad[0][1].subs(n,k) for k in range(7,12)])
    return bad,maxzero

if __name__=='__main__':
    bad,maxzero=check()
    # display distinct polynomials among zero masks
    polys=set()
    for mask in maxzero:
        polys.add(sp.factor(F_poly(mask)))
    print('distinct zero polys',len(polys))
    for p in list(polys)[:20]: print(p)
