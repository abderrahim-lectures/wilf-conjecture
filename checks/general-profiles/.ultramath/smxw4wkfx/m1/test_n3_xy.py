from math import comb
from fractions import Fraction
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
def Hbound_xy(q,x,y,s):
    # x=t1/m,y=t2/m,s=rho/m exact Fractions; all r-v multisets with level in [2,q]
    tot=Fraction(K(q,3))
    for r in range(2,q+1):
        for v in range(r+1):
            S=r*x+v*(y-x)
            j=r+ (r*S+s).__floor__() # wait S already sum offsets? r*x + v*(y-x) sum offsets
            # oops j=r+floor((sum_offsets*? +s)) -> sum offsets = r x+v(y-x)
            j=r+ ( (r*x+v*(y-x)) + s ).__floor__()
            if j<2 or j>q: continue
            c=3*(q-j)-q
            if c<0: tot+=c
    return tot
# grid
for q in [8,9,10]:
    best=(10**9,None)
    G=20
    for ai in range(0,G):
      s=Fraction(ai,G)
      for bi in range(1,G):
        x=Fraction(bi,G)
        if x>=1-s: continue
        for ci in range(bi+1,G):
          y=Fraction(ci,G)
          if y>=1-s: continue
          h=Hbound_xy(q,x,y,s)
          val=h+s # arbitrary rho/m? compare H+rho, rho=s m not just s
          if h<best[0]: best=(h,(s,x,y))
    print(q,'min H crude',best)
