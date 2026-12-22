from fractions import Fraction
from math import comb
from test_relax import Grelax, Phi

def grid(q,D=12):
    vals=[Fraction(k,D) for k in range(D)]  # 0..(D-1)/D
    worst=(10**9,None)
    for u in range(1,q-1):
      for v in range(u,q-1):
        for a in vals:
          for b in vals:
            for s in vals:
              g=Grelax(q,u,v,a,b,s)
              if g<worst[0]: worst=(g,(u,v,a,b,s))
    return worst
for q in range(8,15):
    print(q, grid(q,6))
