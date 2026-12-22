# Exact check: on any 3-cycle {x,x+u,x+2u} (u=m/3), with deficits from rest values <=M,
# can all 3 positions be decomposable via sources u or v? Enumerate local triples.
from itertools import product

def local_D(m,rho,x,a,b,c,Au,Av):
    u=m//3; v=2*u
    rstar=m-1-rho
    delta=[0]*m
    for r in range(1,m): delta[r]=1 if r>rstar else 0
    cyc=[x,x+u,x+2*u]
    vals=[a,b,c]
    dloc={r:vals[i] for i,r in enumerate(cyc)}
    # check only cycle-residue inequalities with sources u,v? DP checks for each pos j in cyc:
    # dloc[tu] >= dj - Au + etu and similarly v
    for pos,j in enumerate(cyc):
        dj=dloc[j]
        tu=(j+u)%m; eps_u=1 if j+u>=m else 0
        etu=delta[u]+delta[j]-delta[tu]-eps_u
        if dloc[tu] < dj - Au + etu: return None
        tv=(j+v)%m; eps_v=1 if j+v>=m else 0
        etv=delta[v]+delta[j]-delta[tv]-eps_v
        if dloc[tv] < dj - Av + etv: return None
    locD=0
    for r in cyc:
        ju=(r-u+m)%m; jv=(r-v+2*m)%m
        eps_u=1 if ju+u>=m else 0
        etu=delta[u]+delta[ju]-delta[r]-eps_u
        eps_v=1 if jv+v>=m else 0
        etv=delta[v]+delta[jv]-delta[r]-eps_v
        dec=False
        if dloc[r]-dloc[ju]==etu-Au: dec=True
        if dloc[r]-dloc[jv]==etv-Av: dec=True
        if dec: locD+=1
    return locD

for m in [21,24,27,30,33,36,39,42]:
  u=m//3
  worst=0; arg=None
  for rho in range(m-1):
    for x in range(1,u):
      for Au in range(1,8):
        for Av in range(1,8):
          for a,b,c in product(range(0,8),repeat=3):
            D=local_D(m,rho,x,a,b,c,Au,Av)
            if D is not None and D>worst:
              worst=D; arg=(m,rho,x,a,b,c,Au,Av)
  print(m,worst,arg)
