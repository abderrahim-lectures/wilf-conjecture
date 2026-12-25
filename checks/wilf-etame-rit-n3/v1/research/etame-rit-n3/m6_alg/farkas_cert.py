import itertools
from fractions import Fraction
# bad shape from earlier
X=frozenset({(1,0,1),(1,1,0),(0,1,0),(1,2,0),(0,2,0),(0,0,0),(1,0,0),(2,0,1),(0,0,2),(2,0,0),(0,1,2),(0,0,1),(1,1,1),(0,1,1)})
a=(1,9,11); m=14
print('m',len(X))
# verify downset and injection
for u in X:
  for i in range(3):
    if u[i]>0:
      v=list(u);v[i]-=1;assert tuple(v) in X
vals=[sum(a[i]*u[i] for i in range(3))%m for u in X]
print('distinct',len(set(vals)),len(X))
# borders
borders=[]
for u in X:
  for i in range(3):
    b=list(u);b[i]+=1;b=tuple(b)
    if b in X: continue
    if all((lambda p: tuple(p))(list(b)[:k]+[b[k]-1]+list(b)[k+1:]) in X for k in range(3) if b[k]>0):
      borders.append(b)
# unique residues
res={sum(a[t]*w[t] for t in range(3))%m:w for w in X}
cons=[]
for b in borders:
  x=res[sum(a[t]*b[t] for t in range(3))%m]
  v=tuple(b[i]-x[i] for i in range(3))
  cons.append((b,x,v))
print('borders',len(cons))
for c in cons: print(c)
# find positive combination of v's = 0? Farkas for no w with w.v>0 all v and w>0: either positive combo of v plus coordinate e_i? Since w>0 constraints w.e_i>0; no w exists iff 0 in convex cone? Actually all strict >0 implies normalize sum w=1; infeasible iff 0 in convex hull of constraints {v}∪{e_i}? We need nonnegative λ on v and e_i summing? Find linear dependence with positive coefficients among v's and e_i summing zero.
vecs=[v for b,x,v in cons]+[(1,0,0),(0,1,0),(0,0,1)]
# brute find small positive integer combination sum lambda_i vec_i=0
import sympy as sp
M=sp.Matrix([[vec[j] for vec in vecs] for j in range(3)])
ns=M.nullspace()
print('nullspace dim',len(ns))
for z in ns:
  # scale to integers
  dens=[sp.fraction(sp.nsimplify(x))[1] for x in z]
  print(z)
