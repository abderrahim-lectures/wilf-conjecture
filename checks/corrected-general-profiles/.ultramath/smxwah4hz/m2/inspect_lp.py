import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from scipy.optimize import linprog
import numpy as np
import add_ineq9 as AI
p=tuple(map(int,sys.argv[1].split(','))); lam=F(sys.argv[2]); mu=F(sys.argv[3]); op=bool(int(sys.argv[4]))
withC=bool(int(sys.argv[5])) if len(sys.argv)>5 else False
m=build_model(p,lam,mu,op,with_C=withC)
rows=list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m)
N=m['N']; TOT=m['TOT']
A=np.zeros((len(rows),TOT)); bb=np.zeros(len(rows))
for i,(d,ub) in enumerate(rows):
    for k,v in d.items(): A[i,k]=float(v)
    bb[i]=float(ub)
res=linprog(np.array([float(x) for x in m['c']]),A_ub=A,b_ub=bb,bounds=[(0,None)]*TOT,method='highs')
print('status',res.success,'obj',m['const']+res.fun if res.success else None)
print('const',m['const'],'N',N,'P',m.get('P'))
if res.success:
  for i,val in enumerate(res.x):
    if val>1e-8:
      if i<N:
        ti,j=m['vars'][i]; T=m['types'][ti]
        print(f'x{i} val={val:.4f} r={T[0]} cnt={T[1]} cap={T[2]} j={j} c={m["c"][i]}')
      else:
        z=i-N; print(f'z{z} {m["pairs"][z]} val={val:.4f}')
  # active constraints nonzero?
  print('marginals nontrivial:')
  res2=None
