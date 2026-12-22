import sys,time,json
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from strong_rows import Strata
import add_ineq9 as AI
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np
from math import lcm, comb
from itertools import combinations_with_replacement

def getsol(p,ls,ms,op,tlim=30):
 p=tuple(p);lam=F(ls);mu=F(ms);op=bool(op)
 m=build_model(p,lam,mu,op,with_C=True); rows=list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m); sr=Strata(m); sr.add_C2_rows(rows); sr.add_S1_rows(rows)
 TOT=m['TOT']; N=m['N']; den=1
 for c in m['c']: den=lcm(den,c.denominator)
 cvec=np.array([int(c*den) for c in m['c']])
 A=np.zeros((len(rows),TOT)); bb=np.zeros(len(rows))
 for ri,(d,ub) in enumerate(rows):
  for k,v in d.items(): A[ri,k]=float(v)
  bb[ri]=float(ub)
 lb=np.zeros(TOT); ub=np.ones(TOT)*np.inf; ub[N:]=1.0
 res=milp(cvec,integrality=np.ones(TOT),bounds=Bounds(lb,ub),constraints=LinearConstraint(A,-np.inf,bb),options={'time_limit':tlim,'mip_rel_gap':0})
 x=np.rint(res.x[:N]).astype(int); z=np.rint(res.x[N:]).astype(int)
 beta={}
 for i,val in enumerate(x):
  if val:
   ti,j=m['vars'][i]; T=m['types'][ti]; r=T[0]
   beta[(r,j)]=beta.get((r,j),0)+int(val)
 return m,sr,beta,res.fun/den+float(m['const'])

def check_Ck(m,sr,beta,kmax=6):
 n=m['n']; q=9; b=m['b']
 # strata with positive size primitive + beta positive
 strata=[]
 for u in sorted(b): strata.append((u,1,b[u]))
 for (r,u),v in beta.items():
  if v>0: strata.append((u,r,v))
 viol=[]
 for k in range(2,kmax+1):
  for combi in combinations_with_replacement(strata,k):
   U=sum(s[0] for s in combi); t=sum(s[1] for s in combi)
   if t>q: continue
   # exclude any duplicate? combinations with replacement indexes distinct strata objects; but same stratum can repeat as separate summands allowed
   lhs=sum(s[2] for s in combi)-(k-1)
   # crude excluded levels per theorem
   for j in range(t,q+1):
    if j<=U-k or j>=U+k:
     lhs+=beta.get((t,j),0)
   Bt=comb(n+t-2,t)
   if lhs>Bt:
    viol.append((k,tuple((s[0],s[1],s[2]) for s in combi),U,t,lhs,Bt))
    if len(viol)>10: return viol
 return viol

if __name__=='__main__':
 for args in [((5,1,0,0,0,0,0),'0','1/8',1),((4,1,0,0,0,0,0),'0','1/8',1)]:
  m,sr,beta,val=getsol(*args,tlim=25)
  print('CASE',args,'val',val)
  print('beta',sorted(beta.items()))
  print('b_j', {j:sum(v for (r,jj),v in beta.items() if jj==j) for j in range(2,10) if any(jj==j for (r,jj) in beta)})
  for k in range(2,7):
   v=check_Ck(m,sr,beta,kmax=k)
   # only report those with max k exact? check_Ck runs 2..k
  v=check_Ck(m,sr,beta,6)
  print('Ck violations',len(v))
  for x in v[:5]: print(' ',x)
