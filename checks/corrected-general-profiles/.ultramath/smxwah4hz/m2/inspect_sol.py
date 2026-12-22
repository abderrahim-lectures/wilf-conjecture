import sys
sys.path.insert(0,'.')
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model
from strong_rows import Strata, ffloor, fceil
import add_ineq9 as AI
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np
from math import lcm, comb
from itertools import combinations_with_replacement

def getsol(p,ls,ms,op,extra_rows=[]):
 p=tuple(p);lam=F(ls);mu=F(ms);op=bool(op)
 m=build_model(p,lam,mu,op,with_C=True); rows=list(m['rows'])+AI.add_sameC_rows(m)+AI.add_fixedC_rows(m)+AI.add_SC_rows(m); sr=Strata(m); sr.add_C2_rows(rows); sr.add_S1_rows(rows)
 for (r,j,ub) in extra_rows:
  d={i:F(1) for i in sr.bv.get((r,j),[])}
  if d: rows.append((d,F(ub)))
 TOT=m['TOT']; N=m['N']; den=1
 for c in m['c']: den=lcm(den,c.denominator)
 cvec=np.array([int(c*den) for c in m['c']])
 A=np.zeros((len(rows),TOT)); bb=np.zeros(len(rows))
 for ri,(d,ub) in enumerate(rows):
  for k,v in d.items(): A[ri,k]=float(v)
  bb[ri]=float(ub)
 lb=np.zeros(TOT); ub=np.ones(TOT)*np.inf; ub[N:]=1.0
 res=milp(cvec,integrality=np.ones(TOT),bounds=Bounds(lb,ub),constraints=LinearConstraint(A,-np.inf,bb),options={'time_limit':20,'mip_rel_gap':0})
 x=np.rint(res.x[:N]).astype(int); z=np.rint(res.x[N:]).astype(int)
 return m,sr,x,z,res.fun/den+float(m['const']) if res.fun is not None else None

def beta_table(m,x):
 beta={}
 for i,val in enumerate(x):
  if val:
   ti,j=m['vars'][i]; T=m['types'][ti]; r=T[0]; beta[(r,j)]=beta.get((r,j),0)+int(val)
 return beta

def check_refined(m,sr,beta):
 n=m['n']; q=9; b=m['b']; lam=m['lam']; mu=m['mu']
 strata=[]
 for u in sorted(b): strata.append((u,1,b[u]))
 for (r,u),v in beta.items():
  if v>0: strata.append((u,r,v))
 viol=[]
 for k in range(2,5):
  for combi in combinations_with_replacement(strata,k):
   U=sum(s[0] for s in combi); t=sum(s[1] for s in combi)
   if t>q: continue
   lowmax=ffloor(F(U)-F(k-1)*mu)-1
   highmin=fceil(F(U+k)-F(k-1)*lam)
   lhs=sum(s[2] for s in combi)-(k-1)
   for j in range(t,q+1):
    if j<=lowmax or j>=highmin: lhs+=beta.get((t,j),0)
   Bt=comb(n+t-2,t)
   if lhs>Bt: viol.append(('Ck',k,tuple((s[0],s[1]) for s in combi),U,t,lhs,Bt))
 return viol

def check_RSG(m,x,beta):
 n=m['n']; b=m['b']; b1=b.get(1,0); b2=b.get(2,0); bt=n-1; lam=m['lam']; mu=m['mu']; q=9
 # compute Occ1_r, J_r from x
 occ1={}; occ2={}; T={}; J={}
 for i,val in enumerate(x):
  if not val: continue
  ti,j=m['vars'][i]; Tt=m['types'][ti]; r=Tt[0]; cnt=dict(Tt[1]); n1=cnt.get(1,0); n2=cnt.get(2,0)
  T[r]=T.get(r,0)+int(val); occ1[r]=occ1.get(r,0)+int(val)*n1; occ2[r]=occ2.get(r,0)+int(val)*n2; J[r]=J.get(r,0)+int(val)*j
 out=[]
 for r in range(2,10):
  Br=comb(n+r-2,r)
  if T.get(r,0)!=Br: continue
  # saturated: valid Occ constants must match
  if occ1.get(r,0)!=F(r*Br*b1,bt) or occ2.get(r,0)!=F(r*Br*b2,bt):
   out.append(('Occ mismatch',r,occ1.get(r),occ2.get(r)))
  # Smin/Smax linear in m,rho
  # Smin = A*m + C - b2*rho
  A=b1+2*b2; C=b1+b1*(b1-1)//2+b2*(b2-1)//2
  # Zmin sum of B elements; use Fractions
  # lower RSG: (r/bt)*Smin + rho - m*J/Br >= (Br-1)/2
  # => m[(r/bt)A - J/Br] + rho[1 - (r/bt)b2] + (r/bt)C >= (Br-1)/2
  # for cell alpha in [lam,mu], rho=alpha m; L(alpha)=...
  cl=(F(r,bt)*A - F(J.get(r,0),Br)); ca=(1-F(r,bt)*b2); cc=F(r,bt)*C; rhs=F(Br-1,2)-cc
  # need exists alpha in cell with m* (cl+ca*alpha) >= rhs for m>= n+D; if max coefficient <=0 and rhs>0 impossible; if coeff>0 need m>=rhs/coeff etc
  # record max of cl+ca*alpha over cell
  vals=[cl+ca*lam]+([cl+ca*mu] if mu!=lam else [])
  mx=max(vals)
  if mx<0 and rhs>0: out.append(('RSG lower impossible',r,Br,'J',J.get(r),'mx',mx,'rhs',rhs))
  # upper RSG: (r/bt)*Smax + rho - mJ/Br <= m - (Br+1)/2
  # Smax=A2*m - bt*rho - C2
  A2=2*b1+3*b2; C2=(b1*(b1+1)+b2*(b2+1))//2
  # LHS-m = m[(r/bt)A2 -J/Br -1] + rho[1 - (r/bt)*bt] - (r/bt)C2 <= -(Br+1)/2
  cl2=(F(r,bt)*A2 - F(J.get(r,0),Br) -1); ca2=(1-F(r,bt)*bt) # =1-r
  # max over cell of LHS-m; need <= -(Br+1)/2 -? Actually constant - (r/bt)C2
  # record max
  mx2=max(cl2+ca2*lam, cl2+ca2*mu)
  rhs2=-(F(Br+1,2)) + F(r,bt)*C2
  if mx2>0 and rhs2<0: out.append(('RSG upper impossible',r,Br,'J',J.get(r),'mx2',mx2,'rhs2',rhs2))
  # print coefficients
  out.append(('sat',r,'J',J.get(r),'Br',Br,'cl',cl,'ca',ca,'rhs',rhs,'mx',mx,'cl2',cl2,'ca2',ca2,'mx2',mx2,'rhs2',rhs2))
 return out

if __name__=='__main__':
 m,sr,x,z,val=getsol((5,1,0,0,0,0,0),'0','1/8',1,[(2,3,14)])
 beta=beta_table(m,x); print('val',val); print(sorted(beta.items()))
 print('Ck viol',check_refined(m,sr,beta))
 for row in check_RSG(m,x,beta): print(row)
