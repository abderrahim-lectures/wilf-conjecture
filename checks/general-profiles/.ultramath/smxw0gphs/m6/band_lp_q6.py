from scipy.optimize import linprog
from math import comb
import itertools

def Phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))
def Br(n,r): return comb(n+r-2,r)

def solve_profile(q,p): # p length q-1, p[q-2]=0 assumed
    n=sum(p)
    # variables beta_{j,r}, r=2..q, j=r..q
    keys=[(j,r) for r in range(2,q+1) for j in range(r,q+1)]
    idx={k:i for i,k in enumerate(keys)}
    nv=len(keys)
    # objective F = n|L|-q*d_q where alpha_j = p_j(if j>=1) + sums beta; alpha0=1
    # constant from alpha0, generators
    alpha_const=[0]*(q+1); alpha_const[0]=1
    for j in range(1,q): alpha_const[j]=p[j-1] # p_j includes primitive in X_j; note alpha1=p1-1? Wait α1=|X1|, p1=number P∩S1. X1 contains P1? m is P1 but not in X? m is in X1! p1 includes m, X1 includes m plus p1-1 others, so α1=p1-1? Check concentrated p1=n, α1=n-1 yes. So for j=1 subtract1.
    alpha_const[1]-=1
    # For j>=2, X_j contains P_j plus decomposables, so α_j=p_j + sum_{r>=2}β_{j,r}; α_q=sum_{r>=2}β_{q,r} (P_q excluded)
    c0=R=0
    # objective F = n*sum_{j=0}^{q-1}(q-j)α_j - q*(sum_{j=0}^q α_j)
    # coeff for alpha_j: n(q-j)-q for j<q; -q for j=q
    c_alpha=[n*(q-j)-q for j in range(q)]+[-q]
    const=sum(c_alpha[j]*alpha_const[j] for j in range(q+1))
    cobj=[]
    for j,r in keys:
        cobj.append(c_alpha[j])
    # A_ub x <= b
    A=[]; b=[]
    # sumset caps per r
    for r in range(2,q+1):
        row=[0]*nv
        for (j,rr),i in idx.items():
            if rr==r: row[i]=1
        A.append(row); b.append(Br(n,r))
    # level support: zero out keys outside [lo_r,hi_r]
    # mirrored as -x <=0 or bounds
    bounds=[(0,None)]*nv
    jmin=min([j for j in range(1,q) if (p[j-1]-(1 if j==1 else 0))>0], default=None)
    jmax=max([j for j in range(1,q) if (p[j-1]-(1 if j==1 else 0))>0], default=None)
    # p for j>=2 positive counts; level1 nonzero count=p1-1
    active_levels=[1] if p[0]-1>0 else []
    active_levels += [j for j in range(2,q) if p[j-1]>0]
    if not active_levels:
        return None
    jmin=min(active_levels); jmax=max(active_levels)
    for i,(j,r) in enumerate(keys):
        lo=max(r, r*jmin-(r-1))
        hi=min(q, r*jmax+(r-1))
        if j<lo or j>hi:
            bounds[i]=(0,0)
    # Macaulay bands w=1..q (h1^w cumulative generators)
    h1=[0]*(q+1)
    # h1^w = sum_{j=1}^{min(q,w)} β_{j,1}; β_{1,1}=p1-1, β_{j,1}=p_j for j>=2
    b1=[0]*(q+1)
    b1[1]=p[0]-1
    for j in range(2,q): b1[j]=p[j-1]
    for w in range(1,q+1):
        h1[w]=sum(b1[j] for j in range(1,min(q,w)+1))
    # inequality r h_r^w <= (h1[w]+r-1) h_{r-1}^w for r>=2
    # upon division r positive, linear. Build row: r*h_r - (h1+r-1)*h_{r-1} <=0
    for w in range(1,q+1):
        for r in range(2,q+1):
            row=[0]*nv
            # h_r^w sum j=r..min(q,r+w-1)
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: row[idx[(j,r)]] += r
            # h_{r-1}^w: if r-1==1, it's constant h1[w]? Wait h_1^w defined as sum β_{j,1} j=1..min(q,w) =h1[w]!
            # In formula Macaulay h_{r-1} is same band degree r-1, so for r-1>=2 sum β_{j,r-1} j=r-1..min(q,r-1+w-1).
            if r-1==1:
                const_rhs=(h1[w]+r-1)*h1[w]
                # inequality r*h_r <= const_rhs -> row x <= const_rhs
                A.append(row); b.append(const_rhs)
            else:
                # move -(h1+r-1)*sum beta_{j,r-1} to LHS
                for j in range(r-1,min(q,r-1+w-1)+1):
                    if (j,r-1) in idx: row[idx[(j,r-1)]] -= (h1[w]+r-1)
                A.append(row); b.append(0)
    res=linprog(cobj,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return ('infeasible',res.message)
    F=const+res.fun
    return dict(F=F,gapF=F-Phi(q,n),x=res.x,keys=keys,n=n,const=const,success=True)

if __name__=='__main__':
    q=6
    worst=(10**9,None); neg=[]
    # profiles p1>=1,p5=0, p2,p3,p4>=0, n up to 14
    for n in range(2,15):
      for p1 in range(1,n+1):
       for p2 in range(n-p1+1):
        for p3 in range(n-p1-p2+1):
          p4=n-p1-p2-p3
          p=(p1,p2,p3,p4,0)
          r=solve_profile(q,p)
          if not r or not r.get('success'): continue
          g=r['gapF']
          if g<worst[0]: worst=(g,(p,r['F'],Phi(q,n),r['x']))
          if g<0: neg.append((g,p,r['F']))
    print('worst gapF',worst[0],worst[1][:3] if worst[1] else None)
    print('num neg',len(neg),'first',neg[:20])
