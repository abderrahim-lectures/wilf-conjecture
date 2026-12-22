from scipy.optimize import linprog
from fractions import Fraction
from math import comb
from functools import lru_cache

def Phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))

def comps(total, maxpart):
    # compositions counts vector length maxpart
    def rec(i,rem,cur):
        if i==maxpart-1:
            yield tuple(cur+[rem])
        else:
            for v in range(rem+1):
                cur.append(v); yield from rec(i+1,rem-v,cur); cur.pop()
    yield from rec(0,total,[])

def solve_profile_R(q,p,Rlo,Rhi,verbose=False):
    n=sum(p)
    # generator counts by level 1..q-1 (level1 excludes m)
    cnt=[0]*(q) # index level 1..q-1
    cnt[1]=p[0]-1
    for j in range(2,q): cnt[j]=p[j-1]
    active=[j for j in range(1,q) if cnt[j]>0]
    if not active: return None
    keys=[(j,r) for r in range(2,q+1) for j in range(r,q+1)]
    idx={k:i for i,k in enumerate(keys)}; nv=len(keys)
    # objective for W0 lower with rho>=Rlo*d_q (m>=d_q)
    alpha_const=[0]*(q+1); alpha_const[0]=1
    for j in range(1,q): alpha_const[j]=p[j-1]
    alpha_const[1]-=1
    c_alpha=[n*(q-j)-(q-Rlo) for j in range(q)]+[-(q-Rlo)]
    const=sum(c_alpha[j]*alpha_const[j] for j in range(q+1))
    cobj=[c_alpha[j] for j,r in keys]
    A=[]; b=[]
    # composition-extended upper bounds on beta_{j,r}
    bounds=[]
    for j,r in keys:
        ub=0
        for comp in comps(r,q-1):
            # comp indexed 0..q-2 for levels 1..q-1
            # number multisets with these counts from cnt
            ways=1
            for li,k in enumerate(comp,start=1):
                if k:
                    if cnt[li]==0: ways=0; break
                    ways*=comb(cnt[li]+k-1,k)
            if ways==0: continue
            suml=sum(li*k for li,k in enumerate(comp,start=1))
            # possible level j for some R in [Rlo,Rhi]:
            # j <= suml+r-1-floor((r-1)Rlo)  (max at Rlo)
            # j >= suml - ceil((r-1)Rhi) (min at Rhi; ceil increases with R)
            # floor/ceil Fraction helpers
            floorlo=((r-1)*Rlo).numerator//((r-1)*Rlo).denominator
            prod=(r-1)*Rhi
            ceilhi=(prod.numerator+prod.denominator-1)//prod.denominator
            # level-1 generators are >=m, so only summands of level >=2 have offset >= -rho
            r2=r-comp[0]
            prod2=r2*Rhi
            ceilhi2=(prod2.numerator+prod2.denominator-1)//prod2.denominator if r2>0 else 0
            hi=suml+r-1-floorlo
            lo=suml-ceilhi2
            if lo<=j<=hi:
                ub+=ways
        bounds.append((0,ub))
    # sumset caps per r (redundant with comps sums but keep)
    for r in range(2,q+1):
        row=[0]*nv
        for (j,rr),i in idx.items():
            if rr==r: row[i]=1
        A.append(row); b.append(comb(n+r-2,r))
    # Macaulay bands
    b1=[0]*(q+1); b1[1]=cnt[1]
    for j in range(2,q): b1[j]=cnt[j]
    h1=[0]*(q+1)
    for w in range(1,q+1): h1[w]=sum(b1[j] for j in range(1,min(q,w)+1))
    for w in range(1,q+1):
        for r in range(2,q+1):
            row=[0]*nv
            for j in range(r,min(q,r+w-1)+1):
                if (j,r) in idx: row[idx[(j,r)]] += r
            if r-1==1:
                A.append(row); b.append((h1[w]+r-1)*h1[w])
            else:
                for j in range(r-1,min(q,r-1+w-1)+1):
                    if (j,r-1) in idx: row[idx[(j,r-1)]] -= (h1[w]+r-1)
                A.append(row); b.append(0)
    res=linprog(cobj,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success: return None
    W0lb=const+res.fun
    return dict(W0lb=W0lb,gap=W0lb-Phi(q,n),x=res.x,n=n,bounds=bounds)

if __name__=='__main__':
    q=6
    pts={Fraction(0),Fraction(1)}
    for r in range(2,q+2):
        for k in range(1,r): pts.add(Fraction(k,r-1))
    pts=sorted(pts)
    worst=(10**9,None); neg=[]
    for n in range(2,11):
      for p1 in range(1,n+1):
       for p2 in range(n-p1+1):
        for p3 in range(n-p1-p2+1):
          p4=n-p1-p2-p3
          p=(p1,p2,p3,p4,0)
          bestg=10**9; bestinfo=None
          for i in range(len(pts)-1):
            a,b=pts[i],pts[i+1]
            r=solve_profile_R(q,p,a,b)
            if r and r['gap']<bestg: bestg=r['gap']; bestinfo=(a,b,r)
          if bestg<10**9 and bestg<worst[0]: worst=(bestg,(p,Phi(q,n),bestinfo[0],bestinfo[1]))
          if bestg<0: neg.append((bestg,p,Phi(q,n),bestinfo[0],bestinfo[1]))
    print('worst',worst[0],worst[1])
    print('neg count',len(neg))
    for z in neg[:40]: print(z)
