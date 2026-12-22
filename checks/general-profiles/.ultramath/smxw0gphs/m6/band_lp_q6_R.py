from scipy.optimize import linprog
from fractions import Fraction
from math import comb

def Phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))
def Br(n,r): return comb(n+r-2,r)

def solve_profile_R(q,p,Rlo,Rhi): # rho/m in [Rlo,Rhi]
    n=sum(p)
    keys=[(j,r) for r in range(2,q+1) for j in range(r,q+1)]
    idx={k:i for i,k in enumerate(keys)}; nv=len(keys)
    alpha_const=[0]*(q+1); alpha_const[0]=1
    for j in range(1,q): alpha_const[j]=p[j-1]
    alpha_const[1]-=1
    # objective W0 lower approx = n|L|-q d + Rlo*d
    # alpha coeff for L: n(q-j); d coeff -(q-Rlo)
    c_alpha=[n*(q-j)-(q-Rlo) for j in range(q)]+[-(q-Rlo)]
    const=sum(c_alpha[j]*alpha_const[j] for j in range(q+1))
    cobj=[c_alpha[j] for j,r in keys]
    A=[]; b=[]
    for r in range(2,q+1):
        row=[0]*nv
        for (j,rr),i in idx.items():
            if rr==r: row[i]=1
        A.append(row); b.append(Br(n,r))
    # active generator levels (excluding m at residue0/level1; level1 generators are X1 elements)
    active=[1] if p[0]-1>0 else []
    active += [j for j in range(2,q) if p[j-1]>0]
    if not active: return None
    jmin=min(active); jmax=max(active)
    # bounds based on R in [Rlo,Rhi]: min level floor(suml-(r-1)R) at R up to Rhi -> use Rhi in ceil increases? ceil((r-1)R) max at Rhi, giving smaller jmin. max level ceil(suml+r-(r-1)R)-1; use Rlo gives larger jmax.
    bounds=[(0,None)]*nv
    for i,(j,r) in enumerate(keys):
        # max suml = r*jmax; min suml=r*jmin (repetition allowed)
        lo=r*jmin - math_ceil((r-1)*Rhi)
        hi=r*jmax + r - 1 - int_floor((r-1)*Rlo) # ceil(N - x)-1 = N - floor(x) -1? N=suml+r; yes suml+r-floor(x)-1
        lo=max(lo,r,0); hi=min(hi,q)
        if j<lo or j>hi: bounds[i]=(0,0)
    # Macaulay
    b1=[0]*(q+1); b1[1]=p[0]-1
    for j in range(2,q): b1[j]=p[j-1]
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
    return dict(W0lb=W0lb,gap=W0lb-Phi(q,n),x=res.x,n=n)

def math_ceil(x): return -((-x.numerator)//x.denominator) if isinstance(x,Fraction) else -((-x)//1)
def int_floor(x): return x.numerator//x.denominator if isinstance(x,Fraction) else int(x)

if __name__=='__main__':
    q=6
    # breakpoints k/(r-1) for r=2..q, plus 0,1
    pts={Fraction(0),Fraction(1)}
    for r in range(2,q+2):
        for k in range(0,r):
            pts.add(Fraction(k,r-1))
    pts=sorted(pts)
    # intervals [pts[i], pts[i+1]) for i<last, and maybe point at1 ignored (rho<m so <1)
    worst=(10**9,None); neg=[]
    for n in range(2,11):
      for p1 in range(1,n+1):
       for p2 in range(n-p1+1):
        for p3 in range(n-p1-p2+1):
          p4=n-p1-p2-p3
          p=(p1,p2,p3,p4,0)
          bestg=10**9; bestx=None
          for i in range(len(pts)-1):
            a,b=pts[i],pts[i+1]
            if a>=1: continue
            r=solve_profile_R(q,p,a,b)
            if r and r['gap']<bestg: bestg=r['gap']; bestx=(float(a),float(b),r['W0lb'],r['x'])
          if bestg<10**9 and bestg<worst[0]: worst=(bestg,(p,Phi(q,n),bestx))
          if bestg<0: neg.append((bestg,p,Phi(q,n)))
    print('worst',worst[0],worst[1][:2] if worst[1] else None)
    print('neg count',len(neg),'first',neg[:30])
