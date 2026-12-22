import numpy as np
from scipy.optimize import linprog
from math import comb, factorial

def setup_p1_one(p2,p3,p4):
    n=1+p2+p3+p4
    # variables beta_{j,r} valid for p1=1: r=2 j=3..6; r=3 j=4..6; r=4 j=5,6; r=5 j=6
    vars=[]
    for r in range(2,6):
        for j in range(r+1,7):
            vars.append((j,r))
    idx={v:i for i,v in enumerate(vars)}
    # G coefficients: c_j = n*(6-j)-6 for j<=5, -6 for j=6; independent r
    c=np.zeros(len(vars))
    for k,(j,r) in enumerate(vars):
        c[k]= n*(6-j)-6 if j<=5 else -6
    # base constant G without beta: use expression constant from p1=1 sympy:
    # G = const + coefficients p2,p3,p4? Wait before p4 sub:
    # G_base = 6n + p2(4n-6)+p3(3n-6)+p4(2n-6)+rho+ C(n,3)+C(n+2,4)+C(n+3,5) -6
    # Then rho variable; include rho separately or set rho=0 to test F-Phi? Target G includes rho >=0, so min over rho is 0. Strong form F-Phi has rho=0. Check both.
    const = 6*n + p2*(4*n-6)+p3*(3*n-6)+p4*(2*n-6) + comb(n,3)+comb(n+2,4)+comb(n+3,5) - 6
    # constraints A_ub x <= b_ub
    A=[]; b=[]
    # sumset caps per r total <= C(n+r-2,r)
    for r in range(2,6):
        row=np.zeros(len(vars))
        for k,(j,rr) in enumerate(vars):
            if rr==r: row[k]=1
        A.append(row); b.append(comb(n+r-2,r))
    # support restrictions: beta_{j,r} can be nonzero only if level j achievable by some multiset of levels {2,3,4} with available types (p>0)
    # We'll just restrict via upper bounds later; derive min level by available levels list
    levels=[]
    if p2>0: levels.append(2)
    if p3>0: levels.append(3)
    if p4>0: levels.append(4)
    # approximate: if no levels then no decomp
    # min possible level for exact r sum: choose r smallest available levels (repetition allowed)
    # min level = sum levels - r +1 (as derived); also if rho=0 maybe sum levels; use generous -r+1
    if levels:
        minlev = rmin = None
        # for each r min sum = r*min(levels); minlev=r*minlevel-r+1
    # Band Macaulay inequalities r h_r^(w) <= (P_w + r-1 -1?) h_{r-1}^(w)
    # h_1^(w)=p1-1+sum_{j=2}^{min(w,5)} p_j = sum_{j=2}^{min(w,4)} p_j (p5=0)
    p={2:p2,3:p3,4:p4,5:0}
    def Pcum(w):
        # h1^(w) for w=1..6
        return sum(p[j] for j in range(2,min(w,5)+1))
    def h_expr(w,r):
        # vector for h_r^(w)=sum_{j=max(r,r?)}^{min(6,r+w-1)} beta_{j,r}; beta only in vars
        row=np.zeros(len(vars))
        for k,(j,rr) in enumerate(vars):
            if rr==r and j>=r and j<=min(6,r+w-1):
                row[k]+=1
        return row
    for w in range(1,7):
        h1=Pcum(w)
        for r in range(2,6):
            # r h_r <= (h1+r-1) h_{r-1}, where h_{r-1}: if r-1=1 use h1 constant
            # if h1=0 and r-1=1 RHS 0? formula (0+r-1)*0? Wait h_1=0 -> RHS=(r-1)*0=0; okay.
            lhs=h_expr(w,r)
            if r-1==1:
                # r h_r - (h1+r-1)*h1 <=0 constant
                rhs_const=(h1+r-1)*h1
                A.append(lhs); b.append(rhs_const) # r h_r <= const; divide lhs by r? lhs currently coefficient 1; should be r*h_r row=r*lhs
                # fix: multiply lhs by r
                A[-1]=r*lhs
            else:
                prev=h_expr(w,r-1)
                # r*h_r - (h1+r-1)*h_{r-1} <=0
                A.append(r*lhs - (h1+r-1)*prev); b.append(0)
    A=np.array(A) if A else None; b=np.array(b) if b else None
    bounds=[]
    for k,(j,r) in enumerate(vars):
        # support min level by available levels
        if not levels:
            ub=0
        else:
            minlevel = r*min(levels) - r + 1  # derived with rho>0? if minlevel>6 zero; careful rho=0 maybe stronger
            ub=10**9 if j>=minlevel else 0
        bounds.append((0,ub))
    return vars,idx,c,const,A,b,bounds,n

def solve(p2,p3,p4,verbose=False):
    vars,idx,c,const,A,b,bounds,n=setup_p1_one(p2,p3,p4)
    if len(vars)==0: return const,[]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    if not res.success:
        print('LP fail',p2,p3,p4,res.message); return None,None
    return const+res.fun,res.x

if __name__=='__main__':
    worst=[]
    for n in range(2,25):
        for p2 in range(0,n):
          for p3 in range(0,n-p2):
            p4=n-1-p2-p3
            if p4<0: continue
            # non-concentrated or all
            val,x=solve(p2,p3,p4)
            if val is None: continue
            worst.append((val,p2,p3,p4,n))
    worst.sort()
    print('worst 20:')
    for row in worst[:20]: print(row)
EOF