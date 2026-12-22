from math import comb
from scipy.optimize import linprog

def build_vars():
    # u[1..4] indices 0..3 ; beta[(j,r)] for 2<=r<=j<=6
    names=[]; idx={}
    for j in range(1,5):
        idx[('u',j)]=len(names); names.append(f'u{j}')
    for j in range(2,7):
        for r in range(2,j+1):
            idx[('b',j,r)]=len(names); names.append(f'b{j}_{r}')
    return names,idx

def beta_val(x,idx,j,r):
    if r==1:
        return x[idx[('u',j)]] if 1<=j<=4 else 0.0
    if r<=j<=6:
        return x[idx[('b',j,r)]]
    return 0.0

def h(x,idx,r,w):
    # sum j=r..min(6,r+w-1) beta_{j,r}, for r>=2
    return sum(beta_val(x,idx,j,r) for j in range(r,min(6,r+w-1)+1))

def test(n):
    names,idx=build_vars(); N=len(names)
    A=[]; b=[]
    # sum u = n-1
    row=[0.0]*N
    for j in range(1,5): row[idx[('u',j)]]=1
    A.append(row); b.append(n-1)
    Aeq=[row]; beq=[n-1]
    A=[]; b=[]
    # sumset caps T_r<=B_r
    for r in range(2,7):
        row=[0.0]*N
        for j in range(r,7): row[idx[('b',j,r)]]=1
        A.append(row); b.append(comb(n+r-2,r))
    # Macaulay using h1<=n-1: r h_rw <= (n+r-2) h_{r-1,w}
    for r in range(2,7):
        for w in range(1,8-r): # w=1..7-r
            row=[0.0]*N
            # r*h_r
            for j in range(r,min(6,r+w-1)+1):
                row[idx[('b',j,r)]]+=r
            # -(n+r-2)*h_{r-1,w}
            for j in range(r-1,min(6,r-1+w-1)+1):
                if r-1==1:
                    if 1<=j<=4:
                        row[idx[('u',j)]]-= (n+r-2)
                elif r-1>=2 and (r-1)<=j<=6:
                    row[idx[('b',j,r-1)]]-= (n+r-2)
            A.append(row); b.append(0)
    # objective F=6 sum b6r -(n-1)*(1+sum all beta j<=5) -B5
    # minimize -F
    c=[0.0]*N
    for r in range(2,7): c[idx[('b',6,r)]]-=6
    for j in range(1,5): c[idx[('u',j)]]+=(n-1)
    for j in range(2,6):
        for r in range(2,j+1): c[idx[('b',j,r)]]+=(n-1)
    # constant -(n-1)*1 -B5, objective -F = ... - constant
    res=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=beq,bounds=[(0,None)]*N,method='highs')
    F=-res.fun -(n-1) - comb(n+3,5)
    return F,res,names,idx

if __name__=='__main__':
    for n in range(4,16):
        F,res,names,idx=test(n)
        print('n',n,'maxF',round(F,6),'status',res.status)
        # print nonzero variables
        nz=[(names[i],round(res.x[i],3)) for i in range(len(names)) if abs(res.x[i])>1e-7]
        print(' ',nz)
