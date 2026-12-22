from fractions import Fraction as F
from math import comb

def g(d):
    return F(1) if d==1 else F(1,d-1)

def check():
    count=0; viol=0
    for q in range(41,81):
        for k in (2,3,4):
            # recursive tuples A1<=...<=Ak<= (q+1)//2, A2<=2A1+2, Rmax>=0
            maxA=(q+1)//2
            def rec(idx, cur):
                nonlocal count,viol
                if idx==k:
                    A=cur
                    A1,A2=A[0],A[1]
                    if not (A2<=2*A1+2): return
                    Rmax=sum(A)-(k-2)*q-1
                    if Rmax<0: return
                    count+=1
                    Delta0=k*q-sum(A)
                    G=sum(g(a) for a in A)
                    # R=0 endpoint
                    lhs0=comb(k+1,2)
                    rhs0=F(20*Delta0,q+Delta0)
                    if lhs0>rhs0: viol+=1
                    # R=Rmax endpoint
                    Delta=Delta0+Rmax # =2q-1? check
                    lhs=comb(k+1,2)+Rmax*G
                    rhs=F(20*Delta,q+Delta)
                    if lhs>rhs: viol+=1
                    return
                lo=cur[-1] if cur else 1
                for v in range(lo,maxA+1):
                    if idx==1 and cur and v>2*cur[0]+2: break
                    rec(idx+1,cur+[v])
            rec(0,[])
    return count,viol
if __name__=='__main__':
    print(check())
