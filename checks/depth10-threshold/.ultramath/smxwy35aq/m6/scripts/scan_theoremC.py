from math import comb

def Bf(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def kstar(q,n):
    return min(range(1,q+1), key=lambda k:(q-k)*(n*n-comb(n+k-1,k)))

def LB2(q,k,s): return Bf(q,k)-k*(k-1)+s*(s+2-k)
def LBq(q,k,s): return Bf(q,k)-k*(q-3)*(k-1)+s*(3*k-2+s)

for q in list(range(10,21))+[25,30,40,60]:
    mn2=None; mnq=None; bad=0
    for n in range(2,q+1):
        Bn=Bf(q,n)
        for k in range(1,n):
            s=n-k
            d2=LB2(q,k,s)-Bn
            dq=LBq(q,k,s)-Bn
            if d2<0 or dq<0: bad+=1
            if mn2 is None or d2<mn2[0]: mn2=(d2,n,k,s)
            if mnq is None or dq<mnq[0]: mnq=(dq,n,k,s)
    print(q,'bad',bad,'minLB2',mn2,'minLBq',mnq)
print('kstar table q=11..16, n=2..q')
for q in range(11,17):
    print('q=',q,[(n,kstar(q,n)) for n in range(2,q+1)])
