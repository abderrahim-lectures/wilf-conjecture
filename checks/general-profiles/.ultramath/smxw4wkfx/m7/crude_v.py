from math import comb
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
def Phi(q,n): return n*n-comb(n+q-2,q-1)
for q in range(8,21):
    worst=(10**18,None)
    for v in range(1,q-1):
        Kq=K(q,3)
        val=Kq-6*(v-1)
        for r in range(2,q+1):
            U=min(q, r*(v+1)-1)
            coeff=3*U-2*q
            if coeff>0: val-=coeff*(r+1)
        # this is lower bound on G (without rho)
        if val<worst[0]: worst=(val,v)
    print(q,'Phi',Phi(q,3),'LB worst',worst)
