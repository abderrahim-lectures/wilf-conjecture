from math import comb
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
def Phi(q,n): return n*n-comb(n+q-2,q-1)
for q in range(8,16):
    worst=(10**18,None)
    for u in range(1,q-1):
      for v in range(u,q-1):
        val=K(q,3)-3*(u+v-2)
        for r in range(2,q+1):
            Lmin=r*u-(r-1)
            if Lmin>q: break
            U=min(q, r*(v+1)-1)
            coeff=3*U-2*q
            if coeff>0: val-=coeff*(r+1)
        if val<worst[0]: worst=(val,(u,v))
    print(q,'Phi',Phi(q,3),'LB',worst)
