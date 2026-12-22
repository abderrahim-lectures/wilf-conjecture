from fractions import Fraction
from math import comb
import random

def Phi(q,n):
    return n*n - comb(n+q-2, q-1)

def Grelax(q,u,v,alpha,beta,sigma):
    # alpha,beta,sigma Fractions in [0,1)
    n=3
    # count multisets (r,s) with t=r+s>=2, level j=floor(r*(u-sigma+alpha)+s*(v-sigma+beta)+sigma)
    # iterate t up to enough (level>q+1 stops)
    M={}
    for t in range(2, q+3):
        for r in range(t+1):
            s=t-r
            # x/m = r*(u - sigma + alpha)+s*(v - sigma + beta)
            val = r*(u - sigma + alpha)+s*(v - sigma + beta) + sigma
            j = val.numerator//val.denominator
            if 2<=j<=q:
                M[j]=M.get(j,0)+1
    val = (2*q-3) + (2*q-3*u)+(2*q-3*v)
    for j,c in M.items():
        val += (2*q-3*j)*c
    return val - Phi(q,3)

def test(q, trials=20000):
    worst=None
    for _ in range(trials):
        u=random.randint(1,q-2); v=random.randint(u,q-2)  # a<b but levels could equal; allow u<=v
        d=random.choice([2,3,5,6,7,10,12,15,20,30,60,100,200])
        alpha=Fraction(random.randint(0,d),d)
        beta=Fraction(random.randint(0,d),d)
        sigma=Fraction(random.randint(0,d),d)
        g=Grelax(q,u,v,alpha,beta,sigma)
        if worst is None or g<worst[0]:
            worst=(g,u,v,alpha,beta,sigma)
    return worst

for q in range(6,16):
    print(q, test(q, 5000))
