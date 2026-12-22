from sym_min import min_sym
from math import comb

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Rq(q,n):
    return min((q-k)*(n-comb(n+k-1,k)) for k in range(3,q+1))
def Phi(q,n):
    return n*n-comb(n+q-2,q-1)
def base_formula(q,n):
    return n-comb(n+q-2,q-1)

if __name__=='__main__':
    print("q n G_sym formula Phi B R improvement  s_opt")
    for q in range(10,17):
        for n in range(2,min(q,8)+1):
            g,s=min_sym(q,n)
            print(q,n,g,base_formula(q,n),Phi(q,n),Bq(q,n),Rq(q,n),g-base_formula(q,n),s)
