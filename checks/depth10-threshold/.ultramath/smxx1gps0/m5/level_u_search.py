from math import comb
import sys

def eval_u(q,n,u,D,a,d):
    # alpha=a/D, beta=d/D; mu=u-alpha+beta = (u*D - a + d)/D
    mun=u*D - a + d
    C0=n*(n-1)*(q-1) - n*(u-1)
    obj=C0
    for r in range(2,q+1):
        j=(mun*r + a)//D
        if j<=q and j>=2:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

if __name__=="__main__":
    D=80
    for q in range(10,15):
        print("q",q)
        for n in range(2,min(q+3,9)):
            best=None; bu=None; bpar=None
            for u in range(2,q):
                # domain: alpha in [0,D-1], beta in [0,D-1]; sample grid
                for a in range(D):
                    for d in range(D):
                        v=eval_u(q,n,u,D,a,d)
                        if best is None or v<best:
                            best=v; bu=u; bpar=(a,d)
            print(f"  n={n}: best_u={bu} val={best} par={bpar}")
