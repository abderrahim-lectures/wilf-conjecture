from math import comb

def phi(q,n): return n*n - comb(n+q-2,q-1)
def Bq(q,n): return min((q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1))

def val(q,n,d,D):
    b=n-1
    C0=n*(n-1)*(q-2)
    obj=C0
    for r in range(2,q+1):
        j=r+1+(r*d)//D
        if j<=q:
            B=comb(n+r-2,r)
            obj += (n*(q-j)-q)*B
    return obj

def best(q,n,D=2000):
    bv=None;bd=None
    for d in range(D):
        v=val(q,n,d,D)
        if bv is None or v<bv: bv=v;bd=d
    return bv,bd

if __name__=="__main__":
    import sys
    D=int(sys.argv[1]) if len(sys.argv)>1 else 1000
    for q in (10,11,12,13,14,15):
        row=[]
        for n in range(2,min(q+2,11)):
            bv,bd=best(q,n,D)
            fa=phi(q,n)-n*(n-1)
            row.append(f"n={n}:{bv}{'*' if bv<fa else ''}(d={bd})")
        print("q",q," ".join(row))
