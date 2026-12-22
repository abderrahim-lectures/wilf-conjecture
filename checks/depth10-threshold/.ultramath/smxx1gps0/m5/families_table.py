from math import comb

def phi(q,n): return n*n - comb(n+q-2,q-1)
def Bq(q,n): return min((q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1))
def famA(q,n): return phi(q,n)-n*(n-1)
def famB(q,n):
    k=q//2
    if k<2: return None
    C0=n*(n-1)*(q-2)
    obj=C0
    R=0
    for r in range(2,q+1):
        j=r+1+r//k
        if j<=q:
            R=r
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj,R

if __name__=="__main__":
    for q in range(10,21):
        print("q",q,"k",q//2)
        for n in range(2,min(q+3,12)):
            g,R=famB(q,n); a=famA(q,n); b=Bq(q,n)-n*(n-1)
            print(f"  n={n}: A={a} Bfam={g} (R={R}) bound={b} Bq={Bq(q,n)} Phi={phi(q,n)} {'B<A' if g<a else ''}")
