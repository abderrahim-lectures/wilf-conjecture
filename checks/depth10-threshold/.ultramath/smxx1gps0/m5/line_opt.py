from math import comb

def eval_line_int(q,n,mu_num,alpha_num,den):
    # floor((mu_num*r + alpha_num)/den)
    C0=n*(n-1)*(q-2); obj=C0
    for r in range(2,q+1):
        j=(mu_num*r+alpha_num)//den
        if j<=q:
            obj += (n*(q-j)-q)*comb(n+r-2,r)
    return obj

def famB_exact(q,n):
    k=q//2
    return eval_line_int(q,n,k+1,k,k)  # ( (k+1)r + k)/k = r+1+r/k floor? (k+1)r+k over k = r+1+r/k yes floor, alpha=1 -> +k

if __name__=="__main__":
    D=120
    # precompute comb maybe
    for q in range(10,26):
        row=[]
        for n in range(2,min(q+3,11)):
            best=None; bestpar=None
            Br=[0]*(q+1)
            for r in range(2,q+1): Br[r]=comb(n+r-2,r)
            for a in range(D):
                for d in range(D):
                    mun=2*D-a+d
                    obj=n*(n-1)*(q-2)
                    for r in range(2,q+1):
                        j=(mun*r+a)//D
                        if j<=q: obj += (n*(q-j)-q)*Br[r]
                    if best is None or obj<best: best=obj; bestpar=(a,d)
            fa=n*n-comb(n+q-2,q-1)-n*(n-1)
            fb=famB_exact(q,n)
            mark='*' if best<min(fa,fb) else ''
            row.append(f"n{n}:{best}{mark}({bestpar[0]},{bestpar[1]})A{fa}B{fb}")
        print("q",q," ".join(row))
