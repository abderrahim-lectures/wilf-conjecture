from math import comb

def B0_val(q,n,w):
    s=n-1; L=sum(w)
    tot=n*(n-1)*(q-1)-n*L
    # enumerate multiplicity vectors nu (size r>=2) with W=sum nu w <=q-1, coefficient c_{W+1}
    def rec(idx, r, W):
        nonlocal tot
        if idx==s:
            if r>=2 and W<=q-1:
                tot += n*(q-(W+1))-q
            return
        nu=0
        while W+nu*w[idx]<=q-1:
            rec(idx+1, r+nu, W+nu*w[idx])
            nu+=1
    rec(0,0,0)
    return tot

if __name__=='__main__':
    for q in [6,8,10,11,12]:
        for n in [2,3,4]:
            s=n-1
            target=n-comb(n+q-2,q-1)
            import itertools
            best=10**9;bw=None
            if s<=2:
                for w in itertools.product(range(1,q),repeat=s):
                    v=B0_val(q,n,list(w))
                    if v<best: best=v;bw=w
            else:
                for w in itertools.product(range(1,min(q,6)),repeat=s):
                    v=B0_val(q,n,list(w))
                    if v<best: best=v;bw=w
            print(q,n,'min B0',best,'target',target,'at',bw)
