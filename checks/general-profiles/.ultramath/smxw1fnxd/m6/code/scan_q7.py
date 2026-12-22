from lp_full import build_lp
from fractions import Fraction
from itertools import product
import sys,time
q=7
breaks=[Fraction(0),Fraction(1,6),Fraction(1,5),Fraction(1,4),Fraction(1,3),Fraction(2,5),Fraction(1,2),Fraction(3,5),Fraction(2,3),Fraction(3,4),Fraction(4,5),Fraction(5,6),Fraction(1)]
def profiles(n,k,minfirst=1):
    # p1..pk sum n, p1>=minfirst, pj>=0
    if k==1:
        if n>=minfirst: yield (n,)
        return
    for first in range(minfirst,n+1):
        for rest in profiles(n-first,k-1,0):
            yield (first,)+rest
nmax=int(sys.argv[1]) if len(sys.argv)>1 else 5
p6mode=sys.argv[2] if len(sys.argv)>2 else 'zero'
t0=time.time()
neg=[]
for n in range(2,nmax+1):
    cnt=0
    for pr in profiles(n,5):
        p=list(pr)+([0] if p6mode=='zero' else [0])
        # for now p6=0; profile length 6
        p=p[:6]
        if p6mode=='pos':
            # add p6 = n-sum? not now
            continue
        cnt+=1
        worst=1e9; winfo=None
        for i in range(len(breaks)-1):
            lam=breaks[i]; mu=breaks[i+1]
            val,res,_,_,_=build_lp(q,p,lam,mu,use_cap=True)
            if val is None:
                print("LP FAIL",p,lam,mu); continue
            if val<worst: worst=val; winfo=(lam,mu)
        if worst< -1e-6:
            neg.append((worst,p,winfo))
        if cnt%20==0: print("n",n,"done",cnt,"time",round(time.time()-t0,1),flush=True)
    print("n",n,"profiles",cnt,"neg",len(neg),"min",min([x[0] for x in neg],default=None),flush=True)
print("NEGATIVE LIST")
for x in sorted(neg)[:50]: print(x)
print("total time",time.time()-t0)
