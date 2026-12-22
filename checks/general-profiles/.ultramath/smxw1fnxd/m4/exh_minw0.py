import sys,time
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth
from fast_search_w0 import fast_w0
q=int(sys.argv[1]); mmax=int(sys.argv[2])
for m in range(3,mmax+1):
    t=time.time(); xs=gen_depth(m,q); best=10**9; ex=None
    for x in xs:
        w=[0]+[i+m*x[i] for i in range(1,m)]
        qq,rho,n,W0,c,P,nL,dq=fast_w0(w)
        if W0<best: best=W0; ex=(x,rho,n,W0,c,P)
    print("m",m,"q",q,"count",len(xs),"minW0",best,"ex",ex,"time",round(time.time()-t,1),flush=True)
