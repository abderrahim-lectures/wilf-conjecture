import itertools, time, sys
from semigroup_tools import kunz_valid, compute_kunz, phi

def enumerate_kunz(m, maxq):
    best={}
    for x in itertools.product(range(1, maxq+1), repeat=m-1):
        if not kunz_valid(x, m): continue
        r=compute_kunz(x)
        if r['q']<4: continue
        key=(r['q'],r['n'])
        if key not in best or r['W0']<best[key][0]:
            best[key]=(r['W0'], r['slack'], r['W0']-phi(r['q'],r['n']), x, r['prof'], r['rho'], r['Lsize'], r['dq'], r['p_q'])
    return best

if __name__=='__main__':
    maxq=7 if len(sys.argv)<2 else int(sys.argv[1])
    maxm=7 if len(sys.argv)<3 else int(sys.argv[2])
    allbest={}
    for m in range(2,maxm+1):
        t=time.time(); b=enumerate_kunz(m,maxq)
        print('m',m,'time',round(time.time()-t,2), flush=True)
        for k,v in b.items():
            if k not in allbest or v[0]<allbest[k][0]:
                allbest[k]=v
    for k in sorted(allbest):
        q,n=k
        if 4<=q<=maxq and n<=q+2:
            W0,slack,ws,x,prof,rho,Ls,dq,pq=allbest[k]
            print(k,'minW0',W0,'slack',slack,'W0-phi',ws,'prof',prof,'rho',rho,'L',Ls,'dq',dq,'pq',pq,'x',x)
