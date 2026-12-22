from semigroup_tools import *

def add_type(r):
    m=r['m']; c=r['c']; P=r['P']; L=r['L']
    # membership for x in [0, 2*m? up to c+m]; use reach via Apéry
    X=r['X']; limit=c+m
    def inS(x):
        if x<0: return False
        return x >= X[x % m]
    gaps=[g for g in range(1,c) if not inS(g)]
    gens=[x for x in P if x>0]
    PF=[]
    for g in gaps:
        if all(inS(g+s) for s in gens):
            PF.append(g)
    r=dict(r); r['PF']=PF; r['type']=len(PF); r['genus']=c-r['Lsize']
    # D,J from beta? compute D=dq-n; J via |L| identity:
    # |L| = 1+(q-1)n - Lp + qD - J  => J = 1+(q-1)n -Lp +qD - |L|
    q=r['q']; n=r['n']; prof=r['prof']; Lp=sum(k*prof[k] for k in range(len(prof)))
    D=r['dq']-n
    J=1+(q-1)*n-Lp+q*D-r['Lsize']
    r['D']=D; r['J']=J; r['Lp']=Lp; r['K']=n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
    return r

if __name__=='__main__':
    from rand_search import rand_semigroup
    import random
    random.seed(1)
    for i in range(20):
        while True:
            try: r=rand_semigroup(maxm=60,maxgens=5)
            except Exception: continue
            if r and r['q']>=6: break
        r=add_type(r)
        print({k:r[k] for k in ['m','c','q','rho','n','Lsize','dq','p_q','W0','phi','slack','type','genus','D','J','Lp','prof','alpha']})
