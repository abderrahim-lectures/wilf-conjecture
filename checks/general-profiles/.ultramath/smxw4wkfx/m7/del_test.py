from math import comb
from semi import invariants

def Phi(q,n): return n*n-comb(n+q-2,q-1)

def del_test(P,c):
    inv=invariants(P,c)
    m=P[0]; q=inv['q']; n=inv['n']; G=inv['G']
    res=[]
    for i in range(1,len(P)):
        Q=P[:i]+P[i+1:]
        # verify conductor still c? c-1 not in <Q>? check membership via reach
        from semi import reach_below
        r=reach_below(Q,c+m+1,c)
        if r[c-1]:
            # conductor lower; skip exact same c
            continue
        try:
            invT=invariants(Q,c)
        except AssertionError:
            continue
        # need Pcap(Q,c)==Q? if some generator decomposable, n changes more
        dG=G-invT['G']
        res.append((i,P[i],invT['n'],dG,invT['G']))
    return inv,res

if __name__=="__main__":
    # extremal examples from scan4
    ex=[(8,34,0,26),(9,61,0,25),(10,47,0,38),(11,91,11,16),(12,97,0,42)]
    for q,m,rho,t in ex:
        c=q*m-rho
        P=[m,m+t,m+t+1]
        inv,res=del_test(P,c)
        print('q',q,'m',m,'rho',rho,'P',P,'n',inv['n'],'G',inv['G'],'alpha',inv['alpha'],'del',res)
