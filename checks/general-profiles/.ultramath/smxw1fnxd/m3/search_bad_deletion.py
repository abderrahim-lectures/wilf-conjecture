import random
from explore import analyze_c, delta_components

def deletions_stats(r):
    P=r['P_L']; m=r['m']; c=r['c']; rho=r['rho']; q=r['q']
    vals=[]
    for x in P:
        if x==m: continue
        lev=(x+rho)//m
        Pp=[p for p in P if p!=x]
        try: u=analyze_c(Pp,c)
        except Exception: continue
        if u['m']==m and u['c']==c and u['q']==q and u['rho']==rho and u['n']==r['n']-1:
            vals.append((lev,u['F'],x))
    return vals

def check(r,label=''):
    if r['q']!=7 or r['n']<2: return None
    vals=deletions_stats(r)
    if not vals: return None
    s=r['F']
    good=[z for z in vals if z[1]<=s]
    if not good:
        K,S,rh,nLp=delta_components(r)
        return (r['n'],r['m'],r['c'],r['rho'],r['pvec'][:6],r['b'][2:8],s,K+S,nLp,K+S-nLp,vals)
    return None

if __name__=='__main__':
    bad=[]
    # level2 family
    for n in range(2,8):
        B=[0]
        if n>=3: B.append(1)
        for i in range(3,n): B.append(7**(i-2))
        D=max(B)
        for m in range(20,220):
            for d in range(1,min(m//5,30)):
                a=m+d
                P=[m]+[a+b for b in B]
                rho=m-d; c=7*m-rho
                try:r=analyze_c(P,c)
                except Exception: continue
                z=check(r)
                if z: bad.append(('lev2',m,d,r['n'],z))
    print('lev2 bad count',len(bad))
    for z in bad[:20]: print(z)
