#!/usr/bin/env python3
"""Exact enumeration of residual critical type-I signatures at q=4, n=7,8
with all proved arithmetic, truncation, capacity and minimality constraints.
Writes residual_q4_n{n}.txt with columns:
n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4
"""
from math import comb
import functools, sys
from carry_cap import carry_capacity as cap0

@functools.lru_cache(maxsize=None)
def cap_cached(q,bt,j,rho,m):
    return cap0(q,dict(bt),j,rho,m)
def cap(q,b,j,rho,m): return cap_cached(q,tuple(sorted(b.items())),j,rho,m)

def enumerate_n(n):
    sols=[]
    C=comb(n,3)
    # p1+p2+p3=n, p1>=1
    for p1 in range(1,n+1):
      for p2 in range(0,n-p1+1):
        p3=n-p1-p2
        a1=p1-1; b={1:a1,2:p2,3:p3}
        Lmin=max(18, 3*4)  # |L|>=18 known; 3q=12
        # P>=2 residual because P=1 excluded by q<=11 theorem; P*(L-4)<=C
        # For P>=2: L-4 <= C//2
        Lmax=min(C//2 + 4, 4 + 3*a1 + 2*(p2+20) + (p3+20)) # loose; derive alpha bounds later
        # loop alpha2,alpha3 consistent with L=4+3a1+2a2+a3 <= Lmax
        maxL=C//2+4
        for a2 in range(p2, (maxL-4-3*a1)//2 + 2):
          rem=maxL-4-3*a1-2*a2
          if rem<0: break
          for a3 in range(p3, rem+1):
            L=4+3*a1+2*a2+a3
            if L<Lmin or L>maxL: continue
            H=1+a1+a2+a3; delta=2*a1+a2; LT=3+delta
            if L!=H+LT: continue
            # P range P>=2, P*(L-4)<=C
            Pmax=min(C//(L-4), 10) # B_q bound, p_q small for n<=8
            for P in range(2,Pmax+1):
              # A range from rho: rho=4(H+A+P)-(n+P)L-1 in [0,m-2=H+A+P-2]
              C0=4*H+4*P-(n+P)*L-1
              Alo=max(1, (-C0+3)//4)
              Ahi=(H+P-2-C0)//3
              if Alo>Ahi: continue
              for A in range(Alo,Ahi+1):
                m=H+A+P; e=n+P; rho=4*m-e*L-1
                if not(0<=rho<=m-2): continue
                if m<20 or 3*e>=m: continue
                WT=(e+A)*LT-(3*m-rho)
                if WT<0: continue
                p3T=p3+P+A; W0T=WT-p3T*delta
                if W0T<0: continue
                if 2*(m-e)*(L-1) < (n-1)*(e+1): continue
                if a2-p2 > cap(4,b,2,rho,m): continue
                if a3-p3 > cap(4,b,3,rho,m): continue
                c4=cap(4,b,4,rho,m)
                if A>c4: continue
                sols.append((n,p1,p2,p3,a1,a2,a3,A,P,H,delta,LT,L,m,e,rho,WT,W0T,c4))
    return sols

if __name__=='__main__':
    for n in [7,8]:
        sols=enumerate_n(n)
        fn=f'residual_q4_n{n}.txt'
        with open(fn,'w') as f:
            f.write('n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4\n')
            for s in sols: f.write(' '.join(map(str,s))+'\n')
        from collections import Counter
        print('n',n,'count',len(sols),'Pdist',dict(Counter(s[8] for s in sols)),'Ldist',dict(Counter(s[13] for s in sols)))
