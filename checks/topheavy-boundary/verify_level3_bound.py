#!/usr/bin/env python3
"""Exact checks for the level-3 witness-capacity inequality and the q=4
type-I residual rows.  All arithmetic is Python integer arithmetic."""
import sys, os
from math import comb

def bound(alpha1, alpha2, p2, rho):
    """max over 0<=b1<=min(alpha2,p2,rho) of C(alpha1+b1+1,2)+(alpha1+b1)(alpha2-b1)
    here b1=# {i in B-zone: x_i=1}; note b1<=p2 and b1<=alpha2 and b1<=rho."""
    best=-1; arg=None
    for b1 in range(0, min(alpha2,p2,rho)+1):
        n1=alpha1+b1; n2A=alpha2-b1
        v=comb(n1+1,2)+n1*n2A
        if v>best: best=v; arg=b1
    return best,arg

def check_row(d):
    a1,a2,a3,rho,p2=d['al1'],d['al2'],d['al3'],d['rho'],d['p2']
    b,arg=bound(a1,a2,p2,rho)
    return b>=a3, b, arg

def main():
    root=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..','..'))
    # 1) verify the inequality on explicit small Kunz vectors
    bad=0; tot=0
    for m in range(2,6):
        from itertools import product
        for vals in product(range(1,5), repeat=m-1):
            x=[0]+list(vals)
            ok=True
            for i in range(1,m):
                for j in range(1,m):
                    s=i+j
                    if s==m: continue
                    if s<m:
                        if x[s]>x[i]+x[j]: ok=False;break
                    else:
                        if x[s-m]>x[i]+x[j]+1: ok=False;break
                if not ok: break
            if not ok: continue
            # only depth q=4 (conductor from max w)
            w=[i+m*x[i] for i in range(m)]
            c=max(w)-m+1; q=-(-c//m)
            if q!=4: continue
            rho=q*m-c
            Aend=m-rho
            # levels / alpha
            lev=[(w[i]+rho)//m for i in range(m)]
            al=[0]*5; al[0]=1
            for i in range(1,m):
                if lev[i]<=3: al[lev[i]]+=1
            # p3=0 required for the inequality statement
            # compute primitive X_i
            prim=[0]*5
            for i in range(1,m):
                isp=True
                for j in range(1,m):
                    s=w[i]-w[j]
                    if s>0 and s>=w[s%m]: isp=False;break
                if isp and lev[i]<=4: prim[lev[i]]+=1
            if prim[3]!=0: continue
            # b1 = # {i>=Aend: x_i=1}; n2A = # {i<Aend: x_i=2}
            b1=sum(1 for i in range(Aend,m) if x[i]==1)
            n2A=sum(1 for i in range(1,Aend) if x[i]==2)
            n1=sum(1 for i in range(1,m) if x[i]==1)
            if al[3] > comb(n1+1,2)+n1*n2A:
                bad+=1; print('VIOLATION',m,x,al,b1,n2A)
            tot+=1
    print('small depth-4 Kunz vectors with p3=0 checked:',tot,'violations:',bad)
    # 2) apply to m4 residual lists if present
    base=os.path.join(root,'.ultramath/smxx4rmrl/m4/work')
    for name in ['final_n12.txt','final_n13.txt','final_n14.txt']:
        fn=os.path.join(base,name)
        if not os.path.exists(fn):
            print(name,'missing'); continue
        with open(fn) as f:
            h=f.readline().split()
            rows=[dict(zip(h,map(int,l.split()))) for l in f if l.strip()]
        killed=0; slacks=[]
        for d in rows:
            ok,b,arg=check_row(d)
            slacks.append(b-d['al3'])
            if not ok: killed+=1
        print(name,'rows',len(rows),'killed_by_bound',killed,'min_slack',min(slacks),'max_slack',max(slacks))
    print('ALL CHECKS DONE')

if __name__=='__main__': main()
