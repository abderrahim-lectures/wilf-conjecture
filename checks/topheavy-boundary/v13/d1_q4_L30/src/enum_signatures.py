#!/usr/bin/env python3
"""Enumerate the necessary (N1)-(N5) signatures of topheavy-exclusion.md for a
fixed depth q and left length L0.

Output format (one row per (signature,rho)), matching the accepted m6
enumeration:
  L0, alpha_1..alpha_{q-1}, p_2..p_{q-1},
  n, D, delta, alpha_q, p_q, m, e, rho, 0, 0

All loops and ceilings are exact Python integers.  The conditions are:
  N1: n>=5, m>=20, e<m/3, 0<=rho<=m-2;
  N2: alpha_q>=1, n(T)=n-p_{q-1}>=2, delta>=floor(q/2)-1;
  N3: W0(S)>=Phi_q(n), W0(T)>=Phi_{q-1}(n(T));
  N4: level/profile identities and |L|=L0;
  N5: level-pair sumset/carry caps.
The script writes the signature file and prints counts and SHA-256.
"""
from math import comb
import hashlib, sys

def Phi(q,n):
    return n*n - comb(n+q-2, q-1)

def caps_for(q, a, rho, m):
    Lm=rho; L0=m; Lp=max(0,m-rho-1)
    def prod(j,k):
        x=a[j]; y=a[k]
        return x*(x+1)//2 if j==k else x*y
    cap=[0]*(q+1)
    for i in range(2,q+1):
        tot=0
        for kappa in (-1,0,1):
            s=0
            for j in range(1,q):
                k=i-kappa-j
                if k<j or k>q-1 or k<1: continue
                if kappa==-1 and (j==1 or k==1): continue
                s += prod(j,k)
            if s==0: continue
            if kappa==-1: ln=Lm
            elif kappa==0: ln=L0
            else: ln=Lp
            tot += min(ln,s)
        cap[i]=tot
    return cap

def enum_q_L(q,L):
    res=[]
    # (plain recursive helper returns results through res)
    al=[0]*q
    def gen_alpha(i,rem):
        if i==q:
            if rem==0: yield tuple(al[1:q])
            return
        w=q-i
        for v in range(0,rem//w+1):
            al[i]=v
            yield from gen_alpha(i+1,rem-v*w)
        al[i]=0
    for av in gen_alpha(1,L-q):
        a=[0]+list(av)
        H=1+sum(a[1:q])
        delta=sum((q-1-i)*a[i] for i in range(1,q-1))
        def gen_p(i,curp):
            if i==q:
                p2=[0]*q
                for idx,val in enumerate(curp,start=2): p2[idx]=val
                n=a[1]+1+sum(p2[2:q])
                if n<5: return
                D=sum(a[i]-p2[i] for i in range(2,q))
                raw=0
                for j in range(1,q):
                    for k in range(j,q):
                        if abs(j+k-q)<=1:
                            raw += (a[j]*(a[j]+1)//2 if j==k else a[j]*a[k])
                if raw==0: return
                for alpha in range(1,raw+1):
                    if alpha*(q+delta) <= (n-1)*H: continue
                    A0=(q-n)*D + q*alpha - n*(n-1+delta)
                    B0=(q-1)*D - (n+alpha)*delta
                    pmax1=(A0-1)//(H+delta-1)
                    pmax2=(A0-B0-1)//(H-1)
                    num=B0-H-alpha+1
                    pmin=max(0, -((-num)//(delta+1)))
                    pmax3=(H+alpha-3*n-1)//2
                    pmax=min(pmax1,pmax2,pmax3)
                    if pmin>pmax: continue
                    for p in range(pmin,pmax+1):
                        m=H+alpha+p; e=n+p
                        if m<20 or 3*e>=m: continue
                        A=A0-p*(H+delta-1); B=B0-p*delta
                        lo=max(0,B); hi=min(A-1,m-1,m-2)
                        if lo>hi: continue
                        lo=max(lo,A0+Phi(q,n))
                        if lo>hi: continue
                        nT=n-p2[q-1]
                        if nT<2: continue
                        if delta < q//2 - 1: continue
                        pT=p2[q-1]+p+alpha
                        lo=max(lo, B + pT*delta + Phi(q-1,nT))
                        if lo>hi: continue
                        for rho in range(lo,hi+1):
                            rstar=m-1-rho
                            if a[1]>rstar: continue
                            cap=caps_for(q,a,rho,m)
                            ok=True
                            for i in range(2,q):
                                if a[i]-p2[i] > cap[i]: ok=False; break
                            if not ok or alpha>cap[q]: continue
                            res.append((L,tuple(a[1:q]),tuple(p2[2:q]),n,D,delta,alpha,p,m,e,rho))
                return
            for val in range(0,a[i]+1):
                curp.append(val); gen_p(i+1,curp); curp.pop()
        gen_p(2,[])
    return res

def main():
    if len(sys.argv)!=4:
        print("usage: enum_signatures.py q L outfile"); return 2
    q=int(sys.argv[1]); L=int(sys.argv[2]); out=sys.argv[3]
    rows=list(enum_q_L(q,L))
    with open(out,'w') as f:
        for r in rows:
            row=(r[0],)+r[1]+r[2]+(r[3],r[4],r[5],r[6],r[7],r[8],r[9],r[10],0,0)
            f.write(' '.join(map(str,row))+'\n')
    h=hashlib.sha256(open(out,'rb').read()).hexdigest()
    print(f"q={q} L={L} rows={len(rows)} sha256={h}")
    return 0

if __name__=='__main__':
    sys.exit(main())
