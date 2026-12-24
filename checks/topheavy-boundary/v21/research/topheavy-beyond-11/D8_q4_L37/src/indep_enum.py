#!/usr/bin/env python3
"""Independent re-derivation of the minimal-depth top-heavy signature lists
for (q,L0)=(5,21),(6,27) and the sharpened capacity (2.4)' filter."""
import sys
from math import comb

def Phi(q,n):
    return n*n - comb(n+q-2, q-1)

def caps_raw(q, alpha, rho, m):
    # alpha is list 1..q-1 (alpha_j), returns cap[2..q] from (N5)
    Lm=rho; L0=m; Lp=max(0,m-rho-1)
    caps=[0]*(q+1)
    for s in range(2,q+1):
        tot=0
        for kap in (-1,0,1):
            prodsum=0
            for j in range(1,q):
                k=s-kap-j
                if k<j or k<1 or k>q-1: continue
                if kap==-1 and (j==1 or k==1): continue
                aj=alpha[j]; ak=alpha[k]
                prodsum += aj*(aj+1)//2 if j==k else aj*ak
            if prodsum==0: continue
            ln = Lm if kap==-1 else (L0 if kap==0 else Lp)
            tot += min(ln, prodsum)
        caps[s]=tot
    return caps

def enum_sigs(q,L0):
    # returns set of rows (L, al1..al_{q-1}, p2..p_{q-1}, n,D,delta,alpha_q,p_q,m,e,rho,0,0)
    out=set()
    al=[0]*(q+1)
    def gen_alpha(i,rem):
        if i==q:
            if rem!=0: return
            yield tuple(al[1:q])
            return
        w=q-i
        for v in range(rem//w+1):
            al[i]=v
            yield from gen_alpha(i+1, rem-v*w)
        al[i]=0
    for av in gen_alpha(1, L0-q):
        alpha=[0]+list(av)  # index 1..q-1
        H=1+sum(alpha[1:q])
        delta=sum((q-1-i)*alpha[i] for i in range(1,q-1))
        # raw alpha_q upper bound from N5 pairwise products at level q
        raw=0
        for j in range(1,q):
            for k in range(j,q):
                if abs(j+k-q)<=1:
                    raw += alpha[j]*(alpha[j]+1)//2 if j==k else alpha[j]*alpha[k]
        if raw==0: continue
        # p_2..p_{q-1}
        def gen_p(i, cur):
            if i==q:
                yield tuple(cur)
                return
            for v in range(alpha[i]+1):
                cur.append(v); yield from gen_p(i+1,cur); cur.pop()
        for pt in gen_p(2,[]):
            # p array 1..q-1; p1=alpha1+1
            p=[0]*(q)
            p[1]=alpha[1]+1
            for idx,val in enumerate(pt, start=2): p[idx]=val
            n=p[1]+sum(p[2:q])
            if n<5: continue
            D=sum(alpha[i]-p[i] for i in range(2,q))
            for aq in range(1, raw+1):
                if aq*(q+delta) <= (n-1)*H: continue
                A0=(q-n)*D + q*aq - n*(n-1+delta)
                B0=(q-1)*D - (n+aq)*delta
                # p_q interval
                num=B0-H-aq+1
                pmin=max(0, -((-num)//(delta+1)))
                pmax=min((A0-1)//(H+delta-1), (A0-B0-1)//(H-1), (H+aq-3*n-1)//2)
                if pmin>pmax: continue
                for pq in range(pmin,pmax+1):
                    m=H+aq+pq; e=n+pq
                    if m<20: continue
                    A=A0-pq*(H+delta-1); B=B0-pq*delta
                    lo=max(0,B); hi=min(A-1,m-1,m-2)
                    if lo>hi: continue
                    lo=max(lo, A0+Phi(q,n))
                    if lo>hi: continue
                    nT=n-p[q-1]
                    if nT<2: continue
                    pT=p[q-1]+pq+aq
                    lo=max(lo, B+pT*delta+Phi(q-1,nT))
                    if lo>hi: continue
                    for rho in range(lo,hi+1):
                        rstar=m-1-rho
                        if alpha[1]>rstar: continue
                        caps=caps_raw(q,alpha,rho,m)
                        ok=True
                        for s in range(2,q):
                            if alpha[s]-p[s] > caps[s]: ok=False; break
                        if not ok: continue
                        if aq>caps[q]: continue
                        row=(L0,)+tuple(alpha[1:q])+tuple(p[2:q])+(n,D,delta,aq,pq,m,e,rho,0,0)
                        out.add(row)
    return out

def _cap_sharp_uncached(q, b, j, rho, m):
    # independent implementation of (2.4)'
    levels=[i for i in range(1,q) if b.get(i,0)>0]
    rstar=m-1-rho
    total=0
    def rec(idx, rem, r, c1, s, prodC):
        nonlocal total
        if idx==len(levels):
            if rem!=0 or r<2: return
            lo=max((j-s)*m-rho, c1-(r-c1)*rho)
            hi=min((j+1-s)*m-rho, r*rstar+1)
            if hi>lo: total += min(prodC, hi-lo)
            return
        i=levels[idx]; bi=b[i]
        for ci in range(rem+1):
            mult=comb(bi+ci-1,ci) if ci>0 else 1
            rec(idx+1, rem-ci, r+ci, c1+(ci if i==1 else 0), s+i*ci, prodC*mult)
    for r in range(2,q+1):
        rec(0,r,0,0,0,1)
    return total

_CAP_CACHE={}
def cap_sharp(q, b, j, rho, m):
    key=(q, tuple(sorted((i,bi) for i,bi in b.items() if bi)), j, rho, m)
    v=_CAP_CACHE.get(key)
    if v is None:
        v=_cap_sharp_uncached(q,b,j,rho,m)
        _CAP_CACHE[key]=v
    return v

def sharp_filter(rows,q):
    keep=set()
    for row in rows:
        alpha=row[1:q]; ptail=row[q:2*q-2]; aq=row[2*q+1]; m=row[2*q+3]; rho=row[2*q+5]
        b={1:alpha[0]}
        for i in range(2,q): b[i]=ptail[i-2]
        eta={i:alpha[i-1]-ptail[i-2] for i in range(2,q)}
        eta[q]=aq
        ok=True
        for j in range(2,q+1):
            if eta[j] > cap_sharp(q,b,j,rho,m): ok=False; break
        if ok: keep.add(row)
    return keep

if __name__=='__main__':
    for q,L in [(5,21),(6,27)]:
        rows=enum_sigs(q,L)
        print(f"q={q} L={L}: our count {len(rows)}")
        fn=f"../research/realisability-additive/sigs/sigs_q{q}_L{L}.txt" if q==5 else f"../research/realisability-additive/sigs6/sigs_q{q}_L{L}.txt"
        saved=set(tuple(map(int,l.split())) for l in open(fn) if l.strip())
        print("  saved count",len(saved),"equal?",rows==saved,"symdiff",len(rows^saved))
        sharp=sharp_filter(rows,q)
        fn2=f"../.ultramath/smxww1lbz/m5/data/sigs_q{q}_L{L}_sharp.txt"
        savedsharp=set(tuple(map(int,l.split())) for l in open(fn2) if l.strip())
        print("  sharp count",len(sharp),"saved",len(savedsharp),"equal?",sharp==savedsharp,"symdiff",len(sharp^savedsharp))
