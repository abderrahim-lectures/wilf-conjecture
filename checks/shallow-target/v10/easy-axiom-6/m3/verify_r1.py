#!/usr/bin/env python3
"""Exact verifier for the report theorem:
For every proper numerical semigroup S and every principal proper nonempty
S-ideal E=b+S (r=1),
    D := slack - 4(e-1) >= 0,
with D >= 1 whenever e < m.
All arithmetic is exact Python integer arithmetic; no floating point.
Outputs certificate_r1.json and prints ALL CHECKS PASSED.
"""
import json, os, sys

# ---------- exact Kunz / ideal helpers ----------
def valid_kunz(k):
    m=len(k)
    if k[0]!=0 or any(k[r]<1 for r in range(1,m)): return False
    for a in range(1,m):
        for b in range(a,m):
            s=a+b
            r=s % m
            carry=1 if s>=m else 0
            if r==0: continue
            if k[r] > k[a]+k[b]+carry: return False
    return True

def enum_kunz(m,Q):
    k=[0]*m
    def bt(t):
        if t==m:
            yield tuple(k); return
        for v in range(1,Q+1):
            k[t]=v; ok=True
            for a in range(1,t):
                b=(t-a)%m
                if b==0 or b>=t: continue
                carry=1 if a+b>=m else 0
                if k[t] > k[a]+k[b]+carry: ok=False; break
            if not ok: continue
            for b in range(1,t+1):
                r=(t+b)%m
                if r==0 or r>=t: continue
                carry=1 if t+b>=m else 0
                if k[r] > k[t]+k[b]+carry: ok=False; break
            if not ok: continue
            yield from bt(t+1)
        k[t]=0
    yield from bt(1)

def semigroup_stats(k):
    m=len(k); assert valid_kunz(k)
    w=[0]+[k[r]*m+r for r in range(1,m)]
    maxw=max(w); c=maxw-m+1
    q=max(k[1:])
    rho=q*m-c
    dec=[False]*m
    for a in range(1,m):
        for b in range(a,m):
            v=w[a]+w[b]; r=v % m
            if r and w[r]==v: dec[r]=True
    s=sum(dec[1:]); e=m-s
    g=sum(k[1:]); ell=c-g; W=e*ell-c
    return dict(m=m,k=list(k),w=w,maxw=maxw,c=c,q=q,rho=rho,s=s,e=e,g=g,
                ell=ell,W=W)

def principal_ideal_stats(st,b):
    """Boundary vector / invariants of E=b+S for b in S, b>0."""
    m=st['m']; w=st['w']
    rb=b % m
    cv=[b + w[(i-rb) % m] for i in range(m)]
    lam=[(cv[i]-w[i])//m for i in range(m)]
    assert all((cv[i]-w[i]) % m == 0 for i in range(m))
    delta=sum(lam); Cmax=max(cv)
    alpha=max(0,Cmax-st['maxw'])
    r=0
    for i in range(m):
        mini=True
        for j in range(m):
            if i==j: continue
            d=cv[i]-cv[j]
            if d>0 and d>=w[(i-j) % m]:
                mini=False; break
        if mini: r+=1
    eta=st['ell']+alpha-delta
    e=st['e']; ell=st['ell']; W=st['W']; c=st['c']
    slack=2*r*ell+2*(e+r-1)*alpha+2*W-(e+r)*delta
    assert slack==(e+r)*(ell+eta)-2*c+(e+r-2)*alpha
    assert slack==2*W+2*r*eta+2*(e-1)*alpha-(e-r)*delta
    D=slack-4*(e-1)
    assert r==1 and delta==b and alpha==b and eta==ell
    assert slack==2*W+2*ell+(e-1)*b
    assert D==2*W+2*ell+(e-1)*(b-4)
    return dict(b=b,lam=lam,delta=delta,alpha=alpha,eta=eta,r=r,slack=slack,D=D)

# ---------- checks ----------
def check_algebra_grid():
    eq=[]; min_lt=10**9; min_eq=10**9; rows=0
    for e in range(2,81):
        for s in range(0,81):
            m=e+s
            for ell in range(1,61):
                rows+=1
                A=(2-s)*ell+(e-1)*(m-4)
                B=m+2*ell-3*e+2
                M=max(A,B)
                if s>=1:
                    assert M>=1,(e,s,ell,A,B)
                    min_lt=min(min_lt,M)
                else:
                    assert M>=0,(e,s,ell,A,B)
                    min_eq=min(min_eq,M)
                    if M==0: eq.append((e,s,ell,A,B))
    assert eq==[(2,0,1,0,0),(3,0,1,0,-2)]
    return dict(rows=rows,min_s_ge1=min_lt,min_s_eq0=min_eq,equality_cases=eq)

def check_boxes():
    tot_sg=0; tot_princ=0; minD_lt=None; minD_eq=None
    eq_rows=[]; zhai_rows=0; min_zhai=None
    res_by_m={}
    for m in range(2,8):
        sg_m=0
        for k in enum_kunz(m,4):
            st=semigroup_stats(k); tot_sg+=1; sg_m+=1
            z=2*st['W']+(st['e']-2)*(m-1)
            assert z>=0,(m,k,st['W'],st['e'])
            zhai_rows+=1; min_zhai=z if min_zhai is None else min(min_zhai,z)
            for b in range(1,st['c']+2*m+1):
                if b % m != 0:
                    rb=b % m
                    if b < st['w'][rb]:
                        continue
                idat=principal_ideal_stats(st,b); tot_princ+=1
                D=idat['D']
                A=(2-st['s'])*st['ell']+(st['e']-1)*(m-4)
                B=m+2*st['ell']-3*st['e']+2
                assert D>=A and D>=B
                if st['e']<m:
                    assert D>=1,(m,k,b,idat,D)
                    minD_lt=D if minD_lt is None else min(minD_lt,D)
                else:
                    assert D>=0
                    minD_eq=D if minD_eq is None else min(minD_eq,D)
                    if D==0 and len(eq_rows)<20:
                        eq_rows.append([m,list(k),b])
        res_by_m[str(m)]=sg_m
    return dict(semigroups=tot_sg,principal_ideals=tot_princ,
                minD_e_lt_m=minD_lt,minD_e_eq_m=minD_eq,
                equality_rows_sample=eq_rows,zhai_rows=zhai_rows,
                min_2W_plus=(min_zhai))

def check_symbolic_case_expansions():
    from fractions import Fraction
    rows=0
    for e in range(2,30):
        for s in range(2,30):
            for ell in range(0,25):
                L=(2-s)*(e-Fraction(s+2,2))+(e-1)*(e+s-4)
                R=e*e-3*e+Fraction(s*s-2*s+4,2)
                assert L==R
                rows+=1
    return dict(rows_checked=rows)

def check_phi_box():
    """Exact check of deficit counting (4.1) and D>=Phi on box m<=5,Q<=4,alpha<=3."""
    tot_sg=0; tot_ideals=0; tot_r2=0; phi_nonneg=0; min_D_minus_Phi=None
    for m in range(2,6):
        for k in enum_kunz(m,4):
            st=semigroup_stats(k); tot_sg+=1
            maxw=st['maxw']; w=st['w']
            caps=[(maxw+3-w[i])//m for i in range(m)]
            if caps[0]<1: continue
            lam=[0]*m
            def rec(i):
                nonlocal tot_ideals,tot_r2,phi_nonneg,min_D_minus_Phi
                if i==m:
                    # closure
                    for a in range(m):
                        ca=w[a]+lam[a]*m
                        for j in range(1,m):
                            b=(a+j)%m
                            if ca+w[j] < w[b]+lam[b]*m:
                                return
                    delta=sum(lam); cv=[w[i]+lam[i]*m for i in range(m)]
                    Cmax=max(cv); alpha=max(0,Cmax-maxw)
                    eta=st['ell']+alpha-delta
                    r=0
                    for a in range(m):
                        mini=True
                        for j in range(m):
                            if a==j: continue
                            d=cv[a]-cv[j]
                            if d>0 and d>=w[(a-j)%m]: mini=False; break
                        if mini: r+=1
                    if r==0: return
                    tot_ideals+=1
                    # deficit counting inequality, all proper ideals
                    assert m-r <= sum(eta//k[x] for x in range(1,m)), (m,k,lam,eta,r)
                    if r<2 or r>=st['e']: return
                    tot_r2+=1
                    e=st['e']; ell=st['ell']; W=st['W']
                    d=eta
                    while (e-1)*d < m-r or sum(d//k[x] for x in range(1,m)) < m-r:
                        d+=1
                    kk=e-r; need=max(0,kk+1+d-ell)
                    Phi=2*W-kk*ell+(e+r)*d+(e+r-2)*need-4*(e-1)
                    D=2*r*ell+2*(e+r-1)*alpha+2*W-(e+r)*delta-4*(e-1)
                    assert D>=Phi,(m,k,lam,r,D,Phi,d)
                    diff=D-Phi
                    min_D_minus_Phi=diff if min_D_minus_Phi is None else min(min_D_minus_Phi,diff)
                    if Phi>=0:
                        phi_nonneg+=1
                        assert D>=0
                    return
                lo=1 if i==0 else 0
                for v in range(lo,caps[i]+1):
                    lam[i]=v; rec(i+1)
                lam[i]=0
            rec(0)
    return dict(semigroups=tot_sg,ideals=tot_ideals,r2_r_lt_e_rows=tot_r2,
                phi_nonneg_rows=phi_nonneg,min_D_minus_Phi=min_D_minus_Phi)

def main():
    cert={}
    cert['algebra_grid']=check_algebra_grid()
    cert['symbolic_case_expansions']=check_symbolic_case_expansions()
    cert['boxes']=check_boxes()
    cert['phi_box']=check_phi_box()
    here=os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here,'certificate_r1.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print('ALL CHECKS PASSED')
    print('semigroups checked:',cert['boxes']['semigroups'],
          'principal ideals:',cert['boxes']['principal_ideals'])
    print('min D for r=1,e<m:',cert['boxes']['minD_e_lt_m'],
          'min D for r=1,e=m:',cert['boxes']['minD_e_eq_m'])

if __name__=='__main__':
    main()
