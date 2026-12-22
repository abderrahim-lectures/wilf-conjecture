#!/usr/bin/env python3
"""Exact checks of the formal type-II signature, the carry-capacity sharpening
example, and the q=4 type-I arithmetic exclusions n=5,6."""
from math import comb
from carry_cap import carry_capacity

def check_formal_typeII():
    q=5; n=5; ps=(5,0,0,0); al=(4,0,3,3); A=54; P=6
    H=1+sum(al)
    delta=3*al[0]+2*al[1]+al[2]
    LT=(q-1)+delta
    L=H+LT
    m=H+A+P
    e=n+P
    rho=q*m-e*L-1
    assert H==11 and delta==15 and LT==19 and L==30 and m==71 and e==11 and rho==24
    W=e*L-(q*m-rho); assert W==-1
    WT=(e+A)*LT-((q-1)*m-rho); assert WT==975
    p4T=0+P+A; W0T=WT-p4T*delta; assert W0T==75
    assert W0T >= 25-comb(5+4-2,4-1) # Phi_4(5)=-10
    b={1:al[0],2:ps[1],3:ps[2],4:ps[3]}
    caps={j:carry_capacity(q,b,j,rho,m) for j in range(2,q+1)}
    assert al[1]-ps[1] <= caps[2]
    assert al[2]-ps[2] <= caps[3]
    assert al[3]-ps[3] <= caps[4]
    assert A <= caps[5]
    print('formal type-II signature OK:',dict(q=q,n=n,p=ps,alpha=al+(A,),p_q=P,H=H,delta=delta,L=L,m=m,e=e,rho=rho,W=W,W_T=WT,W0_T=W0T,caps=caps))

def check_capacity_example():
    q=4; b={1:0,2:4,3:2}; rho=1; m=41
    def old(q,b,j):
        total=0; levels=[i for i in range(1,q) if b.get(i,0)>0]
        def gen(idx,rem,cur):
            nonlocal total
            if idx==len(levels):
                if rem==0:
                    r=sum(cur.values())
                    if r>=2:
                        s=sum(i*cur[i] for i in cur)
                        if abs(s-j)<=r-1:
                            w=1
                            for i,c in cur.items(): w*=comb(b[i]+c-1,c)
                            total+=w
                return
            i=levels[idx]
            for c in range(rem+1):
                cur[i]=c; gen(idx+1,rem-c,cur)
            cur.pop(i,None)
        for r in range(2,q+1): gen(0,r,{})
        return total
    refined=[carry_capacity(q,b,j,rho,m) for j in range(2,5)]
    oldv=[old(q,b,j) for j in range(2,5)]
    assert oldv==[0,10,38] and refined==[0,1,11]
    print('capacity sharpening example: old (m1 2.3) =',oldv,'refined =',refined)

def check_q4_typeI_arith():
    # -Phi_4(n) = C(n,3)
    for n in range(2,20):
        assert -(n*n-comb(n+2,3)) == comb(n,3)
    # n=5: p_4(L-4) <= 10, L>=18 -> p_4*14>=14 contradiction
    assert 1*(18-4) > comb(5,3)
    # n=6: p_4*14 <=20 -> p_4=1
    assert comb(6,3)//14 == 1
    print('q=4 type-I arithmetic: -Phi4(n)=C(n,3); n=5 impossible; n=6 forces p_4=1')

if __name__=='__main__':
    check_formal_typeII(); check_capacity_example(); check_q4_typeI_arith()
    print('ALL FORMAL CHECKS PASSED')
