"""Checks for the general families:
(1) concentrated family theta=1/(q-2): leading coefficient of W0(a) is -1/(q-1)!;
(2) support-{1,2} p2>=1 family: six (alpha,beta) pairs cover all q mod 120
    with negative leading coefficient (b=1);
(3) explicit table of parameters with W0<0 for 4<=q<=60 (a=2q, b=1).
All exact integers/ Fractions.
"""
from fractions import Fraction
from math import gcd, comb, factorial
from leading import leading_sign, e_f
from genericmodel import generic_invariants

def fracs(dm):
    out=set()
    for d in range(1,dm+1):
        for p in range(0,d):
            out.add(Fraction(p,d))
    return sorted(out)

def main():
    print("(1) concentrated family alpha=1/(q-2) [den=q-2,l1=q-1,b=0]")
    for q in range(4,61):
        den=q-2; l1=q-1
        # e,f with only s=0: use e_f but l2 huge so s=1 never contributes
        l2 = 10**9
        # compute e_{q-2}, f_{q-1} directly
        def e0(r):
            A=den*q-1-l1*r
            return A//den+1 if A>=0 else 0
        def f0(r):
            C=den*q-l1*r; B=den*(q+1)-1-l1*r
            klo=max(0,-(-C//den)); khi=B//den
            return max(0,khi-klo+1)
        assert e0(q-2)==1 and f0(q-1)==1, (q,e0(q-2),f0(q-1))
        assert e0(q-1)==0
        assert f0(q)==0
        # leading coeff numerator (q-1)*e - q*f = -1
        assert (q-1)*e0(q-2) - q*f0(q-1) == -1
    print("    checked q=4..60: e_{q-2}=1, f_{q-1}=1, leading coeff = -1/(q-1)! < 0")
    # explicit bracket inequality at a=q^5 for 4<=q<=299
    for q in range(4,300):
        a=q**5
        B=Fraction(a+1)-Fraction(q*(a+q-2),q-1)+Fraction((a+1)*(q+1)*q*(q-2),a)
        assert B<0, (q,B)
    print("    bracket < 0 at a=q^5 for all 4<=q<=299")

    print("(2) support-{1,2} family: cover of q mod 120 by six (alpha,beta)")
    pairs=[(Fraction(1,8),Fraction(1,8)),(Fraction(1,7),Fraction(1,8)),
           (Fraction(1,4),Fraction(1,8)),(Fraction(1,6),Fraction(1,8)),
           (Fraction(1,3),Fraction(1,8)),(Fraction(1,2),Fraction(1,8))]
    params=[]
    for al,be in pairs:
        den=al.denominator*be.denominator//gcd(al.denominator,be.denominator)
        l1=den+int(al*den); l2=2*den+int(be*den)
        params.append((al,be,den,l1,l2))
    cov=[0]*120
    for r in range(120):
        q=4+((r-4)%120)
        for (al,be,den,l1,l2) in params:
            if leading_sign(q,den,l1,l2)[0]=='neg':
                cov[r]+=1
    assert all(c>0 for c in cov), [r for r in range(120) if cov[r]==0]
    print("    all 120 residue classes have negative leading coefficient; coverage counts:",
          {f"{al},{be}": sum(1 for q in range(4,124) if leading_sign(q,
             p[2],p[3],p[4])[0]=='neg' and p[0]==al and p[1]==be) for p in params for al,be in [(p[0],p[1])]})

    print("(3) explicit W0<0 configurations 4<=q<=60 (a=2q,b=1, grid den<=10)")
    G=fracs(10)
    cands=[]
    for al in G:
        for be in G:
            if be==0: continue
            den=al.denominator*be.denominator//gcd(al.denominator,be.denominator)
            l1=den+int(al*den); l2=2*den+int(be*den)
            cands.append((al,be,den,l1,l2))
    rows=[]
    for q in range(4,61):
        ok=None
        for (al,be,den,l1,l2) in cands:
            if leading_sign(q,den,l1,l2)[0]!='neg': continue
            r=generic_invariants(q,den,l1,l2,2*q,1)
            if r['W0']<0:
                ok=(q,str(al),str(be),2*q,1,r['ell'],r['dq'],r['n'],r['W0']); break
        assert ok is not None, q
        rows.append(ok)
    print("    found for all q=4..60; first rows:")
    for row in rows[:12]: print("     ",row)
    print("    q=60 row:",rows[-1])
    # save JSON table (with Bq margin)
    from verify_witnesses import Bq
    import json
    jrows=[]
    for (q,al,be,a,b,ell,dq,n,W0) in rows:
        jrows.append(dict(q=q,alpha=al,beta=be,a=a,b=b,ell=ell,d_q=dq,n=n,W0=W0,Bq=Bq(q,n)))
        assert W0>=Bq(q,n)
    with open("out/family_rows_q4_60.json","w") as f:
        json.dump(jrows,f,indent=0)
    print("    wrote out/family_rows_q4_60.json; all rows satisfy W0>=Bq(n)")
    print("ALL FAMILY CHECKS PASSED")

if __name__=="__main__":
    main()
