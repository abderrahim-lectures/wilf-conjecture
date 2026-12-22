from fractions import Fraction
from math import gcd

def e_f(r, q, den, l1, l2):
    """e_r = #(k,s) with den*k+l1*r+l2*s <= den*q-1, s in {0,1}, k>=0
       f_r = #(k,s) with den*q <= den*k+l1*r+l2*s <= den*(q+1)-1"""
    A = den*q - 1 - l1*r
    e = 0
    for s in (0,1):
        t = A - l2*s
        if t >= 0:
            e += t//den + 1
    C = den*q - l1*r
    B = den*(q+1) - 1 - l1*r
    f = 0
    for s in (0,1):
        lo = C - l2*s
        hi = B - l2*s
        klo = max(0, -(-lo//den))  # ceil(lo/den)
        khi = hi//den
        if khi >= klo:
            f += khi - klo + 1
    return e, f

def leading_sign(q, den, l1, l2):
    """Return ('neg'/'pos'/'zero', r_lead, coeff_num, coeff_den) for large a."""
    # max r with e_r>0
    rmax=0
    while e_f(rmax+1,q,den,l1,l2)[0]>0:
        rmax+=1
    e_rmax=e_f(rmax,q,den,l1,l2)[0]
    # max r with f_r>0
    rd=rmax
    while e_f(rd+1,q,den,l1,l2)[1]>0:
        rd+=1
    if rd <= rmax:
        return ('pos', rmax, 1, 1)  # a*ell dominates (unless rd? if rd<=rmax positive)
    if rd >= rmax+2:
        return ('neg', rd, -1, 1)
    # rd == rmax+1
    f_rd=e_f(rd,q,den,l1,l2)[1]
    num = rd*e_rmax - q*f_rd
    if num<0: return ('neg', rd, num, 1)
    if num>0: return ('pos', rd, num, 1)
    return ('zero', rd, 0, 1)

def fracs(denmax):
    out=set()
    for d in range(1,denmax+1):
        for p in range(0,d):
            out.add(Fraction(p,d))
    return sorted(out)

if __name__=="__main__":
    G=fracs(8)
    for q in range(4,16):
        found=[]
        for al in G:
            for be in G:
                den=al.denominator*be.denominator//gcd(al.denominator,be.denominator)
                l1=den+int(al*den); l2=2*den+int(be*den)
                sgn,rd,num,dd=leading_sign(q,den,l1,l2)
                if sgn=='neg':
                    found.append((den,str(al),str(be),rd,num))
        if found:
            # pick simplest denominator
            found.sort(key=lambda t:(t[0], abs(t[3])))
            print("q",q,"neg leading count",len(found),"simplest:",found[:3])
        else:
            print("q",q,"NO neg leading in grid den<=8")
