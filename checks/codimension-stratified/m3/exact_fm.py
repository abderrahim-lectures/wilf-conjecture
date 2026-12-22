from fractions import Fraction

def feasible_3d(ineqs):
    """ineqs: list (a,b,c,d,strict) meaning a x+b y+c z <= d (< if strict).
    Exact Fourier-Motzkin over Q."""
    system=[(tuple(Fraction(v) for v in (a,b,c)), Fraction(d), bool(s)) for a,b,c,d,s in ineqs]
    for var in range(3):
        pos=[]; neg=[]; zero=[]
        for coeffs,rhs,strict in system:
            a=coeffs[0]; rest=coeffs[1:]
            if a>0: pos.append((a,rest,rhs,strict))
            elif a<0: neg.append((-a,rest,rhs,strict))
            else: zero.append((rest,rhs,strict))
        new=[]
        for (a1,r1,b1,s1) in pos:
            for (c2,r2,b2,s2) in neg:
                # a1 x + r1 <= b1 ; -c2 x + r2 <= b2
                # combine: c2*(first)+a1*(second): a1*r2+c2*r1 <= a1*b2+c2*b1
                coeffs=tuple(a1*v2+c2*v1 for v1,v2 in zip(r1,r2))
                rhs=a1*b2+c2*b1
                new.append((coeffs,rhs,s1 or s2))
        for rest,rhs,strict in zero:
            new.append((rest,rhs,strict))
        # keep only constant contradictions and group proportional directions
        norm={}
        for coeffs,rhs,strict in new:
            idx=None
            for ii,v in enumerate(coeffs):
                if v!=0: idx=ii; break
            if idx is None:
                if strict:
                    if not (0<rhs): return False
                else:
                    if not (0<=rhs): return False
                continue
            fac=abs(coeffs[idx])
            key=tuple(v/fac for v in coeffs)
            val=(rhs/fac, strict)
            if key in norm:
                orhs,ostrict=norm[key]
                if val[0]<orhs or (val[0]==orhs and val[1] and not ostrict):
                    norm[key]=val
            else:
                norm[key]=val
        system=[(key,rhs,strict) for key,(rhs,strict) in norm.items()]
        if not system: return True
    return True
