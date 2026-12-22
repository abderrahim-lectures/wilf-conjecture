from fractions import Fraction
from itertools import combinations

def feasible_2d(constraints):
    # constraints list of (at, as, c) meaning at*t+as*s+c >=0
    # eliminate s via Fourier-Motzkin
    one_d=[]
    lowers=[] # as>0 => s >= -(at t+c)/as
    uppers=[] # as<0 => s <= -(at t+c)/as
    for at,as_,c in constraints:
        if as_>0: lowers.append((at,as_,c))
        elif as_<0: uppers.append((at,as_,c))
        else: one_d.append((at,c)) # at t + c >=0
    # for each lower L and upper U: L <= U
    for al,bl,cl in lowers:
        for au,bu,cu in uppers:
            # (-al t - cl)/bl <= (-au t - cu)/bu  with bl>0, bu<0
            # multiply by bl>0: -al t - cl <= bl*(-au t - cu)/bu
            # multiply by bu<0 flips: bu*(-al t - cl) >= bl*(-au t - cu)
            # => ( -al*bu + bl*au) t + (-cl*bu + bl*cu) >=0
            one_d.append((-al*bu + bl*au, -cl*bu + bl*cu))
    lo=None; hi=None
    for a,c in one_d:
        # a t + c >=0
        if a==0:
            if c<0: return False
        elif a>0:
            b=Fraction(-c,a)
            if lo is None or b>lo: lo=b
        else:
            b=Fraction(-c,a)
            if hi is None or b<hi: hi=b
    if lo is not None and hi is not None and lo>hi: return False
    # if feasible interval nonempty, s interval nonempty by construction for every t? 
    # Need also if no lowers/uppers: any s works if one_d feasible; if lowers only choose s large; uppers only small; both L<=U all pairs holds.
    return True

def poly_vertices(constraints):
    # collect vertices of polyhedron in R^2; constraints (a,b,c)>=0
    pts=[]
    n=len(constraints)
    for i,j in combinations(range(n),2):
        a1,b1,c1=constraints[i]; a2,b2,c2=constraints[j]
        det=a1*b2-a2*b1
        if det==0: continue
        # a1 t+b1 s=-c1; a2 t+b2 s=-c2
        t=Fraction((-c1)*b2 - (-c2)*b1, det)
        s=Fraction(a1*(-c2)-a2*(-c1), det)
        ok=True
        for a,b,c in constraints:
            if a*t+b*s+c <0: ok=False; break
        if ok: pts.append((t,s))
    # unique
    return list(dict.fromkeys(pts))

def min_linear_2d(constraints, g):
    # min of g0 + gt*t + gs*s over polyhedron; return (status, value)
    if not feasible_2d(constraints): return ('infeasible', None)
    pts=poly_vertices(constraints)
    # recession cone: directions d with a d_t + b d_s >=0 for all constraints
    # check unbounded descent: exists d !=0 in cone with gt*d_t+gs*d_s <0
    # cone directions from intersections of homogeneous constraints (rays)
    rays=[]
    n=len(constraints)
    for i,j in combinations(range(n),2):
        a1,b1,_=constraints[i]; a2,b2,_=constraints[j]
        det=a1*b2-a2*b1
        if det==0: continue
        # d orthogonal to both? In 2D, intersection of two lines through origin is only 0 unless same line.
        pass
    # Instead find extreme rays of 2D cone by angles: constraints a d_t+b d_s>=0
    # Test candidate directions among normals rotated: for each constraint line boundary a d_t+b d_s=0 -> d=(b,-a) and (-b,a)
    cand_dirs=[]
    for a,b,c in constraints:
        if a==0 and b==0: continue
        cand_dirs.append((b,-a)); cand_dirs.append((-b,a))
    for dt,ds in cand_dirs:
        if dt==0 and ds==0: continue
        if all(a*dt+b*ds>=0 for a,b,c in constraints):
            if gt*dt+gs*ds < 0: return ('unbounded', None)
    if not pts:
        return ('unbounded_or_empty', None)
    vals=[g[0]+g[1]*t+g[2]*s for t,s in pts]
    return ('ok', min(vals))
