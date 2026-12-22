import itertools, sys, time
from fractions import Fraction

PAIRS = [(i,j) for i in range(4) for j in range(i,4)]
NPAIR = len(PAIRS)  # 10
NV = 5  # x0,x1,x2,x3,q

def rref(eqs, nv=NV):
    # eqs: list of (coeff list length nv, rhs int)
    rows = len(eqs)
    M = [[Fraction(x) for x in c] + [Fraction(rhs)] for c, rhs in eqs]
    r = 0
    piv = []
    for col in range(nv):
        p = None
        for rr in range(r, rows):
            if M[rr][col] != 0:
                p = rr; break
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        val = M[r][col]
        M[r] = [x/val for x in M[r]]
        for rr in range(rows):
            if rr != r and M[rr][col] != 0:
                f = M[rr][col]
                Mr = M[r]
                M[rr] = [a - f*b for a,b in zip(M[rr], Mr)]
        piv.append(col); r += 1
        if r == rows: break
    for rr in range(rows):
        if all(M[rr][c] == 0 for c in range(nv)) and M[rr][nv] != 0:
            return None
    free = [c for c in range(nv) if c not in piv]
    part = [Fraction(0)]*nv
    for idx,col in enumerate(piv):
        part[col] = M[idx][nv]
    basis = []
    for f in free:
        vec = [Fraction(0)]*nv
        vec[f] = Fraction(1)
        for idx,col in enumerate(piv):
            vec[col] = -M[idx][f]
        basis.append(vec)
    return part, basis

def ceil_f(x): return -((-x.numerator)//x.denominator)
def floor_f(x): return x.numerator//x.denominator

def enum_solutions(part, basis, B_const, B_dir, max_dim=1):
    # variables x0..x3 >=1, q(idx4)>=4, B=B_const+B_dir*t <=0 where t param if 1 basis
    if len(basis) > max_dim:
        return ('dim%d' % len(basis), None)
    if len(basis)==0:
        vals = part
        if all(v.denominator==1 for v in vals):
            ints = [int(v) for v in vals]
            if ints[4]>=4 and all(ints[i]>=1 for i in range(4)) and B_const<=0:
                return ('ok', [(int(B_const), ints)])
        return ('ok', [])
    b = basis[0]
    # parameter t, x_i=part_i+b_i t, q=part_4+b_4 t
    lo = None; hi = None; feasible=True
    def update(coef, const): # coef*t+const >=0
        nonlocal lo,hi,feasible
        if coef==0:
            if const<0: feasible=False
            return
        bound = Fraction(-const, coef)
        if coef>0:
            if lo is None or bound>lo: lo=bound
        else:
            if hi is None or bound<hi: hi=bound
    for i in range(4):
        update(b[i], part[i]-1)
    update(b[4], part[4]-4)
    update(-B_dir, -B_const)
    if not feasible: return ('ok', [])
    if lo is not None and hi is not None and lo>hi: return ('ok', [])
    # find integer points: choose variable with nonzero direction? Need all variables integer.
    # parameterize rational line; find integer t constraints via congruences
    # Use a variable with nonzero b to enumerate integer values if bounded; else check if ray unbounded
    idx = None
    for c in [4,0,1,2,3]:
        if b[c]!=0:
            idx=c; break
    if idx is None:
        return ('ok', [])
    # range of variable idx
    minx = 4 if idx==4 else 1
    # collect bounds for t from lo/hi; if one side missing -> unbounded unless integrality blocks?
    # check if feasible interval unbounded on a side
    if lo is None or hi is None:
        # Could be unbounded; for safety report unbounded
        return ('unbounded', (part,basis,B_const,B_dir,lo,hi))
    # enumerate integer values of variable idx between ceilings
    vlo = part[idx] + b[idx]*lo
    vhi = part[idx] + b[idx]*hi
    if vlo>vhi: vlo,vhi = vhi,vlo
    if vlo < minx: vlo = Fraction(minx)
    xmin = max(minx, ceil_f(vlo)); xmax = floor_f(vhi)
    if xmax - xmin > 200000:
        return ('toolong', (xmax-xmin))
    out=[]
    for xv in range(xmin, xmax+1):
        t = (Fraction(xv)-part[idx])/b[idx]
        if lo is not None and t<lo: continue
        if hi is not None and t>hi: continue
        vals=[part[i]+t*b[i] for i in range(NV)]
        if all(v.denominator==1 for v in vals):
            ints=[int(v) for v in vals]
            if ints[4]>=4 and all(ints[i]>=1 for i in range(4)):
                Bv = B_const+B_dir*t
                if Bv.denominator!=1: raise Exception('nonint B')
                Bv=int(Bv)
                if Bv<=0:
                    out.append((Bv,ints))
    return ('ok', out)

def run_alpha(alpha, kappas=(-1,0,1)):
    total_subsets=0; consistent=0; under=0; unb=0; toolong=0; rows=[]
    t0=time.time()
    for Aind in itertools.combinations(range(NPAIR), alpha):
        total_subsets += 1
        for kaps in itertools.product(kappas, repeat=alpha):
            eqs=[]
            for pi,k in zip(Aind,kaps):
                i,j=PAIRS[pi]
                c=[0]*NV
                c[i]+=1; c[j]+=1; c[4]-=1
                eqs.append((c,k))
            res=rref(eqs)
            if res is None: continue
            consistent+=1
            part,basis=res
            if len(basis)>1:
                under+=1; continue
            # B = 5*sum x - q*alpha
            B_const=5*sum(part[:4]) - alpha*part[4]
            if len(basis)==0:
                B_dir=Fraction(0)
            else:
                b=basis[0]
                B_dir=5*sum(b[:4]) - alpha*b[4]
            status,data=enum_solutions(part,basis,B_const,B_dir)
            if status=='ok':
                for B,ints in data:
                    rows.append((B, ints, Aind, kaps))
            elif status=='unbounded': unb+=1
            elif status=='toolong': toolong+=1
            else: under+=1
    print(f"alpha={alpha}: subsets={total_subsets}, consistent={consistent}, dim>1={under}, unbounded={unb}, toolong={toolong}, rows={len(rows)}, time={time.time()-t0:.1f}")
    if rows:
        from collections import Counter
        print("  B values:", Counter(r[0] for r in rows))
        print("  min B", min(r[0] for r in rows), "max q", max(r[1][4] for r in rows), "max xi", max(max(r[1][:4]) for r in rows))
        for r in sorted(rows)[:10]:
            print("  sample", r[0], r[1], "A", [PAIRS[p] for p in r[2]], "kap", r[3])
    return rows, dict(unb=unb,toolong=toolong)

if __name__=='__main__':
    for alpha in [10,9]:
        run_alpha(alpha)
