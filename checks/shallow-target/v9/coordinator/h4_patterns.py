import itertools, sys, time, json
from fractions import Fraction
from collections import Counter, defaultdict

PAIRS = [(i,j) for i in range(4) for j in range(i,4)]
NPAIR = 10
NV = 5  # x0,x1,x2,x3,q

# permutations of 4 vertices
PERMS = list(itertools.permutations(range(4)))
def pair_map(perm):
    mp = {}
    for idx,(i,j) in enumerate(PAIRS):
        a,b = perm[i], perm[j]
        if a>b: a,b=b,a
        mp[idx] = PAIRS.index((a,b))
    return mp
PAIR_MAPS = [pair_map(p) for p in PERMS]

def canon_pattern(active, kaps):
    # active sorted tuple of pair indices, kaps corresponding
    d = dict(zip(active,kaps))
    best = None
    for mp in PAIR_MAPS:
        nd = {}
        for idx,k in d.items():
            ni = mp[idx]
            nd[ni] = k
        tup = tuple(sorted(nd.items()))
        if best is None or tup < best:
            best = tup
    return best

def canonical_patterns(alpha, kappas=(-1,0,1)):
    seen = set()
    # iterate all
    for active in itertools.combinations(range(NPAIR), alpha):
        for kaps in itertools.product(kappas, repeat=alpha):
            c = canon_pattern(active,kaps)
            if c not in seen:
                seen.add(c)
    return sorted(seen)

def rref(eqs, nv=NV):
    rows = len(eqs)
    M = [[Fraction(x) for x in c] + [Fraction(rhs)] for c, rhs in eqs]
    r = 0; piv = []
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

def analyze_system(part, basis, B_const_coeffs, alpha):
    # B_const_coeffs maps? simpler: B = 5 sum x - alpha q; pass function? compute B from part,basis directly
    Bc = 5*sum(part[:4]) - alpha*part[4]
    if len(basis)==0:
        Bdirs = []
    else:
        Bdirs = [5*sum(b[:4]) - alpha*b[4] for b in basis]
    if len(basis)>1:
        # check if any 2d family with bounded B<=0 maybe; report
        return ('dim%d'%len(basis), None)
    if len(basis)==0:
        if all(v.denominator==1 for v in part):
            ints=[int(v) for v in part]
            if ints[4]>=4 and all(ints[i]>=1 for i in range(4)) and Bc<=0:
                return ('rows', [(int(Bc), ints)])
        return ('rows', [])
    b=basis[0]; Bd=Bdirs[0]
    lo=None; hi=None; feasible=True
    def update(coef,const):
        nonlocal lo,hi,feasible
        if coef==0:
            if const<0: feasible=False
            return
        bound=Fraction(-const,coef)
        if coef>0:
            if lo is None or bound>lo: lo=bound
        else:
            if hi is None or bound<hi: hi=bound
    for i in range(4): update(b[i],part[i]-1)
    update(b[4],part[4]-4)
    update(-Bd,-Bc)
    if not feasible: return ('rows',[])
    if lo is not None and hi is not None and lo>hi: return ('rows',[])
    # identify parameter t interval
    if lo is None and hi is None:
        # free line both directions; only if B<=0 holds constant (Bd=0,Bc<=0)
        if Bd==0 and Bc<=0:
            return ('line', (part,basis,Bc))
        return ('unbounded_bad', (part,basis,Bc,Bd))
    if lo is None or hi is None:
        # half-line; if Bd<=0 maybe as t->+inf B decreases; check direction
        # we handle by looking for integer solutions on finite side? Could be infinite.
        # We'll report symbolic line
        if Bd==0 and Bc<=0:
            return ('halfline', (part,basis,Bc,lo,hi))
        return ('halfline', (part,basis,Bc,lo,hi))
    # bounded interval: enumerate variable idx nonconstant
    idx=None
    for c in [4,0,1,2,3]:
        if b[c]!=0: idx=c; break
    if idx is None: return ('rows',[])
    minx=4 if idx==4 else 1
    vlo=part[idx]+b[idx]*lo; vhi=part[idx]+b[idx]*hi
    if vlo>vhi: vlo,vhi=vhi,vlo
    if vlo<minx: vlo=Fraction(minx)
    xmin=max(minx,ceil_f(vlo)); xmax=floor_f(vhi)
    if xmax-xmin>1000000:
        return ('toolong',(xmax-xmin))
    out=[]
    for xv in range(xmin,xmax+1):
        t=(Fraction(xv)-part[idx])/b[idx]
        if lo is not None and t<lo: continue
        if hi is not None and t>hi: continue
        vals=[part[i]+t*b[i] for i in range(NV)]
        if all(v.denominator==1 for v in vals):
            ints=[int(v) for v in vals]
            if ints[4]>=4 and all(ints[i]>=1 for i in range(4)):
                Bv=Bc+Bd*t
                if Bv.denominator!=1: raise Exception('nonint B')
                Bv=int(Bv)
                if Bv<=0: out.append((Bv,ints))
    return ('rows',out)

def run(alpha, kappas=(-1,0,1), verbose=True):
    t0=time.time()
    pats=canonical_patterns(alpha,kappas)
    if verbose: print(f"alpha={alpha}: canonical patterns={len(pats)} (time {time.time()-t0:.1f}s)")
    rows=[]; lines=[]; kinds=Counter()
    for pat in pats:
        eqs=[]
        for pi,k in pat:
            i,j=PAIRS[pi]
            c=[0]*NV; c[i]+=1; c[j]+=1; c[4]-=1
            eqs.append((c,k))
        res=rref(eqs)
        if res is None: continue
        kind,data=analyze_system(res[0],res[1],None,alpha)
        kinds[kind]+=1
        if kind=='rows':
            for B,ints in data:
                rows.append((B,ints,pat))
        elif kind in ('line','halfline'):
            lines.append((kind,res,pat))
        elif kind in ('unbounded_bad','dim2','dim3','toolong'):
            print("WARNING",kind,pat)
    if verbose:
        print(f"  kinds={dict(kinds)}, rows={len(rows)}, lines={len(lines)}, time={time.time()-t0:.1f}s")
        if rows:
            print("  B values:", dict(sorted(Counter(r[0] for r in rows).items())))
            print("  minB",min(r[0] for r in rows),"maxq",max(r[1][4] for r in rows),"maxxi",max(max(r[1][:4]) for r in rows))
        if lines:
            print("  lines sample:", lines[0][0], lines[0][1][0], lines[0][1][1], [PAIRS[p] for p,k in lines[0][2]], [k for p,k in lines[0][2]])
    return rows, lines, pats

if __name__=='__main__':
    alphas=[int(x) for x in sys.argv[1:]] or [10,9]
    for a in alphas:
        rows,lines,pats=run(a)
        json.dump(dict(alpha=a,rows=[(B,ints,list(pat)) for B,ints,pat in rows],lines_count=len(lines)), open(f'h4_T0_alpha{a}.json','w'))
