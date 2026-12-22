import itertools, sys, time, json
from fractions import Fraction
from collections import Counter

PAIRS = [(i,j) for i in range(4) for j in range(i,4)]
NPAIR=10; NV=5
# permutations of non-target vertices 1,2,3
PERMS=[(0,)+p for p in itertools.permutations([1,2,3])]
def pmap(perm):
    mp={}
    for idx,(i,j) in enumerate(PAIRS):
        a,b=perm[i],perm[j]
        if a>b: a,b=b,a
        mp[idx]=PAIRS.index((a,b))
    return mp
PMAPS=[pmap(p) for p in PERMS]

# pairs not containing 0: endpoints >=1
PSTAR_CHOICES=[idx for idx,(i,j) in enumerate(PAIRS) if i>=1 and j>=1]

def canon(pat):
    # pat = (pstar, kstar, tuple of (outerpair, k))
    pstar,kstar,outer=pat
    best=None
    for mp in PMAPS:
        np=mp[pstar]
        no=tuple(sorted((mp[q],k) for q,k in outer))
        tup=(np,kstar,no)
        if best is None or tup<best: best=tup
    return best

def canonical_patterns(alpha,kappas=(-1,0,1)):
    seen=set()
    for pstar in PSTAR_CHOICES:
        for kstar in kappas:
            rem=[q for q in range(NPAIR) if q!=pstar]
            for outer_idx in itertools.combinations(rem,alpha):
                for kouts in itertools.product(kappas,repeat=alpha):
                    outer=tuple(zip(outer_idx,kouts))
                    c=canon((pstar,kstar,outer))
                    if c not in seen: seen.add(c)
    return sorted(seen)

def rref(eqs,nv=NV):
    rows=len(eqs)
    M=[[Fraction(x) for x in c]+[Fraction(rhs)] for c,rhs in eqs]
    r=0; piv=[]
    for col in range(nv):
        p=None
        for rr in range(r,rows):
            if M[rr][col]!=0: p=rr; break
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        val=M[r][col]; M[r]=[x/val for x in M[r]]
        for rr in range(rows):
            if rr!=r and M[rr][col]!=0:
                f=M[rr][col]; Mr=M[r]
                M[rr]=[a-f*b for a,b in zip(M[rr],Mr)]
        piv.append(col); r+=1
        if r==rows: break
    for rr in range(rows):
        if all(M[rr][c]==0 for c in range(nv)) and M[rr][nv]!=0: return None
    free=[c for c in range(nv) if c not in piv]
    part=[Fraction(0)]*nv
    for idx,col in enumerate(piv): part[col]=M[idx][nv]
    basis=[]
    for f in free:
        vec=[Fraction(0)]*nv; vec[f]=Fraction(1)
        for idx,col in enumerate(piv): vec[col]=-M[idx][f]
        basis.append(vec)
    return part,basis

def ceil_f(x): return -((-x.numerator)//x.denominator)
def floor_f(x): return x.numerator//x.denominator

def analyze(part,basis,Bc_coeff,alpha,ineqs,forced_w):
    # B = 4*sum x - q*(1+alpha) ; Bc from part, directions
    Bc=4*sum(part[:4])-(1+alpha)*part[4]
    Bdirs=[4*sum(b[:4])-(1+alpha)*b[4] for b in basis]
    # inequalities: list (a list len5, const) meaning a·x + const >=0
    # add xi>=1, q>=4, and B<=0 => -B>=0
    allineq=[([1 if i==j else 0 for j in range(5)], -1) for i in range(4)]
    allineq.append(([0,0,0,0,1], -4))
    allineq+=ineqs
    if len(basis)==0:
        if all(v.denominator==1 for v in part):
            ints=[int(v) for v in part]
            ok=all(sum(a[i]*ints[i] for i in range(5))+c>=0 for a,c in allineq)
            if ok and Bc<=0:
                return ('rows',[(int(Bc),ints)])
        return ('rows',[])
    if len(basis)>1:
        return ('dim%d'%len(basis),None)
    b=basis[0]; Bd=Bdirs[0]
    # B<=0: -Bd*t - Bc >=0
    allineq2=allineq+[([-Bd*x for x in b], -Bc)]
    # also B<=0 separately might duplicate; include via Bc/Bd already? Better handle B as inequality directly:
    # remove B from allineq list built? we didn't add; add:
    lo=None; hi=None; feas=True
    # for each inequality a·(part+b t)+c >=0 => coef t + const >=0
    for a,c in allineq2:
        coef=sum(a[i]*b[i] for i in range(5))
        const=sum(a[i]*part[i] for i in range(5))+c
        if coef==0:
            if const<0: feas=False
        elif coef>0:
            bound=Fraction(-const,coef)
            if lo is None or bound>lo: lo=bound
        else:
            bound=Fraction(-const,coef)
            if hi is None or bound<hi: hi=bound
    if not feas: return ('rows',[])
    if lo is not None and hi is not None and lo>hi: return ('rows',[])
    if lo is None or hi is None:
        if Bd==0 and Bc<=0:
            return ('halfline',(part,basis,Bc))
        return ('unbounded',(part,basis,Bc,Bd,lo,hi))
    idx=None
    for c in [4,0,1,2,3]:
        if b[c]!=0: idx=c; break
    if idx is None: return ('rows',[])
    minx=4 if idx==4 else 1
    vlo=part[idx]+b[idx]*lo; vhi=part[idx]+b[idx]*hi
    if vlo>vhi: vlo,vhi=vhi,vlo
    if vlo<minx: vlo=Fraction(minx)
    xmin=max(minx,ceil_f(vlo)); xmax=floor_f(vhi)
    if xmax-xmin>200000: return ('toolong',(xmax-xmin))
    out=[]
    for xv in range(xmin,xmax+1):
        t=(Fraction(xv)-part[idx])/b[idx]
        if lo is not None and t<lo: continue
        if hi is not None and t>hi: continue
        vals=[part[i]+t*b[i] for i in range(5)]
        if all(v.denominator==1 for v in vals):
            ints=[int(v) for v in vals]
            ok=all(sum(a[i]*ints[i] for i in range(5))+c>=0 for a,c in allineq)
            if ok:
                Bv=Bc+Bd*t
                if Bv.denominator!=1: raise Exception('nonint B')
                if Bv<=0: out.append((int(Bv),ints))
    return ('rows',out)

def run(alpha,kappas=(-1,0,1),verbose=True):
    t0=time.time(); pats=canonical_patterns(alpha,kappas)
    if verbose: print(f"T1 alpha={alpha}: canonical patterns={len(pats)} ({time.time()-t0:.1f}s)")
    rows=[]; lines=[]; kinds=Counter(); bad=[]
    for pstar,kstar,outer in pats:
        eqs=[]
        # pstar: x_i+x_j-x0-q=kstar
        i,j=PAIRS[pstar]
        c=[0]*5; c[i]+=1; c[j]+=1; c[0]-=1; c[4]-=1
        eqs.append((c,kstar))
        for pi,k in outer:
            i,j=PAIRS[pi]
            c=[0]*5; c[i]+=1; c[j]+=1; c[4]-=1
            eqs.append((c,k))
        res=rref(eqs)
        if res is None: continue
        # strict parent inequalities: x_i - x0 -1 >=0, x_j-x0-1>=0
        i,j=PAIRS[pstar]
        ineqs=[]
        for idx in (i,j):
            a=[0]*5; a[idx]+=1; a[0]-=1
            ineqs.append((a,-1))
        # forced wrapped vertices from kappa=-1 pairs
        W=set()
        if kstar==-1: W.update([i,j])
        for pi,k in outer:
            if k==-1:
                W.update(PAIRS[pi])
        kind,data=analyze(res[0],res[1],None,alpha,ineqs,len(W))
        kinds[kind]+=1
        if kind=='rows':
            for B,ints in data:
                rows.append((B,ints,pstar,kstar,outer,len(W)))
        elif kind in ('halfline','unbounded','toolong'):
            lines.append((kind,res,pstar,kstar,outer,len(W)))
            if kind in ('unbounded','toolong'): bad.append((kind,pstar,kstar,outer,res[0],res[1]))
        elif kind.startswith('dim'):
            bad.append((kind,pstar,kstar,outer,res[0],res[1]))
    if verbose:
        print(f"  kinds={dict(kinds)} rows={len(rows)} lines={len(lines)} bad={len(bad)} time={time.time()-t0:.1f}s")
        if rows:
            print("  B dist",dict(sorted(Counter(r[0] for r in rows).items())))
            print("  maxq",max(r[1][4] for r in rows),"maxxi",max(max(r[1][:4]) for r in rows),"maxW",max(r[5] for r in rows))
            print("  min B+W",min(r[0]+r[5] for r in rows))
        for line in lines[:5]: print("  line",line[0],line[2],line[3],line[4],"W",line[5])
        for bd in bad[:5]: print("  BAD",bd[0],bd[1],bd[2],bd[3])
    return rows,lines,bad,pats

if __name__=='__main__':
    alphas=[int(x) for x in sys.argv[1:]] or [4]
    for a in alphas:
        rows,lines,bad,pats=run(a)
        json.dump(dict(alpha=a,rows=[(B,ints,pstar,kstar,list(outer),W) for B,ints,pstar,kstar,outer,W in rows],
                       lines_count=len(lines), bad_count=len(bad)), open(f'h4_T1_alpha{a}.json','w'))
