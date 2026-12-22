import itertools, sys, time, json
from fractions import Fraction
from collections import Counter
from lp2d import feasible_2d, min_linear_2d

PAIRS=[(i,j) for i in range(4) for j in range(i,4)]
NPAIR=10; NV=5

# allowed kappa values per pair given wrap flags
def allowed_kappa(w,i,j):
    a,b=w[i],w[j]
    if a==0 and b==0: return (0,1)
    if a!=b: return (0,)
    return (-1,0)

P1CHOICES=[idx for idx,(i,j) in enumerate(PAIRS) if i!=0 and j!=0]
P2CHOICES=[idx for idx,(i,j) in enumerate(PAIRS) if i!=1 and j!=1]
PCHOICES=[(p,q) for p in P1CHOICES for q in P2CHOICES if p!=q]

def pair_map_perm(perm):
    mp={}
    for idx,(i,j) in enumerate(PAIRS):
        a,b=perm[i],perm[j]
        if a>b: a,b=b,a
        mp[idx]=PAIRS.index((a,b))
    return mp
# symmetry group: identity, swap23, swap01, swap01+swap23
SYMS=[]
for perm in [(0,1,2,3),(0,1,3,2),(1,0,2,3),(1,0,3,2)]:
    SYMS.append((perm,pair_map_perm(perm)))

def transform_pattern(w,p1,k1,p2,k2,outer,perm,mp):
    nw=tuple(w[perm.index(v)] for v in range(4)) # new w at vertex i = old w at perm[i]? careful
    # if relabel vertex old v -> perm[v] (new label), then new w[perm[v]]=old w[v]
    nw=[0]*4
    for v in range(4): nw[perm[v]]=w[v]
    swap_targets = (perm[0]==1)
    if not swap_targets:
        np1, np2 = mp[p1], mp[p2]
        nk1, nk2 = k1,k2
    else:
        np1, np2 = mp[p2], mp[p1]
        nk1, nk2 = k2,k1
    nouter=tuple(sorted((mp[p],k) for p,k in outer))
    return (tuple(nw),np1,nk1,np2,nk2,nouter)

def canon_pattern(pat):
    w,p1,k1,p2,k2,outer=pat
    best=None
    for perm,mp in SYMS:
        t=transform_pattern(w,p1,k1,p2,k2,outer,perm,mp)
        if best is None or t<best: best=t
    return best

def canonical_patterns(alpha):
    seen=set()
    for w in itertools.product([0,1],repeat=4):
        wcount=sum(w)
        for p1,p2 in PCHOICES:
            i1,j1=PAIRS[p1]; i2,j2=PAIRS[p2]
            a1=allowed_kappa(w,i1,j1); a2=allowed_kappa(w,i2,j2)
            for k1 in a1:
                for k2 in a2:
                    rem=[r for r in range(NPAIR) if r not in (p1,p2)]
                    for outer_idx in itertools.combinations(rem,alpha):
                        opts=[allowed_kappa(w,*PAIRS[r]) for r in outer_idx]
                        for kouts in itertools.product(*opts):
                            pat=(w,p1,k1,p2,k2,tuple(zip(outer_idx,kouts)))
                            c=canon_pattern(pat)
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

def analyze(part,basis,alpha,ineqs):
    Bc=3*sum(part[:4])-(2+alpha)*part[4]
    Bdirs=[3*sum(b[:4])-(2+alpha)*b[4] for b in basis]
    allineq=[([1 if i==j else 0 for j in range(5)],-1) for i in range(4)]
    allineq.append(([0,0,0,0,1],-4))
    allineq+=ineqs
    if len(basis)==0:
        if all(v.denominator==1 for v in part):
            ints=[int(v) for v in part]
            ok=all(sum(a[i]*ints[i] for i in range(5))+c>=0 for a,c in allineq)
            if ok and Bc<=0: return ('rows',[(int(Bc),ints)])
        return ('rows',[])
    if len(basis)==2:
        b1,b2=basis[0],basis[1]
        cons=[]
        # inequalities allineq + B<=0
        extra=allineq+[([-Bdirs[0]*b1[i]-Bdirs[1]*b2[i] for i in range(5)], -(Bc))]  # wrong form; handle below
        # Build linear constraints in t,s from each ineq (a,const): a·(part+b1 t+b2 s)+const>=0
        for a,const in allineq:
            ct=sum(a[i]*b1[i] for i in range(5))
            cs=sum(a[i]*b2[i] for i in range(5))
            cc=sum(a[i]*part[i] for i in range(5))+const
            cons.append((ct,cs,cc))
        # B=Bc+B1 t+B2 s <=0 => -B >=0
        cons.append((-Bdirs[0],-Bdirs[1],-Bc))
        if not feasible_2d(cons):
            return ('rows',[])
        return ('dim2', (part,basis,cons,Bc,Bdirs))
    if len(basis)>2: return ('dim%d'%len(basis),None)
    b=basis[0]; Bd=Bdirs[0]
    # add B<=0: -Bd*t-Bc>=0
    ineqs2=allineq+[([-Bd*b[i] for i in range(5)],-Bc)]
    lo=None; hi=None; feas=True
    for a,c in ineqs2:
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
        if Bd==0 and Bc<=0: return ('halfline',(part,basis,Bc))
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
            if all(sum(a[i]*ints[i] for i in range(5))+c>=0 for a,c in allineq):
                Bv=Bc+Bd*t
                if Bv.denominator!=1: raise Exception('nonint B')
                if Bv<=0: out.append((int(Bv),ints))
    return ('rows',out)

def run(alpha):
    t0=time.time(); pats=canonical_patterns(alpha)
    print(f"T2 alpha={alpha}: canonical patterns={len(pats)} ({time.time()-t0:.1f}s)",flush=True)
    rows=[]; lines=[]; kinds=Counter(); bad=[]
    for pat in pats:
        w,p1,k1,p2,k2,outer=pat
        i1,j1=PAIRS[p1]; i2,j2=PAIRS[p2]
        eqs=[]
        c=[0]*5; c[i1]+=1; c[j1]+=1; c[0]-=1; c[4]-=1; eqs.append((c,k1))
        c=[0]*5; c[i2]+=1; c[j2]+=1; c[1]-=1; c[4]-=1; eqs.append((c,k2))
        for pi,k in outer:
            i,j=PAIRS[pi]; c=[0]*5; c[i]+=1; c[j]+=1; c[4]-=1; eqs.append((c,k))
        res=rref(eqs)
        if res is None: continue
        ineqs=[]
        for (idx,targ) in [(i1,0),(j1,0),(i2,1),(j2,1)]:
            a=[0]*5; a[idx]+=1; a[targ]-=1; ineqs.append((a,-1))
        kind,data=analyze(res[0],res[1],alpha,ineqs)
        kinds[kind]+=1
        wcount=sum(w)
        if kind=='rows':
            for B,ints in data:
                rows.append((B,int(ints[0]+ints[1]),ints,p1,k1,p2,k2,outer,wcount,w))
        elif kind in ('halfline','unbounded','toolong','dim2','dim3','dim4'):
            lines.append((kind,res,p1,k1,p2,k2,outer,wcount,w))
            if kind not in ('halfline',): bad.append((kind,p1,k1,p2,k2,outer))
    print(f"  kinds={dict(kinds)} rows={len(rows)} lines={len(lines)} bad={len(bad)} time={time.time()-t0:.1f}s",flush=True)
    if rows:
        print("  B dist",dict(sorted(Counter(r[0] for r in rows).items())),flush=True)
        print("  min B+w",min(r[0]+r[8] for r in rows),"maxq",max(r[2][4] for r in rows),"maxxi",max(max(r[2][:4]) for r in rows),flush=True)
    for line in lines[:10]: print("  line",line[0],line[1][0],line[1][1],sum(line[8]),line[7],flush=True)
    for bd in bad[:5]: print("  BAD",bd,flush=True)
    return rows,lines,bad

if __name__=='__main__':
    alphas=[int(x) for x in sys.argv[1:]] or [2]
    for a in alphas:
        rows,lines,bad=run(a)
        json.dump(dict(alpha=a,rows=[(B,int(B+wc),ints,p1,k1,p2,k2,list(outer),wc,list(w)) for B,_,ints,p1,k1,p2,k2,outer,wc,w in rows],lines_count=len(lines),bad_count=len(bad)),open(f'h4_T2_alpha{a}.json','w'))
