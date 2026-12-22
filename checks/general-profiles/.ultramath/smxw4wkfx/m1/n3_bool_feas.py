from fractions import Fraction
from math import comb
def B(n,r): return comb(n+r-2,r)
def phi(q,n): return n*n-comb(n+q-2,q-1)
def iter_paths(q):
    inf=q+1
    def rec(r,start,cur):
        if r==q+1:
            yield tuple(cur); return
        mx=min(r,q-r+1)
        for a in range(start,mx+1):
            yield from rec(r+1,a,cur+[a])
        yield from rec(r+1,inf,cur+[inf])
    yield from rec(2,1,[])
def beta_of(q,n,path):
    beta={}
    for r in range(2,q+1):
        a=path[r-2]
        if a<=q-r+1:
            j=r+a-1
            beta[(j,r)]=B(n,r)
    return beta
def Hbool(q,n,beta):
    val=n*(n-1)*(q-1)-phi(q,n)
    for (j,r),v in beta.items(): val+=(n*(q-j)-q)*v
    return val
def path_active(path,q):
    return [(r,path[r-2]-1) for r in range(2,q+1) if path[r-2]<=q-r+1]
def feasible_width(act):
    # max over s∈[0,1) of width U-L where L=max(0,(k-s)/r), U=min(1-s,(k+1-s)/r)
    # sample exact breakpoints intersections; also width concave piecewise linear; compute max at breakpoints
    cands={Fraction(0)}
    for r,k in act:
        # lines lower (k-s)/r, upper (k+1-s)/r, and 1-s
        pass
    lines_lo=[(Fraction(0),Fraction(0))] # a*s+b? use (k-s)/r = -s/r + k/r
    lines_hi=[]
    # represent line as (A,B): value=A*s+B
    lo=[(Fraction(0),Fraction(0))]
    hi=[(Fraction(-1),Fraction(1))]
    for r,k in act:
        lo.append((Fraction(-1,r),Fraction(k,r)))
        hi.append((Fraction(-1,r),Fraction(k+1,r)))
    # breakpoints intersections within [0,1)
    lines=lo+hi
    for i in range(len(lines)):
        for j in range(i+1,len(lines)):
            A1,B1=lines[i]; A2,B2=lines[j]
            if A1!=A2:
                s=(B2-B1)/(A1-A2)
                if 0<=s<1: cands.add(s)
    cands.add(Fraction(0))
    best=Fraction(-1); bs=None
    for s in cands:
        L=max(A*s+B for A,B in lo)
        U=min(A*s+B for A,B in hi)
        if U-L>best: best=U-L; bs=s
    return best,bs
for q in range(8,19):
    paths=list(iter_paths(q))
    neg=0; feas=[]
    for p in paths:
        beta=beta_of(q,3,p)
        h=Hbool(q,3,beta)
        if h<0:
            neg+=1
            act=path_active(p,q)
            w,s=feasible_width(act)
            if w>0: feas.append((h,w,s,p))
    print('q',q,'paths',len(paths),'negH',neg,'feasibleW>0',len(feas))
    if feas:
        feas.sort()
        print('  minH feas',feas[0][0],'width',feas[0][1],'s',feas[0][2],'path',feas[0][3])
        print('  maxwidth feas',max(feas,key=lambda z:z[1]))
