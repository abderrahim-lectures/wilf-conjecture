import sys, itertools
from fractions import Fraction
from exact_fm import feasible_3d
from functools import lru_cache

def gen_ideals(D):
    res=[]
    def rec(i, prev_f, size, rows):
        if size==D:
            res.append(tuple(rows)); return
        if i>D+1: return
        minj = max(0,2-i)
        maxf = prev_f if i>=1 else D+1
        if maxf < minj-1: return
        for f in range(minj-1, maxf+1):
            cnt = max(0, f-minj+1)
            if size+cnt<=D:
                rec(i+1, f, size+cnt, rows+[f])
    rec(0, D, 0, [])
    out=set()
    for rows in res:
        cells=[]
        for i,f in enumerate(rows):
            minj=max(0,2-i)
            for j in range(minj,f+1):
                if i+j>=2: cells.append((i,j))
        if len(cells)==D: out.add(tuple(sorted(cells)))
    return sorted(out)

def ej_ineqs(assigned):
    # assigned list of (a,b,e)
    ineqs=[]
    for (a,b,e) in assigned:
        # expr >= e  => -a th - b ph + (a+b-1) r <= -e
        ineqs.append((-a,-b,a+b-1,-e,False))
        # expr < e+1
        ineqs.append((a,b,-(a+b-1),e+1,True))
    ineqs += [(-1,0,0,0,False),(0,-1,0,0,False),(0,0,-1,0,False),
              (1,0,0,1,True),(0,1,0,1,True),(0,0,1,1,True)]
    return ineqs

@lru_cache(maxsize=None)
def enumerate_cells(W):
    W=tuple(W)
    res=[]
    D=len(W)
    def dfs(idx, assigned):
        if idx==D:
            res.append(tuple(e for a,b,e in assigned))
            return
        a,b=W[idx]
        lo=-(a+b-1); hi=a+b-1
        for e in range(lo,hi+1):
            na=assigned+[(a,b,e)]
            if feasible_3d(ej_ineqs(na)):
                dfs(idx+1, na)
    dfs(0, [])
    return tuple(res)

def max_jk_2d(W,e,q):
    # max A j + B k, j,k>=1 integers, constraints 2<= a j+b k+e_w <= q
    D=len(W)
    A=sum(a for a,b in W); B=sum(b for a,b in W)
    # j range: if some a>0, a j <= q-e +? b k>=b so a j <= q-e-b; max j <= (q-e)/a
    jmax=q+2
    best=None; bestjk=None
    for j in range(1,jmax+1):
        # bounds on k from each constraint
        klo=1; khi=10**9
        ok=True
        for (a,b),ew in zip(W,e):
            # lower: a j + b k + ew >= 2
            # upper: a j + b k + ew <= q
            if b==0:
                if a*j+ew>q or a*j+ew<2: ok=False; break
            else:
                khi=min(khi,(q-ew-a*j)//b)
                # a j + b k + ew >=2 => k >= (2-ew-a*j)/b
                num=2-ew-a*j
                kl=max(1, (num + b -1)//b if num>0 else 1)
                klo=max(klo,kl)
        if not ok or klo>khi: continue
        # objective increasing in k if B>0; if B=0 any k
        k=khi if B>0 else klo
        val=A*j+B*k
        if best is None or val>best:
            best=val; bestjk=(j,k)
    return best,bestjk

def minE_cells(D,q):
    best=10**9; bd=None
    for W in gen_ideals(D):
        cells=enumerate_cells(W)
        for e in cells:
            val,jk=max_jk_2d(W,e,q)
            if val is None: continue
            E=D*q - val - sum(e)
            if E<best:
                best=E; bd=(W,e,jk,len(cells))
    return best,bd

if __name__=='__main__':
    D=int(sys.argv[1]); qmax=int(sys.argv[2])
    for W in gen_ideals(D):
        print('cells',len(enumerate_cells(W)),W, file=sys.stderr)
    for q in range(4,qmax+1):
        e,bd=minE_cells(D,q)
        print('q',q,'E',e,'W',bd[0] if bd else None,'e',bd[1] if bd else None,'jk',bd[2] if bd else None, flush=True)
