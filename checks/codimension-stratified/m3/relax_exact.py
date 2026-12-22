import sys, itertools
from fractions import Fraction
from exact_fm import feasible_3d

def gen_ideals(D):
    res=[]
    def rec(i, prev_f, size, rows):
        if size==D:
            res.append(tuple(rows)); return
        if i>D+1: return
        minj = max(0,2-i)
        maxf = prev_f if i>=1 else D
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

def check_W_jk(W,q,j,k,E):
    D=len(W)
    # bounds d_w
    los=[]; his=[]; Ms=[]
    for (a,b) in W:
        M=q-a*j-b*k
        Ms.append(M)
        lo=max(0, M-(a+b-1))
        hi=min(q-2, M+(a+b-1))
        if lo>hi: return False
        los.append(lo); his.append(hi)
    if sum(los)>E: return False
    # enumerate d vectors with sum <= E, lo<=d<=hi
    # order words maybe by width
    order=list(range(D))
    base=[0]*D
    def dfs(idx, rem):
        if idx==D:
            # build inequalities
            ineqs=[]
            for t,(a,b) in enumerate(W):
                M=Ms[t]; d=base[t]
                # expr >= M-d  -> -(a th+b ph-(a+b-1)r) <= -(M-d)
                ineqs.append((-a,-b,a+b-1,-(M-d),False))
                # expr < M-d+1 -> a th+b ph-(a+b-1)r < M-d+1
                ineqs.append((a,b,-(a+b-1),M-d+1,True))
            # cube 0<= th,ph,r <1
            ineqs += [(-1,0,0,0,False),(0,-1,0,0,False),(0,0,-1,0,False),
                      (1,0,0,1,True),(0,1,0,1,True),(0,0,1,1,True)]
            return feasible_3d(ineqs)
        t=order[idx]
        lo=los[t]; hi=min(his[t], rem)
        for d in range(lo,hi+1):
            base[t]=d
            if dfs(idx+1, rem-d): return True
        return False
    return dfs(0,E)

def minE_W(W,q):
    # lower bound on E from word level upper bounds
    best=None; bestjk=None
    # determine if alpha/beta used
    for j in range(1,q):
        for k in range(1,q):
            Ms=[q-a*j-b*k for a,b in W]
            los=[max(0, M-(a+b-1)) for (a,b),M in zip(W,Ms)]
            his=[min(q-2, M+(a+b-1)) for (a,b),M in zip(W,Ms)]
            if any(lo>hi for lo,hi in zip(los,his)): continue
            lb=sum(los)
            if best is not None and lb>=best: continue
            E=lb
            while best is None or E<best:
                if check_W_jk(W,q,j,k,E):
                    best=E; bestjk=(j,k); break
                E+=1
    return best,bestjk

def minE_all(D,q):
    best=10**9; bd=None
    for W in gen_ideals(D):
        e,jk=minE_W(W,q)
        if e is not None and e<best:
            best=e; bd=(W,jk)
    return best,bd

if __name__=='__main__':
    D=int(sys.argv[1]); qmax=int(sys.argv[2])
    print('ideals',len(gen_ideals(D)))
    for q in range(4,qmax+1):
        e,bd=minE_all(D,q)
        print('q',q,'E',e,'W',bd[0] if bd else None,'jk',bd[1] if bd else None, flush=True)
