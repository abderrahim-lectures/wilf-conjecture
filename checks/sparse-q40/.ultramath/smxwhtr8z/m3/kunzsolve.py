from collections import Counter
from functools import lru_cache

def dp_single_big(q,m,rho,a,small):
    """Max number of decomposable residues for deficit multiset {a} U small
    assuming 'a' is the unique large part (and all decompositions use it).
    Returns (max_s, witness) or (None,None) if infeasible.
    Exact integer arithmetic."""
    if m%2: return None,None
    i=m//2
    rstar=m-1-rho
    if rstar==i: return None,None
    h=1+len(small); z=m-1-h
    if z<0: return None,None
    cnt=Counter(small); cnt[0]+=z
    if cnt[0]<1: return None,None
    cnt[0]-=1  # rstar fixed zero
    vals=sorted(cnt)
    # cycles x=1..m/2-1, pair (x, x+m/2)
    cycles=[]
    for x in range(1,m//2):
        y=x+m//2
        cycles.append((x,y))
    di = 1 if i>rstar else 0
    if a==q-1 and di==1:
        return None,None
    # fixed residue rstar might be x or y in a cycle
    from functools import lru_cache
    @lru_cache(None)
    def rec(idx, state):
        # state: tuple counts aligned with vals
        if idx==len(cycles):
            return (0, ())
        x,y=cycles[idx]
        res=(-1,None)
        dx = 1 if x>rstar else 0
        dy = 1 if y>rstar else 0
        def options(residue):
            if residue==rstar: return [None]
            return [v for v in vals if state[vals.index(v)]>0]
        for bx in options(x):
            if bx is None:
                st1=list(state)
            else:
                ix=vals.index(bx)
                if state[ix]<1: continue
                st1=list(state); st1[ix]-=1
            choices_y = [None] if y==rstar else [v for v in vals if st1[vals.index(v)]>0]
            for by in choices_y:
                if by is None:
                    st2=list(st1)
                else:
                    iy=vals.index(by)
                    if st1[iy]<1: continue
                    st2=list(st1); st2[iy]-=1
                bxv = 0 if bx is None else bx
                byv = 0 if by is None else by
                bx,by = bxv,byv
                # check inequalities; count equalities
                ok=True; contrib=0
                # directed x->y, eps=0, target y label by
                if bx>0:
                    eta=bx-by-(q-a)
                    rhs=0+dy-di-dx
                    if eta>rhs: ok=False
                    elif eta==rhs: contrib+=1
                # directed y->x, eps=1, target x label bx
                if ok and by>0:
                    eta=by-bx-(q-a)
                    rhs=1+dx-di-dy
                    if eta>rhs: ok=False
                    elif eta==rhs: contrib+=1
                if not ok: continue
                sub,w=rec(idx+1, tuple(st2))
                if sub>=0 and sub+contrib>res[0]:
                    res=(sub+contrib, ((x,bx,y,by),)+w)
        return res
    val,w=rec(0, tuple(cnt[v] for v in vals))
    if val<0: return None,None
    return val,w

_cache={}
def best_over_rho(q,m,a,small):
    key=(q-a,m,tuple(sorted(small)))
    if key in _cache: return _cache[key]
    best=None; bw=None; brho=None
    for rho in range(0,m-1):
        v,w=dp_single_big(q,m,rho,a,small)
        if v is not None and (best is None or v>best):
            best=v; bw=w; brho=rho
    _cache[key]=(best,bw,brho)
    return best,bw,brho

if __name__=='__main__':
    import sys
    # canonical q=26 m=20 partition (24,3,3,3,2,2,2,2,2,1,1,1,1,1)
    q,m=26,20
    small=[3,3,3,2,2,2,2,2,1,1,1,1,1]
    print('canonical (q=26,m=20):', best_over_rho(q,m,q-2,small))
    q,m=26,21
    small=[3,3,3,3,2,2,2,2,2,1,1,1,1,1]
    print('canonical (q=26,m=21):', best_over_rho(q,m,q-2,small))
