#!/usr/bin/env python3
"""Enumerate closed sets T subset [0,m-1] containing 0, |T|=k, closed under
addition below m; compute max number of unordered pairs (with repetition)
of positive elements with sum >= m (wrap pairs).  Exact integer DFS."""
import sys

def enum_closed(m,k,cap=None,verbose=False):
    # T sorted, 0 in T, positive elements < m, closed: a,b in T, a+b<m -> a+b in T
    best=-1; bestT=None; count=0
    T=[0]
    inT=set([0])
    # required set (sorted list) of elements that must still be added
    def wrap_pairs(T):
        pos=[t for t in T if t>0]
        c=0
        for i,a in enumerate(pos):
            for b in pos[i:]:
                if a+b>=m: c+=1
        return c
    def rec(last, req):
        nonlocal best,bestT,count
        if len(T)==k:
            if not req:
                count+=1
                w=wrap_pairs(T)
                if w>best:
                    best=w; bestT=list(T)
            return
        rem=k-len(T)
        if len(req)>rem: return
        # candidate next elements x: last < x < m
        # if req nonempty, cannot skip smallest req: x must be <= min(req)
        # we can pick any x in (last, min(req)] (or any x<m if req empty)
        # skip candidates that are already in T or whose addition makes impossible
        upper = req[0] if req else m-1
        # prune: if req and len(req)>rem etc done
        # optional elements can be at most up to m-1; if not choosing min(req), then choose x<min(req)
        start=last+1
        for x in range(start, upper+1):
            if x in inT: continue
            # adding x creates new required sums x+t (t in T) that are <m
            newreq=set(req)
            newreq.discard(x)
            ok=True
            for t in T:
                s=x+t
                if s<m and s!=x and s not in inT:
                    newreq.add(s)
            # also 2x
            s=2*x
            if s<m and s not in inT:
                newreq.add(s)
            # elements > x required; need total slots: |T|+1 + #newreq <= k
            if len(T)+1+len(newreq)>k: continue
            # all newreq must be > last (x) since sums x+t>x; good
            T.append(x); inT.add(x)
            rec(x, sorted(newreq))
            T.pop(); inT.remove(x)
    rec(0, [])
    return best,bestT,count

if __name__=='__main__':
    m=int(sys.argv[1]); k=int(sys.argv[2])
    print(enum_closed(m,k))
