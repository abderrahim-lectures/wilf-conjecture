#!/usr/bin/env python3
"""Exact linear residue-injection search for small 3-var divsets (copied/adapted from verify_divset_residue.py)."""
def find_injection(X, n, m):
    """Return tuple a_1..a_n in Z/m injective on X, or None."""
    Xl=list(X)
    if n==1:
        for a in range(m):
            if len({(e[0]*a)%m for e in Xl})==len(Xl): return (a,)
        return None
    if n==2:
        for a in range(m):
            for b in range(m):
                if len({(e[0]*a+e[1]*b)%m for e in Xl})==len(Xl): return (a,b)
        return None
    if n==3:
        full=(1<<m)-1
        masks=[[0]*m for _ in range(m)]
        for d in range(m):
            for R in range(m):
                mk=0
                for c in range(m):
                    if (R+d*c)%m==0: mk|=1<<c
                masks[d][R]=mk
        diffs=[]
        L=len(Xl)
        for u in range(L):
            for v in range(u+1,L):
                diffs.append((Xl[u][0]-Xl[v][0], Xl[u][1]-Xl[v][1], Xl[u][2]-Xl[v][2]))
        for a in range(m):
            for b in range(m):
                bad=0; ok=True
                for d0,d1,d2 in diffs:
                    R=(d0*a+d1*b)%m
                    if d2==0:
                        if R==0: ok=False; break
                    else:
                        bad |= masks[d2%m][R]
                        if bad==full: ok=False; break
                if ok:
                    # find any c not in bad
                    for c in range(m):
                        if not (bad>>c)&1:
                            # verify injectivity exactly
                            if len({(e[0]*a+e[1]*b+e[2]*c)%m for e in Xl})==L:
                                return (a,b,c)
                            else:
                                raise AssertionError('mask bug')
        return None
    raise ValueError
