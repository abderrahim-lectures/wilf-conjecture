"""Exact n=2 (|P cap L| = 2) evaluation for S = <m,x> U [c,inf)."""
from ns import NS

def mem_table(m, x, c, top):
    r = [False]*(top+1)
    r[0] = True
    for s in range(1, top+1):
        if s >= c:
            r[s] = True
        elif (s >= m and r[s-m]) or (s >= x and r[s-x]):
            r[s] = True
    return r

def build_n2(m, x, c):
    top = c + m + 2
    r = mem_table(m, x, c, top)
    if not r[c] or r[c-1]:
        return None
    # primitives: s in S, s>0, not a sum of two nonzero elements of S
    P = []
    Slist = [s for s in range(top+1) if r[s]]
    Sset = set(Slist)
    for s in Slist:
        if s == 0: continue
        if s >= c + m: break
        dec = False
        for a in Slist:
            if a == 0: continue
            if a >= s: break
            if (s - a) in Sset:
                dec = True; break
        if not dec:
            P.append(s)
    return NS(P, c)
