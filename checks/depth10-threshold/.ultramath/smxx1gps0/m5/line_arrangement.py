#!/usr/bin/env python3
"""Exact enumeration of cells of the (mu,alpha) line-chamber arrangement.

Domain: alpha in [0,1), beta = mu+alpha-2 in [0,1), i.e. polygon
vertices (2,0),(3,0),(2,1),(1,1).  Lines: mu*r + alpha = k (r=2..q, k integer).
For each open 2D cell, sample a point and evaluate the generic chamber
objective for profile p=(1,n-1,0^{q-3}):
   j(r)=floor(mu*r+alpha), r=2..q; include if j(r)<=q;
   obj=n(n-1)(q-2)+sum_r (n(q-j(r))-q)*C(n+r-2,r).
All arithmetic exact (Fraction).
"""
from fractions import Fraction as F
from math import comb
import sys

# Polygon boundary lines in (x=mu,y=alpha): A x + B y = C
# edges: alpha=0; alpha=1; mu+alpha=2; mu+alpha=3
BOUND = [(F(0),F(1),F(0)), (F(0),F(1),F(1)), (F(1),F(1),F(2)), (F(1),F(1),F(3))]

def inside(x,y):
    return 0 <= y <= 1 and 2 <= x+y <= 3

def line_intersect(l1,l2):
    A1,B1,C1=l1; A2,B2,C2=l2
    det=A1*B2-A2*B1
    if det==0: return None
    return ((C1*B2-C2*B1)/det, (A1*C2-A2*C1)/det)

def segment_on_line(line, all_lines):
    """Parameterize line and return sorted intersection points with polygon and other lines,
       plus sample points on open segments (and at points slightly perturbed)."""
    A,B,C=line
    # direction vector (B,-A) (rational)
    # collect points on line inside polygon from intersections with boundary lines
    pts=[]
    for l2 in BOUND:
        p=line_intersect(line,l2)
        if p is not None and inside(*p):
            pts.append(p)
    # intersections with all lines inside polygon
    for l2 in all_lines:
        p=line_intersect(line,l2)
        if p is not None and inside(*p):
            pts.append(p)
    # unique
    pts=sorted(set(pts))
    samples=[]
    # midpoints of consecutive distinct points
    uniq=[]
    for p in pts:
        if not uniq or p!=uniq[-1]: uniq.append(p)
    for i in range(len(uniq)-1):
        p=uniq[i]; q=uniq[i+1]
        mid=((p[0]+q[0])/2, (p[1]+q[1])/2)
        # perturb normal +-delta
        # direction normal (A,B)
        # slack against every other line: |A2 x+B2 y-C2|; change = delta*(A2 A+B2 B)
        delta=None
        for l2 in BOUND+all_lines:
            A2,B2,C2=l2
            dot=A2*A+B2*B
            if dot==0: continue
            slack=abs(A2*mid[0]+B2*mid[1]-C2)
            cand=slack/abs(dot)/4  # safety factor
            if cand>0 and (delta is None or cand<delta): delta=cand
        if delta is None: delta=F(1,100)
        delta=min(delta,F(1,10))
        for sgn in (1,-1):
            s=(mid[0]+sgn*delta*A, mid[1]+sgn*delta*B)
            if inside(*s):
                samples.append(s)
    # also points themselves (limit cells) - included if inside interior-ish
    for p in uniq:
        samples.append(p)
    return samples

def floor_vec(q,x,y):
    return tuple((x*r+y).numerator//(x*r+y).denominator for r in range(2,q+1))

def obj_from_vec(q,n,vec):
    C0=n*(n-1)*(q-2); obj=C0
    for idx,j in enumerate(vec):
        r=idx+2
        if j<=q:
            obj+=(n*(q-j)-q)*comb(n+r-2,r)
    return obj

def enumerate_cells(q):
    lines=[]
    for r in range(2,q+1):
        # k range in domain: x r + y with x in[1,3],y in[0,1] -> k from r to 3r+1
        for k in range(r, 3*r+2):
            lines.append((F(r),F(1),F(k)))
    samples=set()
    for line in lines:
        for s in segment_on_line(line, lines):
            # round point to exact Fraction already
            samples.add(s)
    # also polygon vertices and perturb? vertices included via lines (many lines through?)
    vecs=set()
    for x,y in samples:
        if 0 <= y < 1 and 2 <= x+y < 3:  # interior allowed; allow boundary beta=0? x+y=2 allowed
            vecs.add(floor_vec(q,x,y))
        # include also y=1,x+y=3 limits? beta=1 invalid, skip
    return vecs

def best_line(q,n,vecs=None):
    if vecs is None: vecs=enumerate_cells(q)
    best=None; bv=None
    for v in vecs:
        o=obj_from_vec(q,n,v)
        if best is None or o<best:
            best=o; bv=v
    return best,bv,len(vecs)

if __name__=="__main__":
    for q in range(10,15):
        vecs=enumerate_cells(q)
        row=[]
        for n in range(2,min(q+3,12)):
            b,bv,nv=best_line(q,n,vecs)
            row.append(f"n{n}:{b}")
        print("q",q,"cells_floorvecs",len(vecs)," ".join(row))
