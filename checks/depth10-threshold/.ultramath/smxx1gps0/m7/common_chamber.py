#!/usr/bin/env python3
"""Exact enumeration of the two-variable common-level chamber model."""
from fractions import Fraction as F
from math import comb

def Fval(q,b,x,y):
    n=b+1
    tot=n*b*(q-2)
    for r in range(2,q):
        j=r+1+((r-1)*x+r*y).numerator//((r-1)*x+r*y).denominator
        if j<=q:
            tot += comb(b+r-1,r)*(n*(q-j)-q)
    return tot

def lines(q):
    # coefficients A x + B y = C, A=r-1, B=r, C=k
    L=[]
    for r in range(2,q):
        for k in range(0,2*r):
            L.append((r-1,r,k))
    return L

def solve2(l1,l2):
    A1,B1,C1=l1; A2,B2,C2=l2
    det=A1*B2-A2*B1
    if det==0: return None
    x=F(C1*B2-C2*B1,det); y=F(A1*C2-A2*C1,det)
    return x,y

def enum_cells(q):
    # collect sample points: vertices, edge midpoints, 2D cell samples by vertical slabs
    L=lines(q)
    verts=set()
    # include square vertices
    for x in (F(0),F(1)):
        for y in (F(0),F(1)): verts.add((x,y))
    n=len(L)
    for i in range(n):
        for j in range(i+1,n):
            p=solve2(L[i],L[j])
            if p and 0<=p[0]<=1 and 0<=p[1]<=1:
                verts.add(p)
    # x-coordinates of vertices plus 0,1
    xs=sorted(set([p[0] for p in verts]+[F(0),F(1)]))
    samples=set(verts)
    # vertical slab midpoints
    for i in range(len(xs)-1):
        x0=(xs[i]+xs[i+1])/2
        ys=[F(0),F(1)]
        for A,B,C in L:
            # y=(C-A x0)/B if 0<=y<=1
            yy=(F(C)-A*x0)/B
            if 0<=yy<=1: ys.append(yy)
        ys=sorted(set(ys))
        for j in range(len(ys)-1):
            y0=(ys[j]+ys[j+1])/2
            if 0<=x0<=1 and 0<=y0<=1: samples.add((x0,y0))
        for yy in ys:
            samples.add((x0,yy))
    # edge midpoints on each line segment inside square
    for A,B,C in L:
        pts=[]
        # intersections with square boundary
        for x in (F(0),F(1)):
            yy=(F(C)-A*x)/B
            if 0<=yy<=1: pts.append((x,yy))
        for y in (F(0),F(1)):
            xx=(F(C)-B*y)/A if A else None
            if xx is not None and 0<=xx<=1: pts.append((xx,y))
        pts=sorted(set(pts))
        for i in range(len(pts)):
            samples.add(pts[i])
            if i+1<len(pts):
                samples.add(((pts[i][0]+pts[i+1][0])/2,(pts[i][1]+pts[i+1][1])/2))
    return samples

def min_common(q,b):
    samples=enum_cells(q)
    best=None; bestpts=[]
    for (x,y) in samples:
        v=Fval(q,b,x,y)
        if best is None or v<best:
            best=v; bestpts=[(x,y)]
        elif v==best:
            bestpts.append((x,y))
    return best,bestpts,len(samples)

if __name__=='__main__':
    for q in [10,11,12]:
        for b in range(1,7):
            val,pts,ns=min_common(q,b)
            # pick a 'nice' interior point maybe max x+y? print first few
            ex=pts[0]
            print(q,b,val,'#samples',ns,'ex',ex)
