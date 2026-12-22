#!/usr/bin/env python3
"""Split a signature file by primitive-choice weight into balanced bins.
Usage: partition_sigs.py q infile outprefix nbins [--drop-m M]
If --drop-m M is given, rows with multiplicity M are written to
<outprefix>_mM.txt and the rest are partitioned."""
from math import comb
import sys
q=int(sys.argv[1]); infile=sys.argv[2]; prefix=sys.argv[3]; nbins=int(sys.argv[4])
dropm=None
if len(sys.argv)>=7 and sys.argv[5]=='--drop-m': dropm=int(sys.argv[6])
def choices(line):
    v=list(map(int,line.split()))
    a=v[1:q]; p=v[q:2*q-2]; pq=v[2*q+2]; m=v[2*q+3]; rho=v[2*q+5]
    rstar=m-1-rho; rem=m-1
    if a[0]>rstar: return 0,m
    w=comb(rstar,a[0]); rem-=a[0]
    for pi in p+[pq]:
        if pi>rem: return 0,m
        w*=comb(rem,pi); rem-=pi
    return w,m
items=[]; dropped=[]
for line in open(infile):
    if not line.strip(): continue
    w,m=choices(line)
    if dropm is not None and m==dropm: dropped.append(line.strip())
    else: items.append((w,line.strip()))
if dropped:
    open(f'{prefix}_m{dropm}.txt','w').write('\n'.join(dropped)+'\n')
items.sort(reverse=True)
bins=[[0,[]] for _ in range(nbins)]
for w,l in items:
    j=min(range(nbins), key=lambda k: bins[k][0])
    bins[j][0]+=w; bins[j][1].append(l)
for j,(w,lst) in enumerate(bins):
    open(f'{prefix}{j}.txt','w').write('\n'.join(lst)+'\n')
    print(f"bin {j}: choices={w} rows={len(lst)} -> {prefix}{j}.txt")
if dropped: print(f"dropped m={dropm}: rows={len(dropped)}")
