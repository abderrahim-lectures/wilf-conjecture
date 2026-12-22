#!/usr/bin/env python3
import os
HERE=os.path.dirname(os.path.abspath(__file__))
D={}
for m in range(1,6):
    for line in open(os.path.join(HERE,f'd3_m{m}_60.txt')):
        mm,L,v=map(int,line.split()); D[(mm,L)]=v
cnt=0
for line in open(os.path.join(HERE,'d3_recomputed.txt')):
    m,L,v=map(int,line.split())
    assert D[(m,L)]==v,(m,L,v,D[(m,L)])
    cnt+=1
print(f"D3 BRUTE-FORCE RECOMPUTATION MATCHES SAVED TABLES ON {cnt} (m,L) ENTRIES")
