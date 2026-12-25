import sys
from collections import Counter, defaultdict
from pathlib import Path
REPO=Path('../../..').resolve()
sys.path.insert(0,str(REPO/'research/etame-rit-n3'))
import ritlib as R
def shape2d(part): return frozenset((i,j,0) for i,h in enumerate(part) for j in range(h))
def inv(p):
    X=shape2d(p); vm=R.vm_net_certificate(X)[0]; m=len(X); D=m-3
    return m,D,vm,3*vm-2*D
# Family I: (a,b,c) area<=60
print('Family I sample formulas (a,b,c)->(m,vm,margin)')
badI=[]
for a in range(1,61):
  for b in range(1,a+1):
    for c in range(1,b+1):
      if a+b+c>60: continue
      m,D,vm,marg=inv((a,b,c))
      if marg<0: badI.append((a,b,c,m,vm,marg))
print('Family I area<=60 count, bad',len(badI), badI[:10])
# print some tables
for b,c in [(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,2),(4,3)]:
    row=[]
    for a in range(b, min(20, 61-b-c)+1):
        m,D,vm,marg=inv((a,b,c)); row.append((a,m,vm,marg))
    print('b,c',b,c,row)

print('\nFamily II: (a,2^p,1^q)')
badII=[]
for a in range(2,61):
  for p in range(0,30):
    for q in range(0,62):
      area=a+2*p+q
      if area>60: break
      # partition (a, 2,...2 p times, 1..1 q times), ensure a>=2; if p=0 q? a>=1 okay
      part=(a,)+(2,)*p+(1,)*q
      m,D,vm,marg=inv(part)
      if marg<0: badII.append((a,p,q,part,m,vm,marg))
print('Family II area<=60 bad',len(badII), badII[:10])
for p,q in [(0,0),(1,0),(0,1),(1,1),(2,0),(2,1),(3,2),(5,3)]:
    row=[]
    for a in range(2, 21):
        if a+2*p+q>60: break
        part=(a,)+(2,)*p+(1,)*q
        m,D,vm,marg=inv(part); row.append((a,m,vm,marg))
    print('p,q',p,q,row)
