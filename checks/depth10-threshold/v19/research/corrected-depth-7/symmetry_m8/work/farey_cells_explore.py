import sys, os
from fractions import Fraction as F
sys.path.insert(0,'../../../research/corrected-depth-6/farey_m7/code')
import typewindow as TW
from h_farey import farey_sequence

for q in range(4,14):
    B=TW.bps(q); cells=TW.cells(q)
    print('q',q,'bps',len(B),'cells',len(cells))
    # image under alpha->1-alpha
    def img(c):
        lam,mu,op=c
        return (1-mu,1-lam,op)
    cs=set(cells)
    missing=[c for c in cells if img(c) not in cs]
    # orbits
    seen=set(); orbits=[]
    for c in cells:
        if c in seen: continue
        im=img(c)
        if im in cs and im not in seen:
            orb=[c] if im==c else [c,im]
        else: orb=[c]
        for x in orb: seen.add(x)
        orbits.append(orb)
    print('  missing images:',missing[:5], 'count', len(missing), 'orbits', len(orbits), 'fixed', sum(1 for o in orbits if len(o)==1))
    if q<=6:
        for c in cells: print('   ',c,'->',img(c), img(c) in cs)
