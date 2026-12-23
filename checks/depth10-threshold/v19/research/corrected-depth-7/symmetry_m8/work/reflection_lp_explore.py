import sys, os, json
from fractions import Fraction as F
sys.path.insert(0,'../../../research/corrected-depth-6/farey_m7/code')
import typewindow as TW

open66=json.load(open('../../../research/corrected-depth-6/farey_m1/work/remaining_after_m1.json'))
def img(c):
    lam,mu,op=c
    return (1-mu,1-lam,op)

for rec in open66[:6]:
    q=rec['q']; p=tuple(rec['p'])
    cache=TW.profile_cache(p,q)
    cells=TW.cells(q); cs=set(cells)
    mism=0; tot=0; ex=None
    vals={}
    for c in cells:
        if c==(F(0),F(0),False): continue
        m=TW.model(p,q,*c,cache=cache)
        v,_=TW.solve_float(m)
        vals[c]=v
    for c in cells:
        ic=img(c)
        if ic in cs and c in vals and ic in vals:
            tot+=1
            if abs(vals[c]-vals[ic])>1e-6:
                mism+=1
                if ex is None: ex=(c,vals[c],ic,vals[ic])
    print('q',q,'p',p,'pairs',tot,'mismatch',mism,'ex',ex)
