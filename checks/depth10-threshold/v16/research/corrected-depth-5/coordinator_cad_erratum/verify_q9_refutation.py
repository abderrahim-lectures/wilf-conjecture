#!/usr/bin/env python3
"""Coordinator independent check of the q=9 CAD-query soundness refutation.
Finds interior points of the stratum with alpha<1/183 and C=-15, while the old
saved log reports c(1/183)=-9. Exact int/Fraction only."""
import os, sys, re
from fractions import Fraction as F
from math import gcd
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))
sys.path.insert(0, os.path.join(ROOT,'research/corrected-depth-5/audit_m5_support_q9/scripts'))
import cad_support_exact as CAD
setup,_,_=CAD.make_cad(9,F(1,3)); S=setup(0); Q=9
cands=[(it[0],it[1],it[0]+it[1],it[0]+it[1]) for it in S['cand'] if it[0]+it[1]>=1]
def calc(alpha,x,y):
    M=1
    for z in (alpha.denominator,x.denominator,y.denominator): M=M*z//gcd(M,z)
    A=alpha.numerator*(M//alpha.denominator); X=x.numerator*(M//x.denominator); Y=y.numerator*(M//y.denominator)
    best={0:(0,0)}
    for c1,c2,r,lc in cands:
        lev=(lc*M+c1*X+c2*Y+A)//M
        if lev<=Q:
            res=(c1*X+c2*Y)%M; cur=best.get(res)
            if cur is None or (lev,r)<cur: best[res]=(lev,r)
    eta=[0]*(Q+1)
    for res,(lev,sz) in best.items():
        if res!=0 and sz>=2 and 2<=lev<=Q: eta[lev]+=1
    C=48+sum((3*(Q-j)-Q)*eta[j] for j in range(2,Q+1))
    return eta,C
# point on the stratum alpha=1-4x inside the q=9 cell with vertices
# (1/4,1/4),(5/21,46/189),(5/21,5/21), interpolated towards (61/252,79/324)
for alpha in (F(1,1000), F(1,5000)):
    x=(1-alpha)/4
    vx,vy=F(1,4),F(1,4); sx,sy=F(61,252),F(79,324)
    t=(x-vx)/(sx-vx); y=vy+t*(sy-vy)
    eta,C=calc(alpha,x,y)
    assert eta==[0,0,3,4,0,5,6,7,8,9] and C==-15, (alpha,x,y,eta,C)
    print('point alpha=%s x=%s y=%s: eta=%s C=%d<1/183*183=%s' % (alpha,x,y,eta,C,alpha<F(1,183)))
# old saved q9 log reports c(1/183) = -9
txt=open(os.path.join(ROOT,'research/corrected-depth-5/audit_m5_support_q9/logs/cad_q9_p0.log')).read()
assert "('1/183', -9)" in txt, 'old q9 saved query not found'
print('old saved q9 log has c(1/183)=-9; exact interior witness gives C=-15 below 1/183 => refuted')
