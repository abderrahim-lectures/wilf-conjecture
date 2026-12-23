#!/usr/bin/env python3
import sys, os, json, pickle, time
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import load_residual as lr
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import kneser_filter as kf

cnt,hits,alive=lr.load_all()
byhit=Counter(i for i,r in alive)
bad=[]; badcalls=0
for i,h in enumerate(hits):
    if i not in byhit: continue
    lm=kf.hit_levels(h)
    w=kf.kneser_witness(h['m'],lm)
    if w:
        bad.append((i,h['m'],h['h'],h['alpha_q'],h['n'],dict(h['lam']),w,byhit[i]))
        badcalls+=byhit[i]
print('alive hits',len(byhit),'arith Kneser bad hits',len(bad),'bad calls',badcalls)
for x in bad[:20]: print(x)
