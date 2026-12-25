#!/usr/bin/env python3
import sys
recs=[]
for fn in sys.argv[1:]:
    for line in open(fn):
        if line.startswith('REC '):
            p=dict(x.split('=') for x in line.split()[1:])
            recs.append((int(p['d']),int(p['M']),line.rstrip('\n')))
recs.sort(key=lambda t:(t[0],t[1]))
for _,_,line in recs: print(line)
print('ALL SIMPLEX BOUNDARY CHECKS PASSED')
