import sys,time
sys.path.insert(0,'.')
from random_basis import run
for m in range(20,61):
    bad=run(m,300,seed=m*17)
    if bad:
        print('STOP BAD',m); break
