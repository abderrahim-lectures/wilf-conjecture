import sys,time
sys.path.insert(0,'.')
from random_basis import run
for m in range(61,121):
    bad=run(m,500,seed=m*101)
    if bad:
        print('STOP BAD',m); break
