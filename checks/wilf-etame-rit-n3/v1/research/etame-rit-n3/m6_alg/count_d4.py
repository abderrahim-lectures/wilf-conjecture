import sys,time
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets
t=time.time(); ds=all_divsets(3,4); print(len(ds), time.time()-t)
