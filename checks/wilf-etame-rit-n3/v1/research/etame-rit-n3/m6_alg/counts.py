import sys,time
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets
for D in range(0,6):
    t=time.time(); ds=all_divsets(3,D); print(D,len(ds),round(time.time()-t,2))
