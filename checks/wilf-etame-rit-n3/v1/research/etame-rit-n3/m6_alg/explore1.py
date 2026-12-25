import sys, time
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
sys.path.insert(0,'../../../research/etame-matching')
from lib import all_divsets, graph_from_divset, vm_integral_from_graph
from verify_divset_residue import has_injection, vm_dp

t=time.time()
for n,D in [(2,6),(3,3)]:
    ds=all_divsets(n,D)
    print(n,D,len(ds), 'time',time.time()-t)
