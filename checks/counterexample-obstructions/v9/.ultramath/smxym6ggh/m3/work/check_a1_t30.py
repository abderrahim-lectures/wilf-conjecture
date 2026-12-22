import sys, time
sys.dont_write_bytecode=True
sys.path.insert(0,'../../../.ultramath/smxym6ggh/m8')
from verify_t28_t29 import verify_k3df_A1
t0=time.time()
for t in [27,28,29,30]:
    print(t, verify_k3df_A1(t), 'time', time.time()-t0)
