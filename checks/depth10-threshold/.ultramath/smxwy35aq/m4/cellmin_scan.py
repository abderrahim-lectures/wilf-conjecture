from typewindow import *
from explore_task4 import profiles, Lp_fun, band_integral
import time, sys
q=int(sys.argv[1]); n=int(sys.argv[2])
rows=[]
t0=time.time()
for p in profiles(n,q):
    bc,bcell,vals=cell_min_value(p,q)
    If=band_integral(p,q)-n*Lp_fun(p)
    rows.append((bc,p,If,Lp_fun(p)))
rows.sort()
for r in rows[:25]:
    print(f"cellmin={r[0]:9.3f} I_full_nLp={str(r[2]):>12} Lp={r[3]:3d} p={r[1]}")
print("elapsed",time.time()-t0)
