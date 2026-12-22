from typewindow import *
from explore_task4 import band_integral, Lp_fun
import re, time
recs={}
for line in open('profmin.txt'):
    m=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+)',line)
    if not m: continue
    q=int(m.group(1)); n=int(m.group(2)); p=tuple(map(int,m.group(3).split(',')))
    recs[(q,p)]=(int(m.group(4)),int(m.group(5)),int(m.group(6)))
bycell={}
lt_ct=0; eq_ct=0; gt_ct=0
t0=time.time()
for (q,p),(w0r,flag,rho) in sorted(recs.items()):
    n=sum(p)
    if n<3: continue
    v,_=cellfree_value(p,q)
    If=float(band_integral(p,q)-n*Lp_fun(p))
    # compare
    if v < If-1e-7: lt_ct+=1
    elif v <= If+1e-7: eq_ct+=1
    else: gt_ct+=1
    By=Lp_fun(p)
    key=(q,n)
    d=bycell.setdefault(key,{'n':0,'min_actual':10**9,'min_C':None,'min_I':None,'sharpmatch':0,'gapC':0,'gapI':0,'maxgap':None})
    d['n']+=1
    d['min_actual']=min(d['min_actual'],w0r)
    d['min_C']=v if d['min_C'] is None else min(d['min_C'],v)
    d['min_I']=If if d['min_I'] is None else min(d['min_I'],If)
    if abs(v-w0r)<1e-9: d['sharpmatch']+=1
    gap=w0r-v
    if d['maxgap'] is None or gap>d['maxgap'][0]: d['maxgap']=(gap,p,w0r,v,If)
print("C_T vs I_full: C<I:",lt_ct,"C==I:",eq_ct,"C>I:",gt_ct)
for key in sorted(bycell):
    d=bycell[key]
    print(f"q={key[0]} n={key[1]} profiles={d['n']} min_actual(m<=9)={d['min_actual']} min_C={d['min_C']:.3f} min_I={d['min_I']:.3f} sharpmatches={d['sharpmatch']} maxgap={d['maxgap'][0]:.2f}")
print("elapsed",time.time()-t0)
