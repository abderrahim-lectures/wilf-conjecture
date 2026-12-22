from typewindow import *
from explore_task4 import band_integral, Lp_fun
import re, time
# parse profmin.txt
recs={}
for line in open('profmin.txt'):
    m=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+)',line)
    if not m: continue
    q=int(m.group(1)); n=int(m.group(2)); p=tuple(map(int,m.group(3).split(',')))
    recs[(q,p)]=(int(m.group(4)),int(m.group(5)),int(m.group(6)))
print("records",len(recs))
bad=0; matches=0; t0=time.time()
rows=[]
for (q,p),(w0r,mm,rho) in recs.items():
    n=sum(p)
    if n<3: continue
    v,_=cellfree_value(p,q)
    If=band_integral(p,q)-n*Lp_fun(p)
    if v>w0r+1e-9:
        bad+=1
        if bad<20: print("VIOLATION",q,p,"LP",v,"actual",w0r,"m",mm)
    rows.append((q,n,p,w0r,v,float(If),mm,rho))
print("bad",bad,"elapsed",time.time()-t0)
# matches
matches=[r for r in rows if abs(r[4]-r[3])<1e-9]
print("exact LP matches:",len(matches),"of",len(rows))
for r in sorted(matches)[:60]:
    print("MATCH q=%d n=%d p=%s actual=%d LP=%s I=%s m=%d rho=%d"%(r[0],r[1],r[2],r[3],r[4],r[5],r[6],r[7]))
