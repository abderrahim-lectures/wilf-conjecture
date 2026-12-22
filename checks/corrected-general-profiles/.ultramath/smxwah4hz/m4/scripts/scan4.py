import json, time
from fractions import Fraction as F
from collections import Counter
from model4 import build4
from test4 import solve_lp

bad=json.load(open('../../../smxw5r45s/m1/certs/q9_scan_conflict.json'))['bad']
t0=time.time(); rem=[]; closed=0
for bi,b in enumerate(bad):
    p=tuple(b['p']); lam=F(b['lam']); mu=F(b['mu']); op=bool(b['op'])
    m=build4(p,lam,mu,op)
    v=solve_lp(m)
    if v is None: v=-1e9
    if v<=-1+1e-9:
        rem.append((p,str(lam),str(mu),int(op),v))
    else: closed+=1
print('closed',closed,'remaining',len(rem),'time %.1f'%(time.time()-t0))
c=Counter(x[0] for x in rem)
for k,v in sorted(c.items(), key=lambda kv:(sum(kv[0]),kv[0])): print(k,v)
json.dump(rem, open('rem_model4.json','w'))
