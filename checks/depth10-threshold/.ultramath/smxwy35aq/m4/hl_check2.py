import gzip,json,re
from fractions import Fraction as F
from explore_task4 import Lp_fun, band_integral
C={}
for q in [10,11,12]:
    for n in [3,4,5]:
        for line in gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','rt'):
            r=json.loads(line); p=tuple(r['p']); C[(q,p)]=F(r['lb'][0],r['lb'][1])
realized=set()
for line in open('profmin_m10_n5.txt'):
    mm=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+) kunz=([0-9a-f]+)',line)
    if mm: realized.add((int(mm.group(1)),tuple(map(int,mm.group(3).split(',')))))
for line in open('sl_m30_q1012.txt'):
    mm=re.match(r'SL q=(\d+) u=(\d+) b=(\d+) best=(\S+) m=(\d+) rho=(\d+) bs=([\d,]+) found=(\d+)',line)
    if mm and mm.group(4)!='NONE':
        q=int(mm.group(1));u=int(mm.group(2));b=int(mm.group(3));p=[0]*(q-1);p[0]=1;p[u-1]=b
        realized.add((q,tuple(p)))
hl=0;ok=0;bad=[];real=0;exactreal=0
for (q,p),ct in C.items():
    n=sum(p); Lp=Lp_fun(p)
    nz=[j for j in range(2,q) if p[j-1]>0]
    if nz and 2*(nz[0]-1)>=q:
        hl+=1; const=n*(n-1)*(q-1)-n*Lp
        if ct==const: ok+=1
        else: bad.append((q,p,ct,const))
        if (q,p) in realized: real+=1
        if ct==const and (q,p) in realized: exactreal+=1
print("high-level profiles:",hl,"C_T==const:",ok,"realized:",real,"sharp realized:",exactreal)
if bad: print(bad[:5])
