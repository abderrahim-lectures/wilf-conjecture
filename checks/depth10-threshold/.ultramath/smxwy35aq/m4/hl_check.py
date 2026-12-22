import gzip,json,re
from fractions import Fraction as F
from explore_task4 import band_integral,Lp_fun
C={}
for q in [10,11,12]:
    for n in [3,4,5]:
        for line in gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','rt'):
            r=json.loads(line); p=tuple(r['p']); C[(q,p)]=F(r['lb'][0],r['lb'][1])
eq=[]; hl=0; hl_ok=0; hl_bad=[]; hl_real=0
realized=set()
for line in open('profmin_m10_n5.txt'):
    mm=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+) kunz=([0-9a-f]+)',line)
    if mm: realized.add((int(mm.group(1)),tuple(map(int,mm.group(3).split(',')))))
for line in open('sl_m30_q1012.txt'):
    mm=re.match(r'SL q=(\d+) u=(\d+) b=(\d+) best=(\S+) m=(\d+) rho=(\d+) bs=([\d,]+) found=(\d+)',line)
    if mm and mm.group(4)!='NONE':
        q=int(mm.group(1));u=int(mm.group(2));b=int(mm.group(3));p=[0]*(q-1);p[0]=1;p[u-1]=b
        realized.add((q,tuple(p)))
for (q,p),ct in C.items():
    n=sum(p); Lp=Lp_fun(p); If=band_integral(p,q)-n*Lp
    if ct==If: eq.append((q,p,ct))
    nz=[j for j in range(1,q) if p[j-1]>0]
    if nz:
        J=nz[0]+1
        if J>=2 and 2*(J-1)>=q:
            hl+=1
            const=n*(n-1)*(q-1)-n*Lp
            if ct==const: hl_ok+=1
            else: hl_bad.append((q,p,ct,const))
            if (q,p) in realized: hl_real+=1
print("profiles with C_T==I:",len(eq))
for x in eq: print("  ",x)
print("high-level profiles:",hl,"C_T==const:",hl_ok,"realized:",hl_real)
if hl_bad: print("bad",hl_bad[:3])
print("realized in grid:",sum(1 for k in C if k in realized),"of",len(C))
