#!/usr/bin/env python3
"""Collect and exactly verify generator sets realizing q=9 residual51 profile-cell pairs."""
import json,re,sys,math
from fractions import Fraction as F
sys.path.insert(0,'src')
from families import invariants

RES=json.load(open('/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/depth9-all-profiles/residual51.json'))
Q=9
def cell_of(rho,m,Q=9):
    g=math.gcd(rho,m); a,b=rho//g,m//g
    if b<=Q-1: return str(F(a,b)),False,str(F(a,b))
    lo=F(0); hi=F(1)
    for den in range(1,Q):
        num=(a*den)//b; f=F(num,den)
        if f<=F(a,b) and f>lo: lo=f
        num2=(a*den+b-1)//b; f2=F(num2,den)
        if f2>=F(a,b) and f2<hi: hi=f2
    return str(lo),True,str(hi)

want={}
for e in RES:
    p=tuple(e['p']); key=(p[0],p[1],str(F(e['lam'])),bool(e['op']))
    want[key]=e

ex={}
# p2=1 ansatz output
for line in open('data/residual_cells_p1.txt'):
    m=re.match(r'FOUND p=\((\d+),(\d+)\) cell=(\d+)/(\d+)([co]) .*gens=\[([^\]]+)\]',line.strip())
    if m:
        p1,p2=int(m.group(1)),int(m.group(2)); a,b=int(m.group(3)),int(m.group(4)); op=m.group(5)=='o'
        ex.setdefault((p1,p2,str(F(a,b)),op),[int(x) for x in m.group(6).split(',')])
# p2=2 ansatz output
for line in open('data/residual_cells_p2.txt'):
    m=re.match(r'FOUND p=\((\d+),2\) cell=(\d+)/(\d+)([co]) m=(\d+) rho=(\d+) j1=(\d+) j2=(\d+) k=(\d+)',line.strip())
    if m:
        p1=int(m.group(1)); a,b=int(m.group(2)),int(m.group(3)); op=m.group(4)=='o'
        mm=int(m.group(5)); j1=int(m.group(7)); j2=int(m.group(8)); k=int(m.group(9))
        gens=[mm]+[mm+u for u in range(1,k+1)]+[2*mm+j1,2*mm+j2]
        ex.setdefault((p1,2,str(F(a,b)),op),gens)
# search_21 output
for line in open('data/residual_21.txt'):
    m=re.match(r'FOUND p=\(2,1\) cell=(\d+)/(\d+)([co]) m=(\d+) rho=(\d+) i=(\d+) typ=(\d+) j=(\d+)',line.strip())
    if m:
        a,b=int(m.group(1)),int(m.group(2)); op=m.group(3)=='o'
        mm=int(m.group(4)); i=int(m.group(6)); typ=int(m.group(7)); j=int(m.group(8))
        gens=[mm,mm+i,(2*mm+j) if typ==0 else (mm+j)]
        ex.setdefault((2,1,str(F(a,b)),op),gens)
# general12 output (U={1..k} + one v)
for line in open('data/residual_more12.txt'):
    m=re.match(r'FOUND p=\((\d+),(\d+)\) cell=(\d+)/(\d+)([co]) .*gens=\[([^\]]+)\]',line.strip())
    if m:
        p1,p2=int(m.group(1)),int(m.group(2)); a,b=int(m.group(3)),int(m.group(4)); op=m.group(5)=='o'
        ex.setdefault((p1,p2,str(F(a,b)),op),[int(x) for x in m.group(6).split(',')])
# family B k=1 for (2,2) at open (0,1/8)
ex.setdefault((2,2,'0',True),[19,20,47,48])

verified={}; missing=[]
for key in want:
    if key not in ex: missing.append(key); continue
    gens=ex[key]; m=gens[0]
    inv=invariants(m,gens,Q)
    lam,op,mu=cell_of(inv['rho'],m)
    got=(inv['p'][0],inv['p'][1],lam,op)
    assert got==key, (key,gens,inv['p'],inv['rho'],lam,op)
    assert all(v==0 for v in inv['p'][2:])
    verified['|'.join(map(str,key))]=dict(gens=gens,m=m,rho=inv['rho'],n=inv['n'],W0=inv['W0'],
        B=inv['B'],G=inv['G'],profile=list(inv['p']),lam=lam,mu=mu,open=op)
out=dict(total_residual=len(want), verified=len(verified), missing=[list(x) for x in missing], witnesses=verified)
json.dump(out,open('data/residual51_witnesses.json','w'),indent=1)
print('residual cells:',len(want),'exactly verified witnesses:',len(verified),'missing:',len(missing))
for x in missing: print('  no witness found:',x)
