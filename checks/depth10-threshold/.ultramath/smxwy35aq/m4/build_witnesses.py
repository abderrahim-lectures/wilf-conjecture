import gzip,json,re,sys
from fractions import Fraction as F
from inv_exact import invariants_from_kunz, invariants_from_gens

C={}
for q in [10,11,12]:
    for n in [2,3,4,5]:
        for line in gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','rt'):
            r=json.loads(line); C[(r['q'],tuple(r['p']))]=F(r['lb'][0],r['lb'][1])

best={}  # (q,p) -> dict(w0r,m,rho,kind,data)
def add(q,p,w0r,rec):
    key=(q,p)
    if key not in best or w0r<best[key]['w0r']:
        best[key]=dict(q=q,p=p,w0r=w0r,**rec)

# 1. enumeration m<=10 profiles
for line in open('profmin_m10_n5.txt'):
    mm=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+) kunz=([0-9a-f]+)',line)
    if not mm: continue
    q=int(mm.group(1)); n=int(mm.group(2)); p=tuple(map(int,mm.group(3).split(',')))
    w0r=int(mm.group(4)); m=int(mm.group(5)); rho=int(mm.group(6)); enc=int(mm.group(7),16)
    x=[0]*m
    for r in range(1,min(m,16)):
        x[r]=(enc>>(4*(r-1)))&0xF
    z=invariants_from_kunz(m,x)
    assert z['q']==q and z['p']==p and z['W0r']==w0r and z['rho']==rho, (q,p,m,rho,z)
    add(q,p,w0r,dict(m=m,rho=rho,kind='kunz',x=x[1:]))

# 2. single-level search sl files
for fn in ['sl_m30_q1012.txt','sl_m20_b4.txt','sl_m16_q10.txt','sl_m80_b1.txt']:
    try: txt=open(fn).read()
    except FileNotFoundError: continue
    for line in txt.splitlines():
        mm=re.match(r'SL q=(\d+) u=(\d+) b=(\d+) best=(\S+) m=(\d+) rho=(\d+) bs=([\d,]+) found=(\d+)',line)
        if not mm or mm.group(4)=='NONE': continue
        q=int(mm.group(1)); u=int(mm.group(2)); b=int(mm.group(3)); w0r=int(mm.group(4))
        m=int(mm.group(5)); rho=int(mm.group(6)); bs=[int(x) for x in mm.group(7).strip(',').split(',')]
        p=[0]*(q-1); p[0]=1; p[u-1]=b; p=tuple(p)
        c=q*m-rho
        z=invariants_from_gens([m]+bs,c)
        assert z['q']==q and z['p']==p and z['W0r']==w0r and z['rho']==rho, (fn,q,p,m,rho,bs,z)
        add(q,p,w0r,dict(m=m,rho=rho,kind='gens',gens=[m]+bs,c=c))

# 3. point search results
ptxt=open('point_search_results.txt').read().splitlines()
for i in range(0,len(ptxt),2):
    a=ptxt[i].split(); q=int(a[1]); u=int(a[2]); b=int(a[3]); grp=(q,u,b)
    line=ptxt[i+1]; mm=re.match(r'BEST (-?\d+) m=(\d+) rho=(\d+) pq=(\d+) bs=([\d,]+)',line)
    if not mm: continue
    w0r=int(mm.group(1)); m=int(mm.group(2)); rho=int(mm.group(3)); bs=[int(x) for x in mm.group(5).strip(',').split(',')]
    p=[0]*(q-1); p[0]=1; p[u-1]=b; p=tuple(p)
    c=q*m-rho
    z=invariants_from_gens([m]+bs,c)
    assert z['q']==q and z['p']==p and z['W0r']==w0r and z['rho']==rho, (q,p,m,rho,bs,z)
    add(q,p,w0r,dict(m=m,rho=rho,kind='gens',gens=[m]+bs,c=c))

# stats
sharp=[]; open_profiles=[]; bycell={}
for (q,p),ct in C.items():
    n=sum(p); key=(q,n)
    d=bycell.setdefault(key,dict(cnt=0,sharp=0,bestmin=None,argbest=None,gap=None))
    d['cnt']+=1
    if (q,p) in best:
        w0r=best[(q,p)]['w0r']
        assert w0r>=ct, (q,p,w0r,ct)
        if d['bestmin'] is None or w0r<d['bestmin']:
            d['bestmin']=w0r; d['argbest']=p
        if w0r==ct:
            d['sharp']+=1; sharp.append((q,p,w0r))
        else:
            open_profiles.append((q,p,ct,w0r))
    else:
        open_profiles.append((q,p,ct,None))
print("profiles in grid:",len(C),"with witness:",len(best),"sharp:",len(sharp),"open/non-sharp:",len(open_profiles))
for key in sorted(bycell):
    d=bycell[key]
    print(f"q={key[0]} n={key[1]} cnt={d['cnt']} sharp={d['sharp']} best_known={d['bestmin']} arg={d['argbest']}")
# high-level realized
hl=0; hl_sharp=0; hl_real=0
for (q,p),ct in C.items():
    b1=p[0]-1; act=[u for u in range(1,q) if (b1 if u==1 else p[u-1])>0]
    if act and act[0]>=2 and 2*(act[0]-1)>=q:
        hl+=1
        if (q,p) in best:
            hl_real+=1
            if best[(q,p)]['w0r']==ct: hl_sharp+=1
print(f"high-level profiles {hl}, realized {hl_real}, sharp {hl_sharp}")
json.dump([dict(q=q,p=list(p),w0r=wr,**{k:v for k,v in best[(q,p)].items() if k not in ('q','p','w0r')}) for (q,p,wr) in sharp],open('sharp_witnesses.json','w'))
json.dump([dict(q=q,p=list(p),ct=[ct.numerator,ct.denominator],best=best[(q,p)]['w0r'] if (q,p) in best else None) for q,p,ct,w0r in open_profiles],open('nonsharp_profiles.json','w'))
