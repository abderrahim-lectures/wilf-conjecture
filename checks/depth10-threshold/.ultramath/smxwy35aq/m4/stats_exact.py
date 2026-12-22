import gzip, json, re, time
from fractions import Fraction as F
from explore_task4 import band_integral, Lp_fun, Bfun, Rfun, Phifun

# load certs
C={}
for q in [10,11,12]:
    for n in [3,4,5]:
        for line in gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','rt'):
            r=json.loads(line); p=tuple(r['p']); assert (r['q'],r['n'])==(q,n)
            C[(q,p)]=F(r['lb'][0],r['lb'][1])
print("certs",len(C))
# load profmin m<=9 n<=5
P={}
for line in open('profmin_m9_n5.txt'):
    m=re.match(r'PROF q=(\d+) n=(\d+) p=([\d,]+) minW0r=(-?\d+) m=(\d+) rho=(\d+)',line)
    if not m: continue
    q=int(m.group(1)); n=int(m.group(2)); p=tuple(map(int,m.group(3).split(',')))
    P[(q,p)]=(int(m.group(4)),int(m.group(5)),int(m.group(6)))
print("profmin",len(P))
viol=0; eqct=0; strict=0; minmatches=0
bycell={}
for (q,p),ct in C.items():
    n=sum(p); Lp=Lp_fun(p)
    If=band_integral(p,q)-n*Lp
    if ct<If: print("C<I",q,p,ct,If); viol+=1
    if ct>If: strict+=1
    else: eqct+=1
    key=(q,n); d=bycell.setdefault(key,dict(cnt=0,minC=None,argC=None,minI=None,argI=None,minobs=None,argobs=None,matches=0,nconc=0,minCnc=None,argCnc=None,minInc=None,argInc=None,minobsnc=None,argobsnc=None))
    d['cnt']+=1
    if d['minC'] is None or ct<d['minC']: d['minC']=ct; d['argC']=p
    if d['minI'] is None or If<d['minI']: d['minI']=If; d['argI']=p
    if p[0]<n:
        d['nconc']+=1
        if d['minCnc'] is None or ct<d['minCnc']: d['minCnc']=ct; d['argCnc']=p
        if d['minInc'] is None or If<d['minInc']: d['minInc']=If; d['argInc']=p
    if (q,p) in P:
        w0r=P[(q,p)][0]
        if ct>w0r: print("CT>actual",q,p,ct,w0r); viol+=1
        if d['minobs'] is None or w0r<d['minobs']: d['minobs']=w0r; d['argobs']=p
        if p[0]<n and (d['minobsnc'] is None or w0r<d['minobsnc']): d['minobsnc']=w0r; d['argobsnc']=p
        if ct==w0r: d['matches']+=1; minmatches+=1
print("C_T vs I_full: strict",strict,"equal",eqct,"violations",viol,"sharp matches(m<=9)",minmatches)
for key in sorted(bycell):
    d=bycell[key]
    print(f"q={key[0]} n={key[1]} cnt={d['cnt']} minC={d['minC']} argC={d['argC']} minI={d['minI']} argI={d['argI']} | obs(m<=9)={d['minobs']} argobs={d['argobs']} matches={d['matches']}")
    print(f"    nonconc: minC={d['minCnc']} argC={d['argCnc']} minI={d['minInc']} argI={d['argInc']} obs={d['minobsnc']} argobs={d['argobsnc']}")
