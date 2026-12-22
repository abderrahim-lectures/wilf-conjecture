#!/usr/bin/env python3
"""Exact verifier for the n=3 codimension-stratified theorem (D=4,5,6,7).

All assertions use Python integers / fractions.Fraction and C++ integers.
No floating point is used in any assertion (floating point appears only in the
printout of max(-F) in verify_residue.cpp, which is exactly 0 for all cases).
"""
import os, sys, json, hashlib, re
from fractions import Fraction
from math import gcd, ceil

HERE=os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
sys.path.insert(0, HERE)

from families import FAM, Eform, build_inv
import symbolic_fam

# ---------- 1. exact formulas ----------
# E_D(q) = minimal E=qD-J over n=3 semigroups of depth q and codimension D.
f6=[-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2]
E5_small={4:2,5:3,6:3,7:5,8:6,9:6,10:7,11:9}
def Eformula(D,q):
    if D==4:
        return 3*(q//6)+(1 if q%6>=3 else 0)
    if D==5:
        return E5_small[q] if q in E5_small else q-3
    if D==6:
        return q+f6[q%12]
    if D==7:
        return 3*(q//3)
    raise ValueError(D)

def E2_formula(q,D):
    # exact n=2 minimum E from Theorem 3.4 (structured-d)
    f=2*ceil(q/(D+1))-D-3+gcd(q,D+1)
    num=f-2*(q-1)+q*D
    assert num%2==0
    return num//2

# ---------- 2. parse cells files ----------
def parse_cells(D):
    out=[]
    with open(f'cells_D{D}.txt') as fh:
        for line in fh:
            nums=[]; cur=0; innum=False; neg=False
            for ch in line:
                if ch=='-': neg=True
                elif ch.isdigit(): cur=cur*10+int(ch); innum=True
                else:
                    if innum: nums.append(-cur if neg else cur); cur=0; innum=False; neg=False
                    else: neg=False
            if innum: nums.append(-cur if neg else cur)
            W=[(nums[2*i],nums[2*i+1]) for i in range(D)]
            e=nums[2*D:3*D]
            out.append((W,e))
    return out

expected_cells={4:383,5:1042,6:2418,7:5438}
cells={}
sha={}
for D in [4,5,6,7]:
    fn=f'cells_D{D}.txt'
    assert os.path.exists(fn), fn
    sha[fn]=hashlib.sha256(open(fn,'rb').read()).hexdigest()
    cells[D]=parse_cells(D)
    assert len(cells[D])==expected_cells[D], (D,len(cells[D]))

# ---------- 2b. independent brute check of the downset enumeration (D=4,5) ----------
from itertools import combinations
for D in [4,5]:
    P=[(i,j) for i in range(D+2) for j in range(D+2) if 2<=i+j<=D+1]
    found=set()
    for comb in combinations(P,D):
        S=set(comb); ok=True
        for (i,j) in S:
            for (pi,pj) in [(i-1,j),(i,j-1)]:
                if pi>=0 and pj>=0 and pi+pj>=2 and (pi,pj) not in S:
                    ok=False; break
            if not ok: break
        if ok: found.add(tuple(sorted(comb)))
    from cells import gen_ideals
    assert found==set(gen_ideals(D)), D

# ---------- 3. small-q exact relaxation check (also closes D=5, Q=4..11) ----------
def max_objective_exact(W,e,q):
    """max A j+B k+sum(e) over integers j,k>=1 with 2<=a j+b k+e_w<=q for all w."""
    D=len(W); A=sum(a for a,b in W); B=sum(b for a,b in W); se=sum(e)
    mx=max(abs(x) for x in e)
    best=None
    # constraints imply j,k <= q+mx+2 unless the corresponding coefficient row is axis
    # loop over safe finite range; if W lies on one axis the unused variable is fixed to 1
    JMAX=q+mx+3
    for j in range(1,JMAX+1):
        for k in range(1,JMAX+1):
            ok=True
            for (a,b),ew in zip(W,e):
                L=a*j+b*k+ew
                if L<2 or L>q:
                    ok=False; break
            if ok:
                val=A*j+B*k+se
                if best is None or val>best: best=val
    return best

small_q_table={}
for D in [4,5,6,7]:
    rows=[]
    for q in range(4,13):
        best=10**9
        for W,e in cells[D]:
            val=max_objective_exact(W,e,q)
            if val is None: continue
            E=D*q-val
            if E<best: best=E
        assert best==Eformula(D,q), (D,q,best,Eformula(D,q))
        rows.append([q,best,Eformula(D,q)])
    small_q_table[D]=rows

# ---------- 4. crude Q<=3 bounds ----------
crude={}
for D in [4,5,6,7]:
    q=4
    lb=D*q-3*D
    assert lb>=Eformula(D,q), (D,lb,Eformula(D,q))
    crude[D]={'q4_lower_bound_Dq_minus_3D':lb,'E_D(4)':Eformula(D,4),
              'slope_check':'D>=slope(E_D) hence holds for all q>=4'}

# ---------- 5. exact residue/cone logs from C++ ----------
res_cases=0; res_summary={}
for D in [4,5,6,7]:
    fn=f'residue_D{D}.log'
    assert os.path.exists(fn), fn
    txt=open(fn).read()
    m=re.search(rf'D={D} cases=(\d+) bad=(\d+) unbounded=(\d+) max\(-F\)=([-\d\.]+)',txt)
    assert m, txt
    cases,bad,unb=int(m.group(1)),int(m.group(2)),int(m.group(3))
    assert bad==0 and unb==0, (D,bad,unb)
    assert 'RESIDUE CHECK PASSED' in txt
    res_summary[D]={'cases':cases,'bad':bad,'unbounded':unb,'max_minus_F':m.group(4)}
    res_cases+=cases
assert res_cases==2492108, res_cases

# ---------- 6. param box log (structural parametrization sanity) ----------
pb=open('param_box.log').read()
m=re.search(r'n=3 box semigroups checked (\d+) bad (\d+)',pb)
assert m and int(m.group(2))==0, pb
param_box={'checked':int(m.group(1)),'bad':0}

# ---------- 7. symbolic family verification (all q>=4) ----------
P={4:6,5:4,6:12,7:3}
t0s={4:[1,1,1,1,0,0],5:[4,3,3,4],6:[1,1,1,1,0,0,0,0,0,0,0,0],7:[2,1,1]}
fam_report={}
for D in [4,5,6,7]:
    fam_report[D]=[]
    for r in range(P[D]):
        ok,info=symbolic_fam.symbolic_check(D,r,P[D],t0s[D][r])
        assert ok, (D,r,info)
        fam_report[D].append({'residue':r,'h':info['h'],'tau':info['tau'],
                              'a_coeffs':list(info['a']),'b_coeffs':list(info['b']),
                              'Dec':info['Dec']})
# direct finite check q=4..100 (also checks small q below symbolic t0)
direct_bad=[]
for D in [4,5,6,7]:
    for q in range(4,101):
        h,tau,a,b=FAM[D](q)
        inv=build_inv(h,tau,a,b,q)
        E=q*inv['D']-inv['J']
        if inv['n']!=3 or inv['D']!=D or inv['q']!=q or E!=Eformula(D,q):
            direct_bad.append((D,q))
assert not direct_bad, direct_bad

# ---------- 8. 16 exceptional cells of the universal poset bound ----------
m4path='../../../research/structured-d/m4/certificate.json'
miss_data=[]
if os.path.exists(m4path):
    cert4=json.load(open(m4path))
    misses=cert4['bound_misses_sample']
    exact4=cert4['exact_min_E']
    assert len(misses)==16
    for (q,n,D,boxE,bound) in misses:
        key=f'q{q}_n{n}_D{D}'
        assert exact4[key]==boxE, (key,exact4[key],boxE)
        if n==3:
            globE=Eformula(D,q)
        elif n==2:
            globE=E2_formula(q,D)
        else:
            globE=None
        miss_data.append({'q':q,'n':n,'D':D,'box_min_E':boxE,'bound':bound,
                          'global_min_E':globE,'bound_attained_globally':(globE==bound)})
    assert len(miss_data)==16
    assert sum(1 for x in miss_data if x['n']==3)==11
    assert sum(1 for x in miss_data if x['n']==2)==5
else:
    raise RuntimeError('m4 certificate not found for cross-check')

# ---------- 9. write certificate ----------
cert={
 'theorem':'n=3 exact codimension-stratified minima E_D(q) for D=4,5,6,7 all q>=4',
 'formulas':{
   'E_4': '3*floor(q/6) + [q mod 6 in {3,4,5}]',
   'E_5': 'q-3 for q>=12; E_5(4..11)=[2,3,3,5,6,6,7,9]',
   'E_6': 'q + f6[q mod 12], f6=[-1,-1,-2,-2,-1,-2,-1,-2,-2,-1,-1,-2]',
   'E_7': '3*floor(q/3)',
   'F': 'F = n(n-1)(q-1) - qD + nE = 6(q-1)-qD+3E at n=3'
 },
 'cell_counts':{str(D):len(cells[D]) for D in [4,5,6,7]},
 'cells_sha256':sha,
 'residue_check':res_summary,
 'residue_total_cases':res_cases,
 'small_q_relaxation':{str(D):small_q_table[D] for D in [4,5,6,7]},
 'crude_Q_le_3':{str(D):crude[D] for D in [4,5,6,7]},
 'parametrization_box':param_box,
 'symbolic_families':{str(D):fam_report[D] for D in [4,5,6,7]},
 'direct_family_check_q_4_100':{'bad':0},
 'sixteen_poset_bound_misses':miss_data
}
with open('certificate.json','w') as fh:
    json.dump(cert,fh,indent=1,sort_keys=True)
print('RESIDUE CASES TOTAL:',res_cases)
print('CELL COUNTS:',expected_cells)
print('SMALL-Q RELAXATION: PASS')
print('SYMBOLIC FAMILIES: PASS')
print('PARAM BOX:',param_box)
print('16 MISSES:',len(miss_data),'n=3:',sum(1 for x in miss_data if x['n']==3),'n=2:',sum(1 for x in miss_data if x['n']==2))
print('N3 CODIMENSION D=4..7 VERIFIER: ALL EXACT CHECKS PASSED')
