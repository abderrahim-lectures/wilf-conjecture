#!/usr/bin/env python3
"""Exact verifier: new 'small-pair contamination' shave lemma excludes all 82
residual Type-I q=4 n=16 rows of research/topheavy-beyond-12/D_typeI_n16.
All arithmetic exact Python int / math.comb; no floating point.
Prints VERIFY_SHAVE82 PASSED on success and writes logs/shave82_certificate.json.
"""
import os, sys, json, hashlib
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__)); PKG = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import ref_verify_n16 as V

RES = os.path.join(PKG, 'data', 'residual_candidates_82.txt')
EXP_RES_SHA = '8762fda6b02fe808c487ae91209c642e4fa8e23c3eaaf5c74793aefc440cc060'
def sha(fn):
    h = hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda: f.read(1<<20), b''): h.update(ch)
    return h.hexdigest()
assert sha(RES) == EXP_RES_SHA, 'residual SHA mismatch'

rows=[]
with open(RES) as f:
    hdr=f.readline().split()
    for line in f:
        d={}
        for kk,vv in zip(hdr,line.split()): d[kk]= vv if kk=='worst_case' else int(vv)
        rows.append(d)
assert len(rows)==82
# row identity checks (exact)
for R in rows:
    R['n']=16
    assert R['p1']+R['p2']+R['p3']==16 and R['al1']==R['p1']-1
    assert R['H']==1+R['al1']+R['al2']+R['al3']
    assert R['delta']==2*R['al1']+R['al2'] and R['LT']==3+R['delta'] and R['L']==R['H']+R['LT']
    assert R['m']==R['H']+R['A']+R['P'] and R['e']==R['n']+R['P']
    assert R['rho']==4*R['m']-R['e']*R['L']-1
    assert R['WT']==(R['e']+R['A'])*R['LT']-(3*R['m']-R['rho'])
    assert R['W0T']==R['WT']-(R['p3']+R['P']+R['A'])*R['delta']
    assert R['WT']>=0 and R['W0T']>=0 and 0<=R['rho']<=R['m']-3 and R['m']>3*R['rho'] and R['P']>=2

def all_nonpos_configs(R):
    """All (box,p,case) with A - (ub+q1+q2+b2+b4) <= 0, using exact m9 formulas."""
    n,U=16,120
    p1,p2,p3=R['p1'],R['p2'],R['p3']; k=p1-1
    A,m,rho=R['A'],R['m'],R['rho']; tau=m-rho; a=R['al2']-p2
    out=[]
    for box in V.enum_boxes_maxb4(R):
        u,b2,b4=box['u'],box['b2'],box['b4']; S=U-u-b2; Stotal=U-u
        for p in range(S+1):
            qA2,qB4,qzero=V.q1_bounds(k,p2,rho,p)
            cap_pair=Stotal-p
            if cap_pair<b2: continue
            ub=V.ub_delta3_general(k,tau,rho,p)
            q2=V.q2_sound(k,p2,rho,tau,p,a)
            for cs,q1 in (('A2',qA2),('B4',qB4),('zero',qzero)):
                if cs in ('A2','B4') and cap_pair<max(1,b2): continue
                if cs=='zero' and b2!=0: continue
                marg=A-(ub+q1+q2+b2+b4)
                if marg<=0:
                    out.append(dict(idx=R['idx'],k=k,p2=p2,a=a,rho=rho,tau=tau,al3=R['al3'],A=A,
                                    u=u,r=R['al3']-u,b2=b2,b4=b4,S=S,p=p,case=cs,
                                    ub=ub,q1=q1,q2=q2,slack=-marg))
    return out

def rmax_collision(Ebox, p):
    """max r with C(r,2) <= Ebox + C(p,2)."""
    cap = Ebox + comb(p,2)
    r=0
    while comb(r+1,2) <= cap: r+=1
    return r

cert=[]
n_single=n_struct=n_m0zero=0
for R in rows:
    cfgs=all_nonpos_configs(R)
    assert cfgs, ('no nonpositive config', R['idx'])
    for c in cfgs:
        k=c['k']; p2=c['p2']; a=c['a']; p=c['p']; slack=c['slack']; A=c['A']; rho=c['rho']; tau=c['tau']
        al3=c['al3']; ub=c['ub']; q1=c['q1']; q2=c['q2']; b2=c['b2']; b4=c['b4']
        assert p>0 and c['case']=='zero' and b2==0
        # m0=0 (all small pair values in D2) classification:
        # r=1 and p<=a  OR  r=2, a=3 and p in {3,4}.
        m0_possible = (p <= a) or (a == 3 and p in (3,4))
        rec=dict(idx=c['idx'],p=p,p2=p2,k=k,a=a,al3=al3,A=A,rho=rho,tau=tau,u=c['u'],r=c['r'],
                 b2=b2,b4=b4,ub=ub,q1=q1,q2=q2,slack=slack,case=c['case'])
        single=(k-p)+p2
        if not m0_possible and single > slack:
            # Lemma: m0>=1 => T3(w)>=k-p, T21(w)=p2 for some w in Omega_Delta
            rec['proof']='single_shave'; rec['shave']=single
            n_single+=1
        elif m0_possible:
            assert c['u']==al3 and c['r']==b4
            # m0>=1 branch killed by single shave; m0=0 needs separate contradiction
            assert single > slack, ('special single shave not enough', rec, single)
            if p==1:
                # m0=0 forces r=1, a=1, p=1: Delta={s} union B, |B|=k-1,
                # 2s<tau, s+b>=tau for all b in B, D2={2s}.
                assert a==1 and k==13 and p2==2, ('p1 premise', rec)
                Cap=comb(k+1,2)
                lb21 = A - ub - q2 - b2 - b4   # since |A3|<=ub, |A12|<=q2
                # if no v achieves f(v)=Cap then |A21|<=2*(Cap-1)
                assert lb21 > 2*(Cap-1), ('p1 sat premise', rec, lb21)
                # all 91 pairs in window for such v => 2M+v<tau;
                # since v>=-rho, 2M < tau-v <= tau+rho = m, so M<=Mbound
                Mbound=(tau + rho - 1)//2
                # B has k-1 elements in [tau-s, M] => s >= tau-M+(k-2)
                diam = Mbound - (tau - Mbound + (k-2))
                lb3 = A - q1 - q2 - b2 - b4   # since |A21|<=q1, |A12|<=q2
                assert 3*diam + 1 < lb3, ('p1 saturation not contradicted', rec, Mbound, diam, lb3)
                rec['proof']='m0zero_p1_saturation'
                rec['single_shave']=single; rec['Mbound_p1']=Mbound
                rec['diam_p1']=diam; rec['lb3_p1']=lb3; rec['lb21_p1']=lb21
                n_m0zero+=1
            elif p==4:
                Cap=comb(k+1,2)
                q1p=sum(min(Cap-1,(p-1)+max(0,rho-i)) for i in range(p2))
                assert q1p <= q1-1, ('q1prime', rec, q1p)
                assert ub+q1p+q2+b2+b4 < A, ('m0=0 p4 collision bound not strict', rec, q1p)
                rec['proof']='m0zero_p4_collision'; rec['single_shave']=single; rec['q1prime']=q1p
                n_m0zero+=1
            else:
                assert p==3
                Cap=comb(k+1,2)
                assert slack==0 and ub==comb(k+2,3) and q1==Cap*p2, ('p3 saturation premise', rec)
                Mbound=(tau+rho-2)//2
                xlb=max((tau+2)//3, tau-Mbound)  # ceil(tau/3)
                diam=Mbound-xlb
                assert 3*diam+1 < comb(k+2,3), ('p3 r=1 not contradicted', rec, Mbound, xlb, diam)
                BigMin=(tau+1)//2
                assert 3*(Mbound-BigMin)+1 < comb(k-1,3), ('p3 r=2 not contradicted', rec, Mbound, BigMin)
                rec['proof']='m0zero_p3_saturation'; rec['single_shave']=single
                rec['Mbound']=Mbound; rec['xlb']=xlb; rec['r1_len']=3*diam+1
                rec['BigMin']=BigMin; rec['r2_len']=3*(Mbound-BigMin)+1
                n_m0zero+=1
        else:
            # weak config: p in {4,5}, k=13,p2=2,a<=1; structural r=1/r=2 bound
            assert c['u']==al3 and c['r']==b4
            rec['proof']='structural_r1r2'; rec['shave']=single
        cert.append(rec)

# Structural lemma check for the 11 weak configs (single shave <= slack)
struct_checked=0
for rec in cert:
    p=rec['p']; k=rec['k']; p2=rec['p2']; a=rec['a']; al3=rec['al3']; slack=rec['slack']
    if rec['proof']=='structural_r1r2':
        assert k==13 and p2==2 and p in (4,5) and a<=1
        Ebox=120-p-al3
        assert Ebox>=0
        rmax=rmax_collision(Ebox,p)
        # r=1: m0 >= p-1 (at most a<=1 small pair value outside Delta, actually p values)
        # choose m in 1..p-1 values w in B, |T3(w)|>=k-1=12
        L=k-1
        r1=max(m*L - comb(m,2)*rmax for m in range(1,p)) + p2
        # r=2: B has k-2=11; mB>=2 for p=5; for p=4 mB>=2 unless (a=1,K=3,mB=1)
        # general mB>=2 bound:
        r2=2*(k-2) - rmax + p2
        # special K=3,mB=1 bound (p=4,a=1): T3(2a)>=11, T3(3a)>=12, intersection<=rmax
        r2spec=23 - rmax + p2
        assert comb(4,2) > p, ('r<=2 premise', rec)
        assert r1 > slack and r2 > slack and r2spec > slack, ('structural bound not enough', rec, r1, r2, r2spec, rmax, Ebox)
        rec['struct']=dict(rmax=rmax,Ebox=Ebox,r1=r1,r2=r2,r2spec=r2spec)
        struct_checked+=1
        # If single shave did not already kill, the structural bound is the proof
        if rec.get('shave',0) <= slack:
            rec['proof']='structural_r1r2'
            n_struct+=1

# Counts/pins
summary=dict(residual_rows=82, nonpositive_configs=len(cert),
             single_shave=n_single, structural=n_struct, m0zero_collision_or_sat=n_m0zero,
             struct_checked=struct_checked,
             weak_structural=sum(1 for r in cert if r['proof']=='structural_r1r2'),
             residual_sha=EXP_RES_SHA)
print('SHAVE82', json.dumps(summary, sort_keys=True))
# Assert expected counts
assert len(cert)==172
assert sum(1 for r in cert if r['proof']=='structural_r1r2')==11
assert sum(1 for r in cert if r['proof']=='m0zero_p4_collision')==3
assert sum(1 for r in cert if r['proof']=='m0zero_p3_saturation')==1
assert sum(1 for r in cert if r['proof']=='m0zero_p1_saturation')==1
assert sum(1 for r in cert if r['proof']=='single_shave')==156
from collections import Counter
print('PROOFS', Counter(r['proof'] for r in cert))
json.dump(dict(summary=summary,certificate=cert), open(os.path.join(PKG,'logs','shave82_certificate.json'),'w'), indent=1)
print('VERIFY_SHAVE82 PASSED')
