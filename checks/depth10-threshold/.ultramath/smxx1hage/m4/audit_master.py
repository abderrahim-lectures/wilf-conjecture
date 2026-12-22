#!/usr/bin/env python3
"""Single-command exact audit of the required corpus (smxx1hage / m4 / d3).

All assertions use Python integers / fractions.Fraction only.  No floats.
Run from this directory:  python3 audit_master.py
Optional: --fast skips the 12s partition enumeration of Theorem 2.4.
"""
import sys, json, gzip, time
from math import comb
from fractions import Fraction as Fr
from itertools import product, combinations, combinations_with_replacement

from audit_lib import (invariants_from_gens, invariants_from_apery, invariants_concentrated,
                       B_q, Phi_q, apery_from_gens)
from partition_margin import partitions_with_maxpart, P_counts, admissible_pair
from matching_b3 import B_match_and_P
from sharp_capacity import sharp_caps, survives_row, row_q4, parse_generic
from kneser_audit import screen_q4, multiset_fail, divisors, parse_generic as kparse_generic
from multiset_verify import verify_ms, greedy_Bk
from f1_family_theorem import verify_f1, f2_obstruction, f1_deficits, kunz_ok_from_w
from grid_audit import run_grid

REPO = None
import os
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))

def section(name):
    print('\n== ' + name + ' ==')

def check(cond, msg=''):
    if not cond:
        raise AssertionError(msg)

# ------------------------------------------------------------------ A
def sec_A_arithmetic():
    section('A. Exact arithmetic tables, B_q/Phi, Boolean defect, Theorem 2 arithmetic')
    B11 = [0,-16,-108,-447,-1410,-3932,-9912,-22752,-48458,-97040,-184635,-352572]
    B12 = [0,-20,-144,-612,-2070,-5934,-15918,-38768,-87354,-184556,-369270,-705288]
    for q,tab in [(11,B11),(12,B12)]:
        for n in range(1,13):
            assert B_q(q,n)==tab[n-1], (q,n,B_q(q,n),tab[n-1])
    bad=0
    for q in range(4,61):
        for n in range(1,26):
            if (B_q(q,n)==Phi_q(q,n)) != (q<=6 or n==1 or n>=q): bad+=1
    assert bad==0
    # Phi alternative formula
    for q in range(4,16):
        for n in range(1,16):
            alt = -comb(n,3) - sum(comb(n+r-2,r) for r in range(4,q))
            assert Phi_q(q,n)==alt, (q,n)
    # feasible Boolean arrays
    def feasible_cutoffs(q):
        W={r:q+1-r for r in range(2,q+1)}; res=[]
        def rec(r,prev,s):
            if r>q: res.append(tuple(s)); return
            lo=min(prev,W[r]) if r>2 else 0
            for sr in range(lo,W[r]+1): s.append(sr); rec(r+1,sr,s); s.pop()
        rec(2,0,[]); return res
    def F_from_cutoffs(q,n,cut):
        aq=0; C=n
        for idx,r in enumerate(range(2,q+1)):
            Wr=q+1-r; s=cut[idx]; Br=comb(n+r-2,r)
            aq += Br*((1 if Wr>s else 0)-(1 if Wr-1>s else 0))
            if r<=q-1: C += Br*(1 if Wr-1>s else 0)
        return q*aq-(n-1)*C-comb(n+q-3,q-1)
    for q in range(4,12):
        cuts=feasible_cutoffs(q)
        assert len(cuts)==2**(q-1)
        mx=max(F_from_cutoffs(q,q,c) for c in cuts)
        assert mx==comb(2*q-4,q-2)//(q-1)  # Catalan_{q-2}
        assert all(F_from_cutoffs(q,n,c)<=0 for n in range(q+1,q+7) for c in cuts)
    # profile counts
    assert sum(comb(n+q-4,q-3) for q in range(10,13) for n in range(2,6))==2208
    assert sum(comb(n+q-3,q-2) for q in range(10,13) for n in range(2,6))==3078
    assert sum(comb(n+q-4,q-3) for n in range(7,12))==90376
    assert comb(15,9)+comb(16,9)==16445
    # Theorem 2 table
    def Fk(q,n,k):
        return q*comb(n+k-2,k)-(n-1)*comb(n+k-2,k-1)-comb(n+q-3,q-1)
    def noB(q,n):
        return -(n-1)*n-comb(n+q-3,q-1)
    A_vals={(11,7):1001,(11,8):2002,(11,9):3432,(12,7):1638,(12,8):3640,(12,9):7072,(12,10):11934}
    for (q,n),v in A_vals.items():
        assert max(Fk(q,n,k) for k in range(2,q+1))==v
        assert max(Fk(q,n,k) for k in range(2,q+1))==(Phi_q(q,n)-B_q(q,n))-(Phi_q(q-1,n)-B_q(q-1,n))
    Btab={(11,10):(-5148,4862,4762,Fr(991,1001),Fr(8,17),Fr(25,34),Fr(-7436,17),Fr(37609,17)),
          (11,11):(-19448,4862,0,Fr(4,5),Fr(1,2),Fr(13,17),Fr(-7293),Fr(-858)),
          (12,11):(-22100,16796,16675,Fr(3525,3536),Fr(9,19),Fr(14,19),Fr(-69836,19),Fr(124644,19)),
          (12,12):(-75582,16796,0,Fr(9,11),Fr(1,2),Fr(29,38),Fr(-29393),Fr(-5083))}
    for (q,n),(Mneg,Fv,slack,req,r0,rm,b0,bm) in Btab.items():
        vals=[Fk(q,n,k) for k in range(2,q+1)]
        assert max([v for v in vals if v<0]+[noB(q,n)])==Mneg
        assert Fk(q,n,q-2)==Fv and Fk(q,n,q-1)==0
        assert (Phi_q(q,n)-B_q(q,n))-(Phi_q(q-1,n)-B_q(q-1,n))==slack
        assert Fr(slack-Mneg,Fv-Mneg)==req
        assert Mneg+(Fv-Mneg)*r0==b0 and Mneg+(Fv-Mneg)*rm==bm
    # Theorem 2 Inc(b3) maxima
    for (q,n,claim) in [(11,10,Fr(25,34)),(11,11,Fr(13,17)),(12,11,Fr(14,19)),(12,12,Fr(29,38))]:
        r=q-2; Br=comb(n+r-2,r)
        mx=max((Fr(comb(n-1-b3+r-1,r)+b3*comb(n-1-b3+r-2,r-1),Br),b3) for b3 in range(1,n))
        assert mx==(claim,1)
    print('B11/B12 tables, B_q=Phi criterion, Phi formula, Boolean q=4..11, profile counts, Thm 2 tables: OK')

# ------------------------------------------------------------------ B
def sec_B_witnesses():
    section('B. Headline witnesses and exact invariants')
    # minimal support12 witness
    inv=invariants_from_gens(14,[14,36,37],98)
    assert (inv['q'],inv['rho'],inv['n'],tuple(inv['p'][1:7]))==(7,0,3,(1,2,0,0,0,0))
    assert (inv['L'],inv['p_q'],inv['d_q'],inv['W0'],inv['W'])==(23,4,10,-1,63)
    # q=7 family b=2..5 (corrected alpha formula)
    for b in range(2,6):
        m=2*(3*4**(b-1)+1)
        gens=[m]+[2*m+m//2+4**(t-1) for t in range(1,b+1)]
        inv=invariants_from_gens(m,gens,7*m)
        assert inv['q']==7 and inv['rho']==0 and inv['n']==b+1 and tuple(inv['p'][1:7])==(1,b,0,0,0,0)
        assert inv['alpha'][2]==b and inv['alpha'][5]==comb(b+1,2)
        assert inv['alpha'][7]==comb(b+2,3), ('alpha7 correction',b,inv['alpha'])
        assert inv['alpha'][7]+inv['p_q']==m-1-b-comb(b+1,2)
        assert inv['W0']==-comb(b+1,3)
    # sporadic support12 witnesses
    for m,gens,c,expW0 in [(80,[80,215,216],800,-3),(36,[36,85,86],396,-3),
                           (41,[41,103,106],492,-3),(44,[44,106,107],600,-1)]:
        inv=invariants_from_gens(m,gens,c)
        assert inv['W0']==expW0 and all(inv['p'][j]==0 for j in range(3,inv['q']))
    # q=4 sharp witness
    inv=invariants_from_gens(7,[7,15,17],28)
    assert inv['W0']==0 and inv['W']==4 and tuple(inv['alpha'])==(1,0,2,0,3)
    # q=9 topfill witnesses
    inv=invariants_from_gens(12,[12,16,26,107,109,111,113,115,117],106)
    assert (inv['L'],inv['d_q'],inv['W0'],inv['W'])==(41,6,71,263)
    inv=invariants_from_gens(20,[20,25,30,35]+list(range(176,195)),175)
    assert (inv['L'],inv['d_q'],inv['W0'],inv['W'])==(32,4,97,465)
    gens3=[57,95,133]+[x for x in range(505,562) if x not in (513,532,551)]
    inv=invariants_from_gens(57,gens3,505)
    assert (inv['L'],inv['d_q'],inv['W0'],inv['W'])==(24,3,53,863)
    for m,gens,c,exp in [(24,[24,25,26,47],210,(196,372)),(18,[18,19,39],159,(60,268)),(55,[55,56,103],488,(31,2187))]:
        inv=invariants_from_gens(m,gens,c)
        assert (inv['W0'],inv['W'])==exp
    # strong-form counterexamples
    inv=invariants_from_gens(4677,[4677,5681,5682,5737,5747],52794)
    assert inv['rho']==3330 and inv['W0']-inv['rho']-Phi_q(12,5)==-7
    inv=invariants_from_gens(59,[59,62,67],419)
    assert inv['rho']==53 and inv['W0']==23 and inv['W0']-inv['rho']-Phi_q(8,3)==-3
    inv=invariants_from_gens(436,[436,486,487],8338)
    assert inv['rho']==382 and inv['W0']==176 and inv['W0']-inv['rho']-Phi_q(20,3)==-5
    # q7 R7 example
    inv=invariants_from_gens(10,[10,36,37],65)
    C=sum(inv['alpha'][:-1]); aq=inv['alpha'][inv['q']]
    Rq=(inv['n']-1)*C-inv['q']*aq+comb(inv['n']+inv['q']-3,inv['q']-1)
    assert Rq==-8
    # depth-4 concentrated witnesses
    inv=invariants_concentrated(30,2,(14,18,19)); assert inv['W0']==-2 and tuple(inv['alpha'])==(1,3,0,6,10)
    inv=invariants_concentrated(55,1,(27,30,35,36))
    assert tuple(inv['alpha'])==(1,4,0,10,18) and inv['W0']==-1
    inv=invariants_concentrated(72,8,(32,35,44,45))
    assert tuple(inv['alpha'])==(1,4,0,10,20) and inv['W0']==-2 and inv['W']==812
    inv=invariants_concentrated(89,0,(45,48,50,58,59))
    assert tuple(inv['alpha'])==(1,5,0,15,31) and inv['W0']==-4
    inv=invariants_concentrated(144,2,(71,80,91,94,95))
    assert tuple(inv['alpha'])==(1,5,0,15,35) and inv['W0']==-18 and inv['W']==2622
    for m,rho,D,alpha in [(74,37,(9,28,30,33),(1,4,1,10,20)),(75,46,(7,22,23,27),(1,4,1,10,20))]:
        inv=invariants_concentrated(m,rho,D)
        assert tuple(inv['alpha'])==alpha
        if m==74: assert (inv['L'],inv['d_q'],inv['p_q'],inv['W0'],inv['W'])==(28,36,38,33,945)
        else: assert (inv['W0'],inv['W'])==(42,978)
    K5=[((0,14,30),302,0,(152,157,174,182,238),33,252,-2,7306),
        ((0,15,31),382,3,(196,199,218,246,275),34,330,-1,9899),
        ((0,15,32),164,0,(84,85,97,100,111),34,111,-8,3322),
        ((0,15,33),409,9,(221,226,237,249,276),34,355,-3,10647),
        ((0,15,34),393,9,(205,211,242,250,261),34,338,-7,10133),
        ((1,14,32),237,0,(112,137,141,151,164),35,184,-2,5702),
        ((1,14,33),333,1,(156,183,194,196,230),35,279,-5,8644),
        ((1,14,34),235,5,(110,138,146,148,155),35,180,-5,5575),
        ((1,14,35),247,0,(122,140,157,159,164),35,191,-14,5907),
        ((2,13,34),354,1,(170,179,200,211,223),36,299,-3,9565),
        ((2,13,35),214,0,(95,117,129,130,133),36,158,-8,5048),
        ((3,12,35),309,0,(124,167,180,187,199),37,253,-2,8347)]
    for sig,m,rho,D,L,p4,W0,W in K5:
        inv=invariants_concentrated(m,rho,D)
        assert (inv['alpha'][2],inv['alpha'][3],inv['alpha'][4])==sig
        assert (inv['L'],inv['p_q'],inv['W0'],inv['W'])==(L,p4,W0,W)
    inv=invariants_concentrated(246,205,(11,31,33,38,39))
    assert tuple(inv['alpha'])==(1,5,1,14,32) and inv['W0']==203
    # Region B family witnesses
    inv=invariants_concentrated(856,0,(428,429,432,441,460,499,642))
    assert tuple(inv['alpha'])==(1,7,0,26,70) and (inv['L'],inv['d_q'],inv['p_q'],inv['W0'],inv['W'])==(51,104,752,-8,35336)
    inv=invariants_concentrated(572,0,(286,287,290,299,318,357,429))
    assert tuple(inv['alpha'])==(1,7,0,26,69) and (inv['L'],inv['d_q'],inv['p_q'],inv['W0'],inv['W'])==(51,103,469,-4,22039)
    # duplication family T_k
    for k in range(2,61):
        inv=invariants_from_gens(4*k,[4*k,4*k+2,4*k+4,6*k+1,6*k+3],4*k*k+2*k)
        assert (inv['m'],inv['e'],inv['c'],inv['L'],inv['q'],inv['rho'],inv['n'],inv['p_q'],inv['W0'],inv['W'])==(
            4*k,5,4*k*k+2*k,2*k*k,k+1,2*k,5,0,6*k*k-2*k,6*k*k-2*k)
    print('all explicit witnesses and families: OK')

# ------------------------------------------------------------------ C
def sec_C_grid():
    section('C. Exact grid: identities, B_q bound, carry formula, Kneser, truncation, top-layer')
    t=time.time()
    stats=run_grid([(2,6),(3,6),(4,6),(5,6),(6,6),(7,5),(8,4),(9,3)])
    total=sum(stats.values())
    print(f'grid semigroups checked: {total} in {time.time()-t:.1f}s')
    return total

# ------------------------------------------------------------------ D
def sec_D_partitions(full=True):
    section('D. Admissibility, partition margins (Thm 2.4/2.5), Prop 2.2')
    # Lemma 1.1 equivalence with bit predicate
    def bit_pred(a,b,c,q,sp):
        eta=a+b-c-q
        if eta not in (-1,0,1): return False
        def dl(v): return (0,) if v==q-1 else (0,1)
        for da in dl(a):
            dbs=(da,) if sp and da in dl(b) else (dl(b) if not sp else ())
            for db in dbs:
                for dc in dl(c):
                    for eps in (0,1):
                        if eta!=eps+dc-da-db: continue
                        if eps==0 and da+db>=1 and dc!=1: continue
                        if eps==1 and not (da==1 and db==1) and dc!=0: continue
                        return True
        return False
    def simpl(a,b,c,q):
        s0=a+b-q
        return c>=0 and c in (s0-1,s0,s0+1) and not (c==s0+1 and (a>q-2 or b>q-2))
    bad=0
    for q in range(2,31):
        for a in range(q):
            for b in range(a,q):
                for c in range(q):
                    for sp in ([True,False] if a==b else [False]):
                        if bit_pred(a,b,c,q,sp)!=simpl(a,b,c,q): bad+=1
    assert bad==0
    # Prop 2.2 endpoints
    def g(d): return Fr(1) if d==1 else Fr(1,d-1)
    cnt=0; viol=0
    for q in range(41,81):
        for k in (2,3,4):
            maxA=(q+1)//2
            def rec(idx,cur):
                nonlocal cnt,viol
                if idx==k:
                    A=cur; A1,A2=A[0],A[1]
                    if A2>2*A1+2: return
                    Rmax=sum(A)-(k-2)*q-1
                    if Rmax<0: return
                    cnt+=1; D0=k*q-sum(A); G=sum(g(a) for a in A)
                    if comb(k+1,2) > Fr(20*D0,q+D0): viol+=1
                    D=D0+Rmax
                    if comb(k+1,2)+Rmax*G > Fr(20*D,q+D): viol+=1
                    return
                lo=cur[-1] if cur else 1
                for v in range(lo,maxA+1):
                    if idx==1 and cur and v>2*cur[0]+2: break
                    rec(idx+1,cur+[v])
            rec(0,[])
    assert cnt==49461 and viol==0
    # Theorem 2.5 counts and margins
    for q,claimed in [(10,4507),(11,6077),(12,8033),(13,10468)]:
        cnt=0; best=10**18
        for D in range(1,q+14):
            for lam in partitions_with_maxpart(D,q-1):
                cnt+=1; h=len(lam); Ppos,Pany=P_counts(lam,q)
                msat=Pany-Ppos+h+1; m=max(20,h+1,msat); B3=min(Pany,Ppos+m-1-h)
                margin=m*D-B3*(q+D)
                if margin<best: best=margin
        assert cnt==claimed and best==20, (q,cnt,best)
    neg=None
    if full:
        t=time.time(); total=0; neg=[]
        for q in range(12,19):
            for C in range(max(12,q),19):
                D=q+C
                for lam in partitions_with_maxpart(D,q-1):
                    total+=1; h=len(lam); Ppos,Pany=P_counts(lam,q)
                    msat=Pany-Ppos+h+1
                    for m in range(max(20,h+1), max(20,h+1,msat)+50):
                        B3=min(Pany,Ppos+m-1-h)
                        margin=m*D-B3*(q+D)
                        if margin<0: neg.append((q,C,m,lam,margin))
                        if m>=msat and margin>=0: break
        assert total==156850 and len(neg)==4, (total,len(neg))
        exp=[(12,18,20,(11,10,2,2,1,1,1,1,1),-30),
             (13,17,20,(6,6,6,6,6),-2),(13,17,21,(6,6,6,6,6),-15),
             (13,18,21,(7,6,6,6,6),-9)]
        assert [x for x in neg]==exp
        print(f'Lemma 1.1 equivalence q<=30, Prop2.2 (49461 tuples), Thm2.5 counts, Thm2.4 ({total} partitions, 4 negatives) [{time.time()-t:.1f}s]: OK')
    else:
        print(f'Lemma 1.1 equivalence q<=30, Prop2.2 (49461 tuples), Thm2.5 counts: OK (Thm2.4 skipped)')

# ------------------------------------------------------------------ E
def sec_E_screens():
    section('E. Residual lists, correction, sharpened capacity and Kneser screens')
    # residual q4
    res={}
    for n in (7,8):
        lines=[l for l in open(os.path.join(REPO,'.ultramath/smxwhtr8z/m1',f'residual_q4_n{n}.txt')).read().splitlines()[1:] if l.strip()]
        assert len(lines)==(1748 if n==7 else 28405)
        C=comb(n,3); strict=0; sharp=0; kfull=0; ksharp=0; cache={}
        for l in lines:
            r=row_q4(l)
            # column identities
            assert r['n']==r['p1']+r['p2']+r['p3']
            assert r['L']==4+3*r['al1']+2*r['al2']+r['al3']
            assert r['H']==1+r['al1']+r['al2']+r['al3']
            assert r['m']==r['H']+r['A']+r['P'] and r['e']==r['n']+r['P']
            assert r['LT']==3+2*r['al1']+r['al2'] and r['delta']==r['LT']-3
            assert r['L']-r['LT']==r['H']
            # W0(S) = -1-P(L-4) identity for type I rows and W(S) via eL-c
            assert r['W0T'] is not None
            alpha=[0,r['al1'],r['al2'],r['al3'],r['A']]
            p=[0,r['p1'],r['p2'],r['p3'],r['P']]
            f,_=multiset_fail(r['m'],r['rho'],4,alpha,(1,1))
            if f: kfull+=1
            if r['P']*(r['L']-4) <= C-1:
                strict+=1
                if survives_row(4,alpha,p,r['rho'],r['m'],cache):
                    sharp+=1
                    if f: ksharp+=1
        res[n]=(len(lines),strict,sharp,kfull,ksharp)
    assert res[7]==(1748,1748,833,112,87), res[7]
    assert res[8]==(28405,24533,11489,1068,748), res[8]
    # q5/q6 lists
    for q,fn,multi,exp in [
        (5, os.path.join(REPO,'research/realisability-additive/sigs/sigs_q5_L21.txt'), [(1,1),(1,2)],
         dict(total=12906,sharp=6204,kfull=25,ksharp=17,sigfull=3,sigsharp=3)),
        (6, os.path.join(REPO,'research/realisability-additive/sigs6/sigs_q6_L27.txt'), [(1,1),(1,2),(1,3),(2,2),(1,1,1)],
         dict(total=35205,sharp=14791,kfull=400,ksharp=368,sigfull=50,sigsharp=50))]:
        lines=[l for l in open(fn).read().splitlines() if l.strip()]
        cache={}; sharp=0; kfull=0; ksharp=0; sigfull=set(); sigsharp=set()
        for l in lines:
            r=kparse_generic(l,q); alpha=r['alpha']+[r['aq']]
            p=[0]*(q+1); p[1]=alpha[1]+1
            for idx,v in enumerate(r['p2p'],start=2): p[idx]=v
            p[q]=r['pq']
            # identities
            assert sum(p[1:q])==r['n']
            assert r['m']==1+sum(alpha[1:q])+r['aq']+r['pq']
            f=False
            for lam in multi:
                ff,_=multiset_fail(r['m'],r['rho'],q,r['alpha'],lam)
                if ff: f=True; break
            key=(tuple(r['alpha'][1:q]),tuple(r['p2p']),r['m'])
            if f: kfull+=1; sigfull.add(key)
            if survives_row(q,alpha,p,r['rho'],r['m'],cache):
                sharp+=1
                if f: ksharp+=1; sigsharp.add(key)
        assert dict(total=len(lines),sharp=sharp,kfull=kfull,ksharp=ksharp,sigfull=len(sigfull),sigsharp=len(sigsharp))==exp, (q,sharp,kfull,ksharp,len(sigfull),len(sigsharp))
    print('q4 n7/n8 strict/sharp/Kneser counts and q5/q6 counts: OK')

# ------------------------------------------------------------------ F
def sec_F_typeII():
    section('F. q=5 formal type-II signature: arithmetic, CD, offset and closure obstructions')
    # arithmetic
    q=5; m=71; rho=24; n=5; p=[0,5,0,0,0]; alpha=[1,4,0,3,3,54]
    L=sum((q-i)*alpha[i] for i in range(q)); d_q=sum(alpha)
    c=q*m-rho; e=n+6
    assert L==30 and d_q==65==m-6 and c==331 and e==11
    W0=n*L-q*d_q+rho; W=e*L-c
    assert (W0,W)==(-151,-1)
    H=sum(alpha[:q]); delta=sum((q-1-i)*alpha[i] for i in range(1,q-1))
    assert H==11 and delta==15 and (q-1)+delta==19
    # CD
    L1=1+alpha[1]; L3=1+alpha[1]+alpha[2]+alpha[3]
    assert (L1,L3)==(5,8) and L3<2*L1-1
    # offset enumeration and A-closure
    from typeII_proofs import offset_max, closure_check
    assert offset_max()==(44,(1,3,6,25))
    assert closure_check()==(0,4,(10,20,30,40))
    print('arithmetic identities, CD=-, offset max 44 at (1,3,6,25), closure min 4: OK')

# ------------------------------------------------------------------ G
def sec_G_f1f2():
    section('G. F1/F2 realisability and matching bounds')
    for q in range(26,61):
        verify_f1(q)
        assert f2_obstruction(q)>0
    for name,q,m,lam,Bexp in [
        ('F1',26,20,(24,3,3,3,2,2,2,2,2,1,1,1,1,1),13),
        ('F2',26,21,(24,3,3,3,3,2,2,2,2,2,1,1,1,1,1),14)]:
        Bm,Ppos,Pany,h,z,np=B_match_and_P(q,lam,m)
        assert Bm==Bexp and Pany==Bexp and Ppos==(8 if name=='F1' else 9)
        assert Bm>(m*(q+22 if name=='F1' else q+25))//(2*q+(22 if name=='F1' else 25))
    # direct Kunz check for F1 template all q=26..200
    for q in range(26,201):
        w=[0]+[r+20*(q-d) for r,d in enumerate(f1_deficits(q),start=1)]
        assert kunz_ok_from_w(w,20) and max(w)==20*q+19
    print('F1 family q=26..60 (and Kunz template q=26..200), F2 infeasible q=26..60, B_match=13/14: OK')

# ------------------------------------------------------------------ H
def sec_H_teammates():
    section('H. Audited concurrent findings (m2/d4, m5/d8, m7/d7) and text corrections')
    # m2 q4 corrected witness (c=11936)
    inv4=verify_ms(2984,11936,[4849,4850,4853,4862,4881,4920,7957],verbose=False)
    assert (inv4['q'],inv4['rho'],inv4['n'],inv4['L'],inv4['d_q'],inv4['W0'],inv4['W'],inv4['Bq'])==(
        4,0,8,45,91,-4,118609,-56)
    assert tuple(inv4['p'][1:inv4['q']])==(7,1,0)
    # q5, q6, q8 m2 witnesses
    B=greedy_Bk(4,11); C=max(sum(t) for t in combinations_with_replacement(B,4))+1
    offs=[C+x for x in B]; M=100000
    inv5=verify_ms(3*M,5*3*M,[4*M+x for x in offs[:10]]+[8*M+offs[10]],verbose=False)
    assert (inv5['q'],inv5['n'],inv5['L'],inv5['d_q'],inv5['W0'],inv5['W'])==(5,12,443,1068,-24,130932192)
    B=greedy_Bk(5,5); C=max(sum(t) for t in combinations_with_replacement(B,5))+1
    offs=[C+x for x in B]; M=3300
    inv6=verify_ms(3*M,6*3*M,[4*M+x for x in offs[:4]]+[8*M+offs[4]],verbose=False)
    assert (inv6['q'],inv6['n'],inv6['L'],inv6['d_q'],inv6['W0'],inv6['W'])==(6,6,164,166,-12,1537960)
    B=greedy_Bk(7,5); C=max(sum(t) for t in combinations_with_replacement(B,7))+1
    offs=[C+x for x in B]; M=20*7*max(offs)+1
    inv8=verify_ms(20*M,8*20*M,[25*M+x for x in offs[:4]]+[48*M+offs[4]],verbose=False)
    assert inv8['q']==8 and inv8['W0']==-2 and inv8['p'][2]>=1
    # m5 witnesses q=6..14
    rows=[(6,19,8,[30,31],-1),(7,14,0,[36,37],-1),(8,30,9,[51,52],-3),(9,19,5,[45,46],-1),
          (10,23,0,[62,63],-3),(11,33,0,[78,79],-3),(12,32,0,[82,83],-3),(13,34,0,[94,95],-6),(14,39,14,[94,95],-3)]
    for q,m,rho,gens,W0 in rows:
        inv=verify_ms(m,q*m-rho,[m]+gens,verbose=False)
        assert inv['q']==q and inv['rho']==rho and inv['W0']==W0 and inv['W']>0
    # m7 correction and family d=1..5
    inv=invariants_from_gens(14,[14,22,23],56)
    assert (inv['q'],inv['rho'],inv['n'],tuple(inv['alpha']),inv['L'],inv['d_q'],inv['W0'],inv['W'])==(
        4,0,3,(1,2,0,3,4),13,10,-1,35)
    for d in range(1,6):
        inv=invariants_from_gens(14,[14*d+8,14*d+9],14*(3*d+1))
        assert inv['q']==3*d+1 and inv['rho']==0 and inv['n']==3 and inv['L']==10*d+3
        assert inv['d_q']==10 and inv['p_q']==4 and inv['W0']==-1 and inv['W']==28*d+7
    # Kneser statement counterexample (m=4, q=4)
    inv=invariants_from_gens(4,[4,6,17,19],16)
    lev=inv['lv']
    L1={i for i in range(4) if lev[i]<=1}; L3={i for i in range(4) if lev[i]<=3}
    assert L1=={0,2} and L3=={0,2} and {(a+b)%4 for a in L1 for b in L1}=={0,2}
    assert len(L3)<2*len(L1)-1
    # naive CD failure witness
    w=[0,81,92,73,74,35,76,77,78,79]
    inv2=invariants_from_apery(10,83,w)
    L4={i for i in range(10) if inv2['lv'][i]<=4}
    assert L4=={0,5} and len({(a+b)%10 for a in L4 for b in L4})==2
    print('m2 q=4/5/6/8 witnesses, m5 q=6..14 witnesses, m7 correction+family, Kneser/CD witnesses: OK')

def main():
    fast='--fast' in sys.argv
    t0=time.time()
    sec_A_arithmetic()
    sec_B_witnesses()
    sec_C_grid()
    sec_D_partitions(full=not fast)
    sec_E_screens()
    sec_F_typeII()
    sec_G_f1f2()
    sec_H_teammates()
    print(f'\nALL INDEPENDENT AUDIT CHECKS PASSED in {time.time()-t0:.1f}s')

if __name__=='__main__':
    main()
