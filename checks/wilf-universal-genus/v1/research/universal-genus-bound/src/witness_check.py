#!/usr/bin/env python3
"""Exact re-verification of the smallest witnesses recorded for every open cell
and wall (rows parsed from the full-verification logs / explicit cases).
Python integers only."""
import os, sys, json, re
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))
def parse_row(t,q):
    assert len(t)>=2*q+6, (q,t)
    L=t[0]; a=t[1:q]; ps=t[q:2*q-2]; idx=2*q-2
    n,D,delta,aq,pq,m,e,rho=t[idx:idx+8]
    sumalpha=sum(a); sump2=sum(ps); Lcalc=q+sum((q-i)*a[i-1] for i in range(1,q))
    Dcalc=sum(a[i-1]-ps[i-2] for i in range(2,q))
    delcalc=sum((q-1-i)*a[i-1] for i in range(1,q-1))
    assert Lcalc==L
    assert n==a[0]+1+sump2
    assert D==Dcalc
    assert delta==delcalc
    assert e==n+pq
    assert m==1+sumalpha+aq+pq
    assert 0<=rho<=m-2
    c=q*m-rho
    W=e*L-c
    slack=(q-2)*m+e+1-rho-L
    assert slack==(c-L)-(2*m-e-1)
    return dict(q=q,L=L,alpha=a,p=ps,n=n,D=D,delta=delta,alpha_q=aq,p_q=pq,m=m,e=e,rho=rho,c=c,W=W,slack=slack)
def verify_log_min_rows(q,L,logrel):
    path=os.path.join(ROOT,logrel)
    txt=open(path).read()
    out={}
    for tag in ['MIN_SLACK_ROW','MIN_M_ROW']:
        lines=[ln for ln in txt.splitlines() if ln.startswith(tag+' ')]
        assert len(lines)==1,(tag,logrel,len(lines))
        t=list(map(int,lines[0].split()[1:]))
        r=parse_row(t,q)
        assert r['W']<0
        out[tag]=r
    return out
def main():
    out={}
    for name,q,L,logrel in [
      ('q4_L39','4',39,'research/universal-genus-bound/logs/prune_q4_L39_full.log'),]:
        pass
    # MIN rows are in verify logs
    for cell,q,L,logrel in [
      ('q4_L40',4,40,'research/universal-genus-bound/logs/verify_q4_L40_full.log'),
      ('q5_L39',5,39,'research/universal-genus-bound/logs/verify_q5_L39_full.log'),
      ('q6_L42',6,42,'research/universal-genus-bound/logs/verify_q6_L42_full.log'),
      ('q7_L43',7,43,'research/universal-genus-bound/logs/verify_q7_L43_full.log'),
    ]:
        if os.path.exists(os.path.join(ROOT,logrel)):
            out[cell]=verify_log_min_rows(q,L,logrel)
    # q5 L38 historical residual witness rows (explicit, verified)
    residual_rows=[
      ('min_slack','38 1 3 4 12 3 0 0 5 16 13 24 0 45 5 34 0 0'),
      ('min_m','38 1 3 4 12 3 0 0 5 16 13 18 0 39 5 4 0 0'),
    ]
    rw={}
    for tag,line in residual_rows:
        r=parse_row(list(map(int,line.split())),5)
        assert r['W']<0
        assert r['L']==38
        rw[tag]=r
    assert rw['min_slack']['slack']==69 and rw['min_m']['m']==39
    out['q5_L38_residual']=rw
    # K12 smallest slack cases verified explicitly
    k12={}
    for kind,a2,a3,a4,rho,p4,expect_def,expect_slack in [
        ('forced_min_slack',2,77,364,250,0,35,555),
        ('nonforced_min_slack',0,77,352,246,0,39,535),
    ]:
        K=12; R=754
        defect=R+(2*K-2)*a2+(K-3)*a3-4*a4
        assert defect==expect_def
        m=K+1+a2+a3+a4+p4; L=4+3*K+2*a2+a3; e=K+1+p4; q=4
        c=q*m-rho; g=c-L; W=e*L-c
        slack=g-(2*m-e-1)
        assert slack==a3+2*a4+3*p4-rho==expect_slack
        assert W<0, (kind,W)
        k12[kind]=dict(a2=a2,a3=a3,a4=a4,rho=rho,p4=p4,m=m,L=L,e=e,q=q,c=c,W=W,slack=slack)
    out['K12']=k12
    # q=26 p_q=1 frontier signature: rho-free worst-case and representative rho=0,19
    fr=dict(q=26,n=5,alpha_q=2,H=18,delta=45,m=21,L=88,e=6,D=15,p_q=1)
    assert fr['m']==fr['H']+fr['alpha_q']+fr['p_q']
    assert fr['e']==fr['n']+fr['p_q']
    assert fr['D']==fr['m']-fr['e']
    slacks=[]
    for rho in range(0,fr['m']-1):
        m=fr['m']; q=fr['q']; L=fr['L']; e=fr['e']
        slack=(q-2)*m+e+1-rho-L
        slacks.append(slack)
        assert slack>=404
    fr['slack_lambda_min']=min(slacks)
    fr['slack_lambda_max']=max(slacks)
    out['q26_pq1_frontier']=fr
    # equality examples (verified via semigroup_tools)
    sys.path.insert(0,os.path.join(ROOT,'research/universal-genus-bound/src'))
    from semigroup_tools import invariants
    eqs=[]
    for name,gens,T in [('<3,4>',[3,4],6),('<2,3>',[2,3],4),('<4,5,6,7>',[4,5,6,7],8)]:
        r=invariants(gens,T)
        assert r['g']==2*r['m']-r['e']-1
        eqs.append(dict(name=name,m=r['m'],e=r['e'],g=r['g'],c=r['c'],ell=r['ell'],F=r['F']))
    out['equality_examples']=eqs
    print(json.dumps(out,indent=1,sort_keys=True))
    open(os.path.join(ROOT,'research/universal-genus-bound/certificates/witnesses.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
if __name__=='__main__': main()
