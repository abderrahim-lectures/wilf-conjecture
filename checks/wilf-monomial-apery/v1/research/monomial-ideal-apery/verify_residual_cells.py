#!/usr/bin/env python3
"""Task 4: exact finite tests on residual / top-heavy formal rows in
axiom-path/axiom-path.json (identified by open nodes).
1. Open node open_tb9_q5_L38_residual: the 30,425 width-feasible q=5, |L|=38
   top-heavy signature rows in research/topheavy-beyond-9/D5_q5_L38/cells/
   q5_L38/width_feasible_q5_L38.txt (schema documented by parse_row in
   research/topheavy-beyond-9/D5_q5_L38/scripts/analytic_core.py).
2. Open node ex_m8_pq1_formal_frontier: exact formal frontier tuple
   (q,n,alpha_q,H,delta,m,e,|L|,D,A0,B0,p_q,B,rho range) at q=26,p_q=1.
These rows are formal signatures under necessary relaxations, not claimed
realisable semigroups; a failure is an exact obstruction to proving the
inequality from the relaxation, not a semigroup counterexample.

Exact integer arithmetic only.  Writes certificates/residual_cells_cert.json.
"""
import os, sys, json, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import sha256_json

HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..'))
Q5FILE=os.path.join(REPO,'research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/width_feasible_q5_L38.txt')
EXPECTED_SHA='a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6'

CANDIDATES=['e>=s*dq','e>=dq/2','2*e*L>=n*dq','e*L>=n*dq','e*L>=c',
            'completion_ok','W>0','W0>=-pq','W0+pq>=0','dq>=n',
            'e*L>=(n-1)*dq','e>=s*dq_over_? no']

def parse_q5_row(r):
    q=5; L=r[0]; al=r[1:q]; ps=r[q:2*q-2]; idx=2*q-2
    n,D,delta,aq,pq,m,e,rho=r[idx:idx+8]
    p=(al[0]+1,)+tuple(ps)
    dq=m-pq; c=q*m-rho; W0=n*L-q*dq+rho; W=e*L-c
    return dict(L=L, alpha=list(al), p=list(p), n=n, D=D, delta=delta,
                aq=aq, pq=pq, m=m, e=e, rho=rho, dq=dq, c=c, W0=W0, W=W,
                ell=L)

def eval_candidates(d):
    L=d['ell']; q=d.get('q',5); n=d['n']; e=d['e']; dq=d['dq']; pq=d['pq']
    c=d['c']; W0=d['W0']; W=d['W']; rho=d['rho']
    comp = (L*W0 >= (L-q)*(n*L-c)) if n*L < c else True
    return {
        'e>=s*dq': e >= (n-1)*dq,
        'e>=dq/2': 2*e >= dq,
        '2*e*L>=n*dq': 2*e*L >= n*dq,
        'e*L>=n*dq': e*L >= n*dq,
        'e*L>=c': e*L >= c,
        'completion_ok': bool(comp),
        'W>0': W>0,
        'W0>=-pq': W0 >= -pq,
        'W0+pq>=0': W0 + pq >= 0,
        'dq>=n': dq >= n,
        'e*L>=(n-1)*dq': e*L >= (n-1)*dq,
    }

def test_q5():
    raw=open(Q5FILE,'rb').read()
    sha=hashlib.sha256(raw).hexdigest()
    assert sha==EXPECTED_SHA, sha
    rows=[list(map(int,l.split())) for l in raw.decode().splitlines() if l.strip()]
    assert all(len(r)==18 for r in rows)
    fails={k:0 for k in eval_candidates(parse_q5_row(rows[0]))}
    first={}
    minW=None; maxW=None; minW0=None; maxW0=None
    recs=[]
    for r in rows:
        d=parse_q5_row(r); assert set(d['p'])==set(d['p'])
        assert sum(d['p'])==d['n'], (r,d)
        assert d['W']==d['W0']+d['pq']*(d['L']-5), (r,d)
        ev=eval_candidates(d)
        if minW is None or d['W']<minW: minW=d['W']
        if maxW is None or d['W']>maxW: maxW=d['W']
        if minW0 is None or d['W0']<minW0: minW0=d['W0']
        if maxW0 is None or d['W0']>maxW0: maxW0=d['W0']
        for k,v in ev.items():
            if not v:
                fails[k]+=1
                if k not in first:
                    first[k]=dict(row=r, **d)
        recs.append((d['m'],d['e'],d['n'],d['dq'],d['pq'],d['rho'],d['W0'],d['W']))
    return dict(file=os.path.relpath(Q5FILE,REPO), sha256=sha, rows=len(rows),
                minW=minW, maxW=maxW, minW0=minW0, maxW0=maxW0,
                failures=fails, first_failures=first,
                records_sha256=sha256_json(recs))

def test_formal_q26():
    # exact formal frontier tuple from ex_m8_pq1_formal_frontier
    q=26; n=5; aq=2; H=18; delta=45; m=21; e=6; L=88; D=13
    A0=80; B0=10; pmin=0; pmax=1; pq=1; A=18; B=-35
    assert A0==(q-n)*D+q*aq-n*(n-1+delta)
    assert B0==(q-1)*D-(n+aq)*delta
    assert pq in (pmin,pmax)
    dq=m-pq; c=q*m-A  # Wait B=-35 is complement? check: statement gives W(S)=rho-18
    # From report: rho in [0,17]; W(S)=rho-18<0, W(T)=rho+35>0.
    # Also W(S)=e*L-c -> c=e*L-W=6*88-(rho-18)=546-rho.
    # q*m=546 indeed 26*21=546. So c=qm-rho. Good; A=18? rho=A? At rho?
    # Statement: A=18,B=-35; rho in [0,17].
    fails={k:0 for k in ['e>=s*dq','e>=dq/2','2*e*L>=n*dq','e*L>=n*dq',
                         'e*L>=c','completion_ok','W>0','W0>=-pq',
                         'W0+pq>=0','dq>=n','e*L>=(n-1)*dq']}
    first={}; rows_out=[]
    for rho in range(0,18):
        W0=n*L-q*dq+rho  # = rho-80
        W=W0+pq*(L-q)    # = rho-18
        c=q*m-rho
        assert W==e*L-c==rho-18
        assert W0==rho-80
        d=dict(q=q,n=n,aq=aq,m=m,e=e,ell=L,dq=dq,pq=pq,rho=rho,c=c,W0=W0,W=W,
               H=H,delta=delta,D=D,A0=A0,B0=B0,A=A,B=B)
        ev=eval_candidates(d)
        for k,v in ev.items():
            if not v:
                fails[k]+=1
                if k not in first: first[k]=d
        rows_out.append((rho,W0,W,e,dq,n,L,c))
    return dict(source_node='ex_m8_pq1_formal_frontier',
                parameters=dict(q=q,n=n,alpha_q=aq,H=H,delta=delta,m=m,e=e,
                                ell=L,D=D,A0=A0,B0=B0,pmin=pmin,pmax=pmax,pq=pq,
                                A=A,B=B,rho_range=[0,17]),
                rows=rows_out, failures=fails, first_failures=first)

def main():
    res=dict(description="Residual/top-heavy formal cell tests",
             q5_L38=test_q5(), formal_q26_pq1=test_formal_q26())
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','residual_cells_cert.json'),'w') as f:
        json.dump(res,f,indent=1,sort_keys=True)
    print(json.dumps({k:v for k,v in res['q5_L38'].items() if k not in ('first_failures',)},
                     indent=1,sort_keys=True))
    print('q5 first failure keys', list(res['q5_L38']['first_failures'].keys()))
    print('q26 failures', json.dumps(res['formal_q26_pq1']['failures'],indent=1,sort_keys=True))
    print('RESIDUAL_CELLS_OK')

if __name__=='__main__':
    main()
