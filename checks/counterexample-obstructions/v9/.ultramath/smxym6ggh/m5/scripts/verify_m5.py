#!/usr/bin/env python3
"""Single reproduction/verification command for member m5 (direction d8).

Runs:
  1. exact kill of the two t=27 non-k5 small-q survivors;
  2. exact live-survivor settlement for t=27,28,29 (272 saved CNFs re-solved);
  3. raw Apéry-set verification of the constructed sharpness witnesses
     (t=27 worst cycle-bound row, m=33, D=2m/3-1=21, W=447+rho);
  4. raw Apéry-set verification of the 9 constructed q=9,p_q=1,Delta=41
     numerical semigroups.

Exact Python integers and exact CNF SAT only; no floating point.
"""
import os, sys, json, subprocess, hashlib

HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.join(HERE,'..')

def raw_verify_levels(m, rho, q, lev):
    """Independent raw numerical-semigroup verification from level vector
    l_1..l_{m-1} (lev[r] = level of residue r). Returns invariants."""
    assert len(lev)==m-1 and all(isinstance(x,int) for x in lev)
    rstar=m-1-rho
    eps=[0]*m
    for r in range(1,m):
        eps[r]=1 if r>rstar else 0
    assert 0<=rho<=m-2 and rstar>=1
    assert 1 <= lev[rstar-1] <= q and lev[rstar-1]==q
    k=[0]*m
    for r in range(1,m):
        assert 1+eps[r] <= lev[r-1] <= q, (r,lev[r-1],eps[r],q)
        k[r]=lev[r-1]-eps[r]
        assert k[r]>=1
    # Kunz inequalities (closure of the Apéry set)
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            delta=1 if r+s>=m else 0
            assert k[t] <= k[r]+k[s]+delta, (r,s,t,k[r],k[s],k[t])
    w=[0]+[r+m*k[r] for r in range(1,m)]
    c=max(w[r]-m for r in range(1,m))+1
    assert c==q*m-rho, (c,q*m-rho)
    g=sum(k[1:])
    ell=c-g
    assert ell==q+sum(q-lev[r-1] for r in range(1,m))
    # primitives / decomposability from actual Apéry values w
    prim=[]
    for t in range(1,m):
        dec=False
        for r in range(1,m):
            for s in range(r,m):
                if (r+s)%m==t and w[r]+w[s]==w[t]:
                    dec=True; break
            if dec: break
        if not dec: prim.append(t)
    e=1+len(prim)
    D=m-e
    W=e*ell-c
    Delta=ell-q
    assert W == m*Delta + rho - D*(q+Delta)
    pq=sum(1 for t in prim if lev[t-1]==q)
    return dict(m=m,rho=rho,q=q,c=c,g=g,ell=ell,e=e,D=D,W=W,Delta=Delta,
                pq=pq,prim=prim,lev=list(lev))

def main():
    print("=== 1. t=27 survivor exact verifier")
    r=subprocess.run([sys.executable, os.path.join(HERE,'verify_t27_survivors.py')],
                     capture_output=True,text=True)
    print(r.stdout.strip().splitlines()[-1])
    assert r.returncode==0 and 'ALL T27 SURVIVOR CHECKS PASSED' in r.stdout, r.stderr
    print("=== 2. live survivor settlement t=27,28,29")
    r=subprocess.run([sys.executable, os.path.join(HERE,'verify_live_settle.py')],
                     capture_output=True,text=True)
    print(r.stdout.strip())
    assert r.returncode==0 and 'ALL LIVE SETTLEMENT CHECKS PASSED' in r.stdout, r.stderr
    print("=== 3. constructed sharpness witnesses for t=27")
    wits=json.load(open(os.path.join(ROOT,'certs','t27_worst_witness.json')))
    assert len(wits)==3
    t=27; m=33; q=41; A=(1,2); mu=(2,)*10+(1,)*10
    for wit in wits:
        res=raw_verify_levels(m,wit['rho'],q,wit['lev'])
        assert res['Delta']==2*q+t, res['Delta']
        # verify positive deficit multiset (zeros fill remaining residues)
        deficits=sorted(q-res['lev'][r-1] for r in range(1,m))
        pos=[d for d in deficits if d>0]
        assert pos==sorted([q-a for a in A]+list(mu)), (pos, sorted([q-a for a in A]+list(mu)))
        assert deficits.count(0)==m-1-len(pos)
        assert res['D']==2*m//3-1==21, res['D']
        assert res['W']==m*t//3+3*q+t+wit['rho'], res['W']
        for key in ('e','D','W','c','ell','g','prim','lev'):
            assert wit[key]==res[key], (key,wit[key],res[key])
    print(f"OK 3 sharpness witnesses t=27, m=33, D=21, W=447+rho (raw verified)")
    print("=== 4. constructed q=9, p_q=1, Delta=41 semigroups")
    ex=json.load(open(os.path.join(ROOT,'certs','q9_delta41_examples.json')))
    assert len(ex)==9
    best=None
    for exi in ex:
        lv=exi['lev']
        if len(lv)==exi['m'] and lv[0]==0: lv=lv[1:]
        res=raw_verify_levels(exi['m'],exi['rho'],9,lv)
        assert res['Delta']==41
        assert res['pq']==1
        assert res['W']>0
        for key in ('e','D','W','c','ell','g','prim'):
            assert exi[key]==res[key], (key,exi[key],res[key])
        if best is None or res['W']<best: best=res['W']
    print(f"OK 9 explicit q=9,p_q=1,Delta=41 semigroups, all W>0; min W={best}")
    print("ALL M5 ADVERSARIAL CHECKS PASSED")

if __name__=='__main__':
    main()
