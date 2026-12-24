#!/usr/bin/env python3
"""Positive/negative controls for the universal-inequality row filter.
Exact Python integers only."""
import os, sys, json, subprocess, tempfile
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))
# Negative control: a formal-format row satisfying every printed identity but
# violating the universal cut. q=4,L=40, alpha=(11,1,1), p2=p3=0, n=12,
# D=2, delta=23, alpha_q=6, p_q=0, m=20, e=12, rho=18.
neg='40 11 1 1 0 0 12 2 23 6 0 20 12 18 0 0'
# Positive control: the actual minimum-slack q=4 L=40 signature row (slack=35).
pos='40 2 5 20 2 0 5 23 9 38 0 66 5 63 0 0'
def parse(t,q):
    t=list(map(int,t.split())); L=t[0]; a=t[1:q]; ps=t[q:2*q-2]; idx=2*q-2
    n,D,delta,aq,pq,m,e,rho=t[idx:idx+8]
    assert L==q+sum((q-i)*a[i-1] for i in range(1,q))
    assert n==a[0]+1+sum(ps) and e==n+pq
    assert m==1+sum(a)+aq+pq
    assert D==sum(a[i-1]-ps[i-2] for i in range(2,q))
    assert delta==sum((q-1-i)*a[i-1] for i in range(1,q-1))
    slack=(q-2)*m+e+1-rho-L
    return dict(L=L,a=a,ps=ps,n=n,D=D,delta=delta,aq=aq,pq=pq,m=m,e=e,rho=rho,slack=slack)
def main():
    rn=parse(neg,4); rp=parse(pos,4)
    assert rn['slack']==-5 and rp['slack']==35
    # run C++ row_prune on temp control file
    rpbin=os.path.join(HERE,'row_prune')
    if not os.path.exists(rpbin):
        raise SystemExit('row_prune binary missing')
    with tempfile.NamedTemporaryFile('w',delete=False) as f:
        f.write(neg+'\n'+pos+'\n'); fn=f.name
    res=subprocess.run([rpbin,'4','40','-','-'],stdin=open(fn),capture_output=True,text=True)
    os.unlink(fn)
    assert res.returncode==0, res.stderr
    line=res.stdout.strip()
    assert 'rows=2' in line and 'bad_rows=1' in line and 'keys=2' in line and 'bad_keys=1' in line, line
    out=dict(negative_control=dict(row=neg,slack=rn['slack']),
             positive_control=dict(row=pos,slack=rp['slack']),
             row_prune_output=line,status='filter_detects_negative_control')
    print(json.dumps(out,indent=1,sort_keys=True))
    open(os.path.join(ROOT,'research/universal-genus-bound/certificates/controls_ug.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
if __name__=='__main__': main()
