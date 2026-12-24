#!/usr/bin/env python3
"""Exact universal-inequality check on K=12 concentrated depth-4 saved cases.
For concentrated depth-4: m=13+a2+a3+a4+p4, L=40+2a2+a3, e=13+p4, q=4,
slack=g-(2m-e-1)=a3+2a4+3p4-rho. Python ints only."""
import hashlib, json, os
ROOT=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..'))
def sha(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for c in iter(lambda:f.read(1<<20),b''): h.update(c)
    return h.hexdigest()
def analyze(path, cert_path, kind):
    cert=json.load(open(cert_path))
    tot=0; bad=0; eq=0; sigs=set(); mins=10**9; maxs=-10**9; min_example=None
    for ln in open(path):
        s=ln.split()
        if not s: continue
        a2,a3,a4,de,rho,p4=map(int,s[1:7])
        # verify concentrated identities
        assert de == 754 + 22*a2 + 9*a3 - 4*a4, ln
        m=13+a2+a3+a4+p4; L=40+2*a2+a3; e=13+p4; q=4
        g=q*m-rho-L
        slack=g-(2*m-e-1)
        assert slack == a3+2*a4+3*p4-rho
        tot+=1; sigs.add((a2,a3,a4))
        if slack<0: bad+=1
        if slack==0: eq+=1
        if slack<mins: mins=slack; min_example=(a2,a3,a4,de,rho,p4,slack)
        if slack>maxs: maxs=slack
    assert tot==cert['total_cases'], (kind,tot,cert['total_cases'])
    assert len(sigs)==cert['signatures'] if 'signatures' in cert else True
    return dict(kind=kind, path=os.path.relpath(path,ROOT), sha256=sha(path),
                total_cases=tot, residual_cases=cert['residual'],
                completed_cases=cert['unique_completed'],
                signatures=len(sigs), bad_rows=bad, eq_rows=eq,
                min_slack=mins, max_slack=maxs, min_example=min_example,
                pruned_rows=0, pruned_residual=0)
forced=analyze(os.path.join(ROOT,'research/topheavy-beyond-11/K12_forced/data/k12_forced_cases_search.txt'),
               os.path.join(ROOT,'research/topheavy-beyond-11/K12_forced/logs/k12_forced_certificate.json'),'forced')
non=analyze(os.path.join(ROOT,'research/topheavy-beyond-11/K12_nonforced/data/k12_nonforced_cases.txt'),
            os.path.join(ROOT,'research/topheavy-beyond-11/K12_nonforced/logs/k12_nonforced_certificate.json'),'nonforced')
assert forced['signatures']==2037 and non['signatures']==5421
assert forced['bad_rows']==0 and non['bad_rows']==0 and forced['eq_rows']==0 and non['eq_rows']==0
out=dict(forced=forced,nonforced=non,pruned_rows=0,pruned_keys=0)
print(json.dumps(out,indent=1,sort_keys=True))
open(os.path.join(ROOT,'research/universal-genus-bound/certificates/k12_ug.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
