#!/usr/bin/env python3
"""Exact integration check of the universal cut g >= 2m-e-1 into the
row-level Hilbert/Macaulay LP models (sharpened/width) and the integer
signature-row relaxation.  Python ints only; all LP statements are exact
constant-row statements (no floating point)."""
import os, sys, json
ROOT=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..'))
D5=os.path.join(ROOT,'research','topheavy-beyond-9','D5_q5_L38','scripts')
sys.path.insert(0,D5)
import analytic_core as ac

def rows_keys(path,q,L):
    rows=0; bad=0; eq=0; keys=set(); badkeys=set(); min_slack=10**18
    for ln in open(path):
        t=ln.split()
        if len(t)<2*q+6: continue
        t=list(map(int,t))
        L0=t[0]; assert L0==L
        idx=2*q-2
        n,D,delta,aq,pq,m,e,rho=t[idx:idx+8]
        key=(tuple(t[1:q]),tuple(t[q:2*q-2]),aq)
        slack=(q-2)*m+e+1-rho-L
        rows+=1; keys.add(key)
        if slack<0: bad+=1; badkeys.add(key)
        elif slack==0: eq+=1
        if slack<min_slack: min_slack=slack
    return dict(path=os.path.relpath(path,ROOT),rows=rows,bad_rows=bad,eq_rows=eq,
                keys=len(keys),bad_keys=len(badkeys),min_slack=min_slack,
                pruned_rows=bad,pruned_keys=len(badkeys))

def test_constant_row():
    """Exact Farkas certificate when the universal constant row is violated:
    a zero-coefficient row 0<=slack with slack<0 is infeasible with dual z=1."""
    q=4; alpha=(4,5,13); p=(5,0,0); aq=26; m=49; rho=0; L=39
    model=ac.build_model(q,alpha,p,aq,m,rho,sharpen=True)
    # choose artificial violating slack to exercise the exact checker
    slack=-1
    model2=dict(model)
    model2['row_labels']=list(model['row_labels'])+[('UG',)]
    model2['row_ub']=list(model['row_ub'])+[slack]
    model2['rows_data']=list(model['rows_data'])+[{}]
    y=[0]*model2['meq']; z={len(model2['rows_data'])-1:ac.F(1)}
    ok,rhs=ac.exact_check_cert(model2,y,z)
    assert ok and rhs==-1
    # on a real row slack>=0 the added row is satisfied by every x>=0:
    real_slack=(q-2)*m+sum(p)+1-rho-L
    assert real_slack>=0
    return dict(violating_row_cert_ok=bool(ok),rhs=int(rhs) if rhs.denominator==1 else str(rhs),real_slack=real_slack)

def main():
    cells=[]
    specs=[
      ('q4_L39_lp_surv','research/topheavy-beyond-11/D8_q4_L39/data/q4_L39_lp_surv.txt',4,39),
      ('q4_L39_sharp_feas','research/topheavy-beyond-11/D8_q4_L39/data/q4_L39_sharp_feasible.txt',4,39),
      ('q4_L39_width_feas','research/topheavy-beyond-11/D8_q4_L39/data/q4_L39_width_feasible.txt',4,39),
      ('q5_L38_lp_surv','research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/sigs_q5_L38_lp_surv.txt',5,38),
      ('q5_L38_sharp_feas','research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/sharp_feasible_q5_L38.txt',5,38),
      ('q5_L38_width_feas','research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/width_feasible_q5_L38.txt',5,38),
      ('q6_L41_lp_surv','research/topheavy-beyond-9/D6/cells/q6_L41/sigs_q6_L41_lp_surv.txt',6,41),
      ('q6_L41_width_feas','research/topheavy-beyond-9/D6/cells/q6_L41/width_feasible_q6_L41.txt',6,41),
    ]
    for name,rel,q,L in specs:
        p=os.path.join(ROOT,rel)
        if os.path.exists(p): cells.append((name,rows_keys(p,q,L)))
        else: cells.append((name,None))
    # q5 L38 historical residual concatenation of chunks 159..928
    ch=os.path.join(ROOT,'research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/search_chunks')
    rows=bad=0; keys=set(); badkeys=set(); mins=10**18
    for i in range(159,929):
        p=os.path.join(ch,'chunk_%03d.txt'%i)
        for ln in open(p):
            t=list(map(int,ln.split())); idx=8
            n,D,delta,aq,pq,m,e,rho=t[idx:idx+8]
            key=(tuple(t[1:5]),tuple(t[5:8]),aq); slack=3*m+e+1-rho-38
            rows+=1; keys.add(key)
            if slack<0: bad+=1; badkeys.add(key)
            mins=min(mins,slack)
    single_row_cert=test_constant_row()
    out=dict(cells=cells, q5_L38_historical_residual_159_928=dict(
             rows=rows,bad_rows=bad,eq_rows=0,keys=len(keys),bad_keys=len(badkeys),
             min_slack=mins,pruned_rows=bad,pruned_keys=len(badkeys)),
             single_row_constant_lp_certificate=single_row_cert,
             summary=dict(total_files_checked=len(cells),total_pruned_rows=sum(c[1]['pruned_rows'] for c in cells if c[1]),
                          total_pruned_keys=sum(c[1]['pruned_keys'] for c in cells if c[1])))
    print(json.dumps(out,indent=1,sort_keys=True))
    open(os.path.join(ROOT,'research/universal-genus-bound/certificates/lp_integration_ug.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
if __name__=='__main__': main()
