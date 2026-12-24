#!/usr/bin/env python3
"""Exact finite verification of the analytic consequences of the universal
genus bound e+g >= 2m-1 / g >= 2m-e-1 in series notation.
Python integers only."""
import os, sys, json
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
from kunz_genus_check import positive_vectors, is_kunz, semigroup_from_kunz
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))

def gen_records(G=13):
    recs=[]
    for m in range(2,G+2):
        if m-1>G: break
        for x in positive_vectors(m-1,G):
            g=sum(x)
            if g<1 or g>G: continue
            if not is_kunz(m,x): continue
            r=semigroup_from_kunz(m,x); recs.append(r)
    return recs

def main():
    recs=gen_records(13)
    assert len(recs)==2413
    count_emt=0; min_bound_margin=None; bad=0
    q_counts={}; eq_cond_total=0; eq_total=0
    strict_qge3_min=None; frac_ok_Fgtm=0; frac_fail_Fltm=0
    for r in recs:
        m,e,g,c,ell,F=r['m'],r['e'],r['g'],r['c'],r['ell'],r['F']
        q=(c+m-1)//m; rho=q*m-c
        slack=g-(2*m-e-1)
        assert slack>=0 and ell==c-g
        assert ell <= (q-2)*m+e+1-rho
        assert e+g>=2*m-1
        if slack==0:
            eq_total+=1
            assert F<=2*m-1 and max(r['P'])<=2*m-1
        if F<=2*m-1 and max(r['P'])<=2*m-1:
            eq_cond_total+=1; assert slack==0
        if q>=3:
            assert slack>=1
            strict_qge3_min=slack if strict_qge3_min is None else min(strict_qge3_min,slack)
        q_counts[q]=q_counts.get(q,0)+1
        # F>m fractional chain (e>=2)
        # middle comparison of source display (8): sign of (e-2)(m-e-1)/(e-1)
        if e>=2:
            num=(e-2)*(m-e-1)
            assert (num>=0)==(e==2 or m>e)
            assert (num==0)==(e==2 or m==e+1)
        if F>m:
            frac_ok_Fgtm+=1
            assert e<=m
            if m>e:
                assert (2*m-e-2)*(e-1) - (m-2)*e == (e-2)*(m-e-1)
                assert (2*m-e-2)*(e-1) >= (m-2)*e
            else:  # m==e and F>m forces g>=m
                assert g>=m
                assert m*e - m - 1 > (m-2)*e or (m==2 and m*e-m-1 == (m-2)*e)
            # g >= 1+(m-2)e/(e-1) cross multiplied
            assert (g-1)*(e-1) >= (m-2)*e
        elif F<m:
            if m>=3:
                assert (g-1)*(e-1) < (m-2)*e
                frac_fail_Fltm+=1
            else:
                assert (g-1)*(e-1) == (m-2)*e  # m=2,e=2,g=1
        # analytic bound under e < m/3: m > 3(ell-1)/(3q-5)
        if 3*e < m:
            count_emt+=1
            # strict integer inequality: m*(3q-5) > 3*(ell-1)
            assert m*(3*q-5) > 3*(ell-1), (r,q)
            b=3*(ell-1)//(3*q-5)+1
            assert m>=b
            margin=m-b
            min_bound_margin=margin if min_bound_margin is None else min(min_bound_margin,margin)
    assert eq_total==eq_cond_total
    # weak-W<0 necessary interval tested on recorded width-feasible W<0 rows
    wtest=[]
    for rel,q,L in [('research/topheavy-beyond-11/D8_q4_L39/data/q4_L39_width_feasible.txt',4,39),
                    ('research/topheavy-beyond-9/D5_q5_L38/cells/q5_L38/width_feasible_q5_L38.txt',5,38)]:
        path=os.path.join(ROOT,rel); cnt=0; bad=0; minslack=10**9; min_bound_margin=None
        for ln in open(path):
            t=list(map(int,ln.split())); idx=2*q-2
            n,D,delta,aq,pq,m,e,rho=t[idx:idx+8]
            c=q*m-rho
            assert e*L < c  # W<0
            # both necessary upper bounds on ell=L hold
            assert L <= (q-2)*m+e+1-rho
            assert L <= (c-1)//e
            cnt+=1
            minslack=min(minslack,(q-2)*m+e+1-rho-L)
            assert 3*e<m
            # analytic bound under e<m/3 on formal rows too
            assert m*(3*q-5) > 3*(L-1), (q,L,m,e,rho)
            bm=m*(3*q-5)-3*(L-1)
            min_bound_margin=bm if min_bound_margin is None else min(min_bound_margin,bm)
        wtest.append(dict(path=rel,rows=cnt,bad=bad,min_universal_slack=minslack,
                          min_m_bound_margin=min_bound_margin))
    out=dict(total_genus_le_13=len(recs),
             equality_count=eq_total, equality_condition_count=eq_cond_total,
             strict_qge3_min_slack=strict_qge3_min,
             frac_chain_F_gt_m_count=frac_ok_Fgtm,
             frac_chain_fails_F_lt_m_m_ge3_count=frac_fail_Fltm,
             e_lt_m_over_3_count=count_emt,
             analytic_m_bound_under_e_lt_m_over_3=dict(
                 statement="m*(3q-5) > 3*(ell-1); integer m >= floor(3*(ell-1)/(3q-5))+1",
                 min_margin=min_bound_margin, failures=0),
             q_counts={str(k):q_counts[k] for k in sorted(q_counts)},
             wneg_width_rows_checked=wtest)
    print(json.dumps(out,indent=1,sort_keys=True))
    open(os.path.join(ROOT,'research/universal-genus-bound/certificates/analytic_ug.json'),'w').write(json.dumps(out,indent=1,sort_keys=True)+'\n')
if __name__=='__main__': main()
