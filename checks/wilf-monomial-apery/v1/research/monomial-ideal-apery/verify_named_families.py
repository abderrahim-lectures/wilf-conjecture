#!/usr/bin/env python3
"""Task 4: exact finite tests on named families / witnesses from MEMORY.md
and sources, together with the small-genus census.  Tests:
  - programme identities and completion/Wilf inequality;
  - W0 >= -p_q and W0+p_q >= 0;
  - identity ell(Q_w) = d_q (w >= q-1, q>=2);
  - lifted band-cover monomial ideal S4 checks where the box is feasible;
  - candidate inequalities from transport, recording exact smallest failures.

Exact integer arithmetic only.  Writes certificates/named_families_cert.json.
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from verify_qw_length import beta_table, band_hilbert
from explore_band_monomial import build_band_monomial_ideal

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research', 'bacher-farey'))

def named_semigroups():
    out=[]  # (name, kind, data)
    # ordinary T_{m,1}
    for m in range(2,17):
        S=semigroup_from_generators(list(range(m,2*m)), m)
        assert S['q']==1 and S['ell']==1 and S['W']==0
        out.append(('T_{%d,1}'%m, S))
    for gens,c,name in [
        ([3,4],6,'<3,4>'), ([3,5],8,'<3,5>'), ([5,7],24,'<5,7>_24'),
        ([14,22,23],56,'<14,22,23>_56'), ([16,25,26],64,'<16,25,26>_64'),
        ([17,26,28],68,'<17,26,28>_68'), ([17,27,28],68,'<17,27,28>_68'),
        ([19,26,27],90,'<19,26,27>_90'), ([22,24,27],90,'<22,24,27>_90'),
        ([60,91,94,98],240,'<60,91,94,98>_240'),
        ([4677,5681,5682,5737,5747],52794,'key_lemma_q12_n5'),
    ]:
        out.append((name, semigroup_from_generators(gens,c)))
    # odd-m family
    for m in [19,21,23,25,27,29]:
        out.append(('odd_m_%d'%m, semigroup_from_generators(
            [m,(3*m-5)//2,(3*m-3)//2], 5*m-5)))
    # Delgado even-depth / S_k support-{1,2} family (same families here)
    for k in range(2,7):
        q=2*k; m=k*k+4*k+2; u1=k*k+3*k-2; u2=u1+1
        out.append(('S_k_even_%d'%k, semigroup_from_generators(
            [m,m+u1,m+u2], q*m)))
    # T_k duplication family
    for k in range(2,7):
        out.append(('T_k_dup_%d'%k, semigroup_from_gens_only(
            [4*k,4*k+2,4*k+4,6*k+1,6*k+3])))
    # a_e=2g+1 families
    for m in range(3,10):
        out.append(('ae2g1_m%d'%m, semigroup_from_gens_only(
            [m]+list(range(m+2,2*m+2)))))
    # Bacher huge witnesses from structural exact formulas
    from structural import bacher_minimal_structural
    for name,h,a,b,l,Delta in [
        ('Bacher_18_10',16,19,16,10,[0,1]+[17**i for i in range(1,8)]),
        ('Bacher_78_5',73,79,73,5,[0,1,74,74*74])]:
        r=bacher_minimal_structural(h,a,b,l,Delta)
        out.append((name, dict(m=r['m'], c=r['c'], q=r['q'], rho=r['rho'],
                               e=r['e'], n=r['n'], ell=r['ell'], dq=r['d_q'],
                               p_q=r['p_q'], W0=r['W0'], W=r['W'],
                               P=None, X=None, alpha=None, pj=None, gaps=None,
                               structural=True)))
    return out

def test_candidates(names):
    stats=dict(total=len(names),
               identity_W_fail=0, identity_completion_fail=0,
               wilf_fail=0, completion_fail=0,
               W0_ge_minus_pq_fail=0, W0_plus_pq_neg_fail=0,
               cand_e_ge_s_dq_fail=0, cand_2eell_ge_ndq_fail=0,
               cand_e_ge_dq_half_fail=0, cand_eell_ge_n_dq_fail=0,
               first_failures={})
    rows=[]
    for name,S in names:
        e=S['e']; n=S['n']; ell=S['ell']; q=S['q']; dq=S['dq']; pq=S['p_q']
        W0=S['W0']; W=S['W']; c=S['c']; rho=S['rho']
        # programme identities
        idW = (W == W0 + pq*(ell-q))
        if abs(q)>0:
            idQ = (q*W == ell*W0 - (ell-q)*(n*ell-c))
        else: idQ=True
        if not idW: stats['identity_W_fail']+=1
        if not idQ: stats['identity_completion_fail']+=1
        wilf = (e*ell >= c)
        if not wilf: stats['wilf_fail']+=1
        # completion inequality when n*ell < c
        if n*ell < c:
            comp_ok = (ell*W0 >= (ell-q)*(n*ell-c))
        else:
            comp_ok = True
        assert comp_ok == wilf, (name,S)
        if not comp_ok: stats['completion_fail']+=1
        if W0 < -pq: stats['W0_ge_minus_pq_fail']+=1
        if W0 + pq < 0: stats['W0_plus_pq_neg_fail']+=1
        cans = {
            'e_ge_s_dq': e >= (n-1)*dq,
            '2eell_ge_ndq': 2*e*ell >= n*dq,
            'e_ge_dq_half': 2*e >= dq,
            'eell_ge_ndq': e*ell >= n*dq,
        }
        keys={'e_ge_s_dq':'cand_e_ge_s_dq_fail','2eell_ge_ndq':'cand_2eell_ge_ndq_fail',
              'e_ge_dq_half':'cand_e_ge_dq_half_fail','eell_ge_ndq':'cand_eell_ge_n_dq_fail'}
        for k,ok in cans.items():
            if not ok:
                stats[keys[k]]+=1
                if k not in stats['first_failures']:
                    stats['first_failures'][k]=[name,{x:S.get(x) for x in
                        ('m','c','q','rho','e','n','ell','dq','p_q','W0','W')}]
        rows.append(dict(name=name, m=S['m'], c=c, q=q, rho=rho, e=e, n=n,
                         ell=ell, dq=dq, p_q=pq, W0=W0, W=W,
                         wilf=wilf, W0_ge_minus_pq=(W0>=-pq),
                         W0_plus_pq=(W0+pq),
                         candidates={k:bool(v) for k,v in cans.items()}))
    return stats, rows

def test_qw_and_cover(names):
    stats=dict(qw_checked=0, qw_identity_fail=0,
               cover_checked=0, cover_s4_fail=0,
               cover_collision_cases=0, cover_min_defect=None,
               cover_collision_names=[])
    for name,S in names:
        if S.get('X') is None: continue
        if S['q'] < 2: continue
        beta=beta_table(S)
        for w in sorted(set([S['q']-1, S['q']])):
            hs=band_hilbert(S,w,beta)
            L=sum(hs)
            stats['qw_checked']+=1
            if L != S['dq']:
                stats['qw_identity_fail']+=1
        # band cover if box feasible
        if S['n'] < 2: continue
        s=S['n']-1
        # estimate monomial count up to degree 2q+2
        from math import comb
        est=comb(s+2*S['q']+2, s) if s>0 else 0
        if est > 500000: continue
        A=sorted(set(S['P']) & set(range(S['c'])))
        B=[b for b in A if b != S['m']]
        w=S['q']-1
        B2, gens, tilde = build_band_monomial_ideal(S,w,maxdeg=2*S['q']+2)
        if not is_zero_dimensional(gens,s):
            continue
        ab=pure_bounds(gens,s)
        gmax=[max(g[i] for g in gens) for i in range(s)]
        box=1
        for i in range(s): box *= (gmax[i]+ab[i]+1)
        if box > 200000:
            stats['cover_skipped_box'] = stats.get('cover_skipped_box',0)+1
            continue
        r=verify_S4_monomial(gens,s)
        stats['cover_checked']+=1
        if not (r['thm47_holds'] and r['lem48_holds'] and r['prop410_holds'] and
                (not r['I2_eq_IJ'] or r['prop71_holds'])):
            stats['cover_s4_fail']+=1
        defect=r['ell_R_I']-S['dq']
        assert defect>=0
        if defect>0:
            stats['cover_collision_cases']+=1
            stats['cover_collision_names'].append([name,defect])
        stats['cover_min_defect']=defect if stats['cover_min_defect'] is None else min(stats['cover_min_defect'],defect)
    return stats

def main():
    names=named_semigroups()
    stats, rows = test_candidates(names)
    qwstats = test_qw_and_cover(names)
    cert=dict(description="Named families exact tests",
              candidate_stats=stats, qw_cover_stats=qwstats,
              rows=rows,
              rows_sha256=sha256_json(rows))
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','named_families_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps(stats,indent=1,sort_keys=True))
    print(json.dumps(qwstats,indent=1,sort_keys=True))
    print('rows_sha256',cert['rows_sha256'])
    print('NAMED_FAMILIES_OK')

if __name__=='__main__':
    main()
