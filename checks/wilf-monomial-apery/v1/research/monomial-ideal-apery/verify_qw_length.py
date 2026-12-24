#!/usr/bin/env python3
"""Exact verification of the cumulative Apéry quotient length identity
  ell(Q_w) = d_q  for every w >= q-1,
and the general band-length formula, on ALL numerical semigroups of genus <= 13.
Also checks the identity directly from the semigroup-ring monomial basis on all
genus <= 8 semigroups (and samples at higher genus).

Exact integer arithmetic only.
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *

HERE = os.path.dirname(os.path.abspath(__file__))

def beta_table(S):
    """Compute beta_{j,r} (r>=2) for X_j (j<q) and X_q\\P from B=A\\{m} sumsets.
    Returns beta dict (j,r)->count, checked completeness against alpha/p."""
    m=S['m']; c=S['c']; q=S['q']; rho=S['rho']; inS=make_inS(S)
    A=sorted(set(S['P']) & set(range(c)))
    B=[b for b in A if b != m]
    X=S['X']
    if B:
        sums=[set() for _ in range(q+1)]; sums[0]={0}
        for r in range(1,q+1):
            sums[r]={x+b for x in sums[r-1] for b in B}
    else:
        sums=[set() for _ in range(q+1)]; sums[0]={0}
    beta={}
    # X levels: all Apéry elements partitioned; assign X_j for j<=q-1; X_q\P for j=q
    Pset=set(S['P'])
    maxlevel=q
    for x in X:
        if x==0: continue
        # level: I_j=[j*m-rho,(j+1)m-rho) for j=0..q
        j=None
        for jj in range(0,q+1):
            lo=jj*m-rho; hi=(jj+1)*m-rho
            if lo<=x<hi: j=jj; break
        if j is None:
            raise AssertionError(("level missing", S['gaps'], x))
        if j==q and x in Pset:
            continue  # P_q not in alpha_q/beta
        if j==0 and x==0: continue
        # find minimal r>=2 with x in sums[r]; if primitive (r=1) and j>=2: it contributes p_j not beta
        if j==1:
            # X_1 elements are primitives; no beta r>=2 expected
            continue
        found=None
        for r in range(2,q+1):
            if x in sums[r]:
                found=r; break
        if found is None:
            # could be primitive at level >=2: then x in P_j (counted in p_j)
            if x in Pset and j<=q-1:
                continue
            raise AssertionError(("no minimal B-length", S['gaps'], j, x, S['P']))
        beta[(j,found)] = beta.get((j,found),0)+1
    return beta

def band_hilbert(S, w, beta):
    q=S['q']
    h0=1
    if q == 1:
        # ordinary semigroup: A=P cap L = empty, Q_w = K[U]/(U) = K
        return [1]+[0]*(q+1)
    h1=sum(S['pj'][j] for j in range(1, min(w, q-1)+1))-1
    hs=[h0,h1]
    for r in range(2, q+2):
        val=sum(beta.get((j,r),0) for j in range(r, min(q,r+w-1)+1))
        hs.append(val)
    return hs

def direct_qw_hilbert(S, w, maxdeg=None):
    """Direct monomial-basis Hilbert function of Q_w in R=K[t^b u]."""
    m=S['m']; rho=S['rho']; q=S['q']; c=S['c']
    inS=make_inS(S)
    A=sorted(set(S['P']) & set(range(c)))
    Atilde=[0]+A
    if maxdeg is None: maxdeg=q+2
    tilde=[set() for _ in range(maxdeg+1)]; tilde[0]={0}
    for r in range(1,maxdeg+1):
        tilde[r]={x+b for x in tilde[r-1] for b in Atilde}
    rA=[set() for _ in range(maxdeg+1)]; rA[0]={0}
    for r in range(1,maxdeg+1):
        rA[r]={x+b for x in rA[r-1] for b in A}
    hist=[]
    for r in range(maxdeg+1):
        if r==0:
            hist.append(1); continue
        cnt=0
        for nu in rA[r]:
            if nu in tilde[r-1]: continue
            if inS(nu-m): continue
            if nu >= (r+w)*m-rho: continue
            cnt+=1
        hist.append(cnt)
    return hist

def main():
    levels, counts = enumerate_numerical_semigroups_by_genus(13)
    total=0; beta_checked=0
    stats=dict(total_semigroups=0, length_identity_verified=0,
               wq_minus1_identity=0, wq_identity=0,
               direct_check_count=0, direct_check_all_ok=True,
               max_degree=0, min_L_over_dq_check=None)
    records=[]
    for g in range(1,14):
        for gaps in levels[g]:
            S=semigroup_from_gaps(gaps)
            total+=1
            q=S['q']; dq=S['dq']
            beta=beta_table(S)
            # check beta sums recover alpha_j-p_j for j=2..q-1 and alpha_q
            for j in range(2,q):
                bsum=sum(v for (jj,r),v in beta.items() if jj==j)
                assert bsum==S['alpha'][j]-S['pj'][j], (gaps,j,bsum,S['alpha'],S['pj'],beta)
            bq=sum(v for (jj,r),v in beta.items() if jj==q)
            assert bq==S['alpha'][q], (gaps,bq,S['alpha'][q],beta)
            beta_checked+=1
            # genuine w: Q_w only defined for w>=1; for q=1? q>=1; A maybe {m}, B empty
            ws=sorted(set([max(1,q-1), q]))
            for w in ws:
                hs=band_hilbert(S,w,beta)
                # formula zero beyond max(q,w?); h degree maybe up to q
                L=sum(hs)
                if q >= 2:
                    assert L==dq, (gaps,w,q,dq,hs,beta)
                    stats['length_identity_verified']+=1
                    if w==q-1: stats['wq_minus1_identity']+=1
                    if w==q: stats['wq_identity']+=1
                else:
                    assert L==1
            # Direct monomial-basis check for genus <= 8 (all) plus deterministic sample
            if g<=8 or (S['m']<=8 and S['q']<=6 and S['n']<=4):
                for w in ws:
                    hd=direct_qw_hilbert(S,w,maxdeg=S['q']+2)
                    hb=band_hilbert(S,w,beta)+[0]*(len(hd)-len(band_hilbert(S,w,beta)))
                    hb=hb[:len(hd)]
                    stats['direct_check_count']+=1
                    if hd!=hb:
                        stats['direct_check_all_ok']=False
                        raise AssertionError(("direct mismatch",gaps,w,hd,hb))
                    # so the direct Q_w length decreases to d_q by w>=q-1
                    if S['q']>=2 and w>=S['q']-1:
                        assert sum(hd)==dq
            records.append((g,S['m'],S['c'],S['q'],S['n'],S['e'],S['ell'],S['dq'],S['p_q']))
            stats['max_degree']=max(stats['max_degree'],max(ws))
    stats['total_semigroups']=total
    stats['beta_checked']=beta_checked
    # genus counts
    cert=dict(genus_counts=counts, stats=stats,
              records_count=len(records), records_sha256=sha256_json(records))
    os.makedirs(os.path.join(HERE,'certificates'),exist_ok=True)
    with open(os.path.join(HERE,'certificates','qw_length_cert.json'),'w') as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print(json.dumps(stats,indent=1,sort_keys=True))
    print('records_sha256',cert['records_sha256'])
    print('QW_LENGTH_OK')

if __name__=='__main__':
    main()
