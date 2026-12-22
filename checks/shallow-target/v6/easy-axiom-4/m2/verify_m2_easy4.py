#!/usr/bin/env python3
"""Standalone exact verifier for member m2 (swarm smxyihfw5, Easy-axiom IV).

All arithmetic is Python integer arithmetic. No floating point is used.
It certifies:
  1. identities and the ideal Apéry injection bound m-r <= (e-1)*eta;
  2. the eta=1 restricted-H theorem on exhaustive q=2 boxes and deterministic
     random semigroups/ideals;
  3. sharp equality families H-margin=2 and the S4 boundary pair;
  4. structured q>=3 eta=1 checks.
Writes m2_certificate.json and prints a PASS line.
"""
import json, random, itertools
import semigroup_tools as st

cert = {"checks": {}, "examples": {}}

def bit_patterns(n):
    for mask in range(1 << n):
        yield [(mask >> i) & 1 for i in range(n)]

def check_identities(sd, idat):
    e=sd['e']; ell=sd['ell']; W=sd['W']; c=sd['c']
    r=idat['r']; delta=idat['delta']; alpha=idat['alpha']; eta=idat['eta']
    slack=idat['slack']; Hm=idat['Hm']; Gm=idat['Gm']
    # equivalent node-3 forms
    assert slack == 2*r*ell + 2*(e+r-1)*alpha + 2*W - (e+r)*delta
    assert slack == 2*W + 2*r*eta + 2*(e-1)*alpha - (e-r)*delta
    assert slack == (e+r)*(ell+eta) - 2*c + (e+r-2)*alpha
    assert slack == 2*(e+r-1)*eta + (e+r-2)*delta - 2*(c-ell)
    assert Hm == (e+1)*(ell+eta) - 2*c
    assert Hm == (e-1)*ell + (e+1)*eta - 2*(c-ell)
    assert Gm == (e+r)*(ell+eta) - 2*c
    assert slack == Hm + (r-1)*(ell+eta) + (e+r-2)*alpha
    # ideal Apéry injection bound
    assert sd['m'] - r <= (e-1)*eta, (sd['k'] if 'k' in sd else '', r, e, eta)

# ---------- 1. exhaustive q=2 boxes, m=4..9, lambda_0 in {1,2}, lambda_i in {0,1} ----------
counts = {"semigroups":0, "pairs":0, "r_lt_e":0, "eta1_pairs":0, "eq_eta1":0,
          "s4_r_eq_e_minus1_eta1":0, "min_s4_margin_r_eq_e_minus1_eta1":10**9,
          "min_H_r_lt_e":10**9, "min_H_eta1":10**9, "min_slack":10**9}
eq_examples=[]
for m in range(4,10):
    for bs in bit_patterns(m-1):
        if all(bs):
            continue # q=2 requires at least one 2
        k=(0,)+tuple(1 if b else 2 for b in bs)
        # q=2 {1,2} vectors are always valid Kunz vectors
        assert st.kunz_valid(k)
        sd=st.semigroup_data(k)
        counts["semigroups"] += 1
        if sd['e'] >= m:
            continue
        # keep track of k for debugging
        sd_debug = dict(sd); sd_debug['k']=k
        for lam0 in (1,2):
            for lbs in bit_patterns(m-1):
                lam=(lam0,)+tuple(lbs)
                idat=st.ap_ideal_data(sd,lam)
                if idat is None:
                    continue
                counts["pairs"] += 1
                check_identities(sd_debug,idat)
                counts["min_slack"]=min(counts["min_slack"],idat["slack"])
                if idat["r"] < sd["e"]:
                    counts["r_lt_e"] += 1
                    counts["min_H_r_lt_e"]=min(counts["min_H_r_lt_e"],idat["Hm"])
                    assert idat["Hm"] >= 2, (k,lam,sd,idat)
                    if idat["eta"] == 1:
                        counts["eta1_pairs"] += 1
                        counts["min_H_eta1"]=min(counts["min_H_eta1"],idat["Hm"])
                        assert idat["Hm"] >= 2
                        if idat["r"] == sd["e"]-1:
                            counts["s4_r_eq_e_minus1_eta1"] += 1
                            counts["min_s4_margin_r_eq_e_minus1_eta1"] = min(
                                counts["min_s4_margin_r_eq_e_minus1_eta1"], idat["S4diff"])
                            assert idat["S4diff"] >= 0, (k,lam,sd,idat)
                        if idat["Hm"] == 2:
                            # equality classification: q=2, eta=1, (a,s,rho)=(1,1,1)
                            B=sorted(r for r in range(1,m) if k[r]==2)
                            h=B[-1]; rho=m-1-h
                            a=sum(1 for r in range(1,h+1) if k[r]==1)
                            # s from sd
                            if (a,sd['s'],rho) != (1,1,1):
                                raise AssertionError(("equality condition",k,lam,a,sd['s'],rho))
                            counts["eq_eta1"] += 1
                            eq_examples.append({"m":m,"k":list(k),"lambda":list(lam),
                                                "s":sd['s'],"r":idat['r'],"e":sd['e'],
                                                "Hmargin":idat["Hm"]})
cert["checks"]["exhaustive_q2_lambda_bits_m4_9"]=counts
cert["examples"]["eta1_equality_sample"]=eq_examples[:5]

# ---------- 2. exhaustively test eta=1 theorem on small q>=3 boxes ----------
# all valid Kunz vectors m=4..5, q<=3, and valid lambda with alpha<=3 (bounded e_i)
c2={"semigroups":0,"pairs":0,"eta1_r_lt_e":0,"min_H_eta1":10**9}
for m in (4,5):
    for tail in itertools.product(range(1,4), repeat=m-1):
        if max(tail) < 2:
            continue
        k=(0,)+tail
        if not st.kunz_valid(k):
            continue
        sd=st.semigroup_data(k); sd_debug=dict(sd); sd_debug['k']=k
        c2["semigroups"]+=1
        if sd['e']>=m:
            continue
        for lam in st.enumerate_lambda(sd, max_extra=3):
            idat=st.ap_ideal_data(sd,lam)
            if idat is None:
                continue
            c2["pairs"]+=1
            check_identities(sd_debug,idat)
            if idat['r']<sd['e'] and idat['eta']==1:
                c2["eta1_r_lt_e"]+=1
                c2["min_H_eta1"]=min(c2["min_H_eta1"],idat['Hm'])
                assert idat['Hm']>=2
                # for q>=3, the proof gives H>=4
                if sd['q']>=3:
                    assert idat['Hm']>=4, (k,lam,idat)
cert["checks"]["small_box_alpha_le_3_m4_5_q_le_3"]=c2

# ---------- 3. deterministic random verification of injection/identities/eta1 theorem ----------
rng=random.Random(20261222)
c3={"samples":0,"r_lt_e":0,"eta1":0,"min_H_r_lt_e":10**9,"min_H_eta1":10**9}
for it in range(3000):
    m=rng.randint(4,18)
    qmax=rng.choice([2,2,2,3,3,4,5])
    tries=0
    while True:
        k=[0]+[rng.randint(1,min(qmax,5)) for _ in range(m-1)]
        tries+=1
        if max(k)>=2 and st.kunz_valid(tuple(k)):
            break
        if tries>1000:
            raise RuntimeError('kunz sampling failed')
    k=tuple(k)
    sd=st.semigroup_data(k); sd_debug=dict(sd); sd_debug['k']=k
    if sd['e']>=m:
        continue
    cand=[sd['w'][i]+t*m for i in range(m) for t in range(0,6) if sd['w'][i]+t*m>0]
    gens=rng.sample(cand, rng.randint(1,min(m,len(cand))))
    idat=st.ap_ideal_from_gens(sd,gens)
    if idat is None:
        continue
    c3["samples"]+=1
    check_identities(sd_debug,idat)
    if idat['r']<sd['e']:
        c3["r_lt_e"]+=1
        c3["min_H_r_lt_e"]=min(c3["min_H_r_lt_e"],idat['Hm'])
        assert idat['Hm']>=2, (k,gens,idat)
        if idat['eta']==1:
            c3["eta1"]+=1
            c3["min_H_eta1"]=min(c3["min_H_eta1"],idat['Hm'])
            assert idat['Hm']>=2
cert["checks"]["deterministic_random_3000"]=c3

# ---------- 4. infinite equality family: q=2, k_p=k_{m-1}=1 (p>=1, 2p<=m-2), others 2 ----------
fam={"rows":0,"min_H":10**9,"max_H":-10**9,"all_r_lt_e":True}
for m in range(4,36):
    for p in range(1,m):
        if 2*p > m-2:
            continue
        k=[0]+[1 if (i==p or i==m-1) else 2 for i in range(1,m)]
        k=tuple(k)
        sd=st.semigroup_data(k); sd_debug=dict(sd); sd_debug['k']=k
        assert sd['q']==2 and sd['rho']==1 and sd['s']==1 and sd['ell']==3
        # E = {m} union [2m,infty): lambda_0=1, lambda_i=2-k_i
        lam=(1,)+tuple(2-k[i] for i in range(1,m))
        idat=st.ap_ideal_data(sd,lam)
        assert idat is not None
        check_identities(sd_debug,idat)
        assert idat['r']==m-2 < sd['e']==m-1
        assert idat['eta']==1 and idat['Hm']==2
        fam["rows"]+=1; fam["min_H"]=min(fam["min_H"],idat["Hm"]); fam["max_H"]=max(fam["max_H"],idat["Hm"])
cert["checks"]["infinite_eta1_equality_family_checked_m4_35"]=fam

# ---------- 5. exact boundary / witness examples ----------
ex={}
# m=4 minimal S4 margin witness: k=(0,1,1,2), lambda=(1,1,1,0)
k=(0,1,1,2); sd=st.semigroup_data(k); lam=(1,1,1,0); idat=st.ap_ideal_data(sd,lam)
ex["m4_S4_boundary"]={"k":k,"lambda":lam,"m":4,"e":sd['e'],"ell":sd['ell'],"W":sd['W'],
  **{x:idat[x] for x in ['r','delta','alpha','eta','slack','Hm','Gm','S4diff']}}
assert sd['e']==3 and idat['r']==2 and idat['delta']==3 and idat['alpha']==0 and idat['eta']==1
assert idat['slack']==9 and 4*(sd['e']-1)==8 and idat['S4diff']==1
# q=2 equality family witness m=6,p=2
m=6;p=2;k=(0,2,1,2,2,1);sd=st.semigroup_data(k);lam=(1,0,1,0,0,1);idat=st.ap_ideal_data(sd,lam)
ex["m6_p2_H_equality"]={"k":k,"lambda":lam,"m":m,"e":sd['e'],"ell":sd['ell'],"W":sd['W'],
  **{x:idat[x] for x in ['r','delta','alpha','eta','slack','Hm','Gm','S4diff']}}
assert idat['r']==4<sd['e']==5 and idat['eta']==1 and idat['Hm']==2
# H=3 example to show eta=1 min can be 3 as well: m=6 k=(0,1,1,2,2,1), lambda=(1,1,1,0,0,1)
k=(0,1,1,2,2,1);sd=st.semigroup_data(k);lam=(1,1,1,0,0,1);idat=st.ap_ideal_data(sd,lam)
ex["m6_H3"]={"k":k,"lambda":lam,"m":6,"e":sd['e'],"ell":sd['ell'],"W":sd['W'],
  **{x:idat[x] for x in ['r','delta','alpha','eta','slack','Hm','Gm','S4diff']}}
assert idat['r']<sd['e'] and idat['eta']==1 and idat['Hm']==3
# verify the finite exclusion in equality classification: no 2-subset of [1,5]
# has 3 distinct pair sums (with repetition) landing in [1,5] outside the subset.
max_three=0
for comb in itertools.combinations(range(1,6),2):
    A=set(comb)
    sums={i+j for i in comb for j in comb if i<=j}
    cnt=len({x for x in sums if 1<=x<=5 and x not in A})
    max_three=max(max_three,cnt)
    assert cnt<=2
cert["checks"]["a2_s3_h5_max_pair_sums_outside_A"] = max_three
cert["examples"]["exact"]=ex

with open('m2_certificate.json','w') as f:
    json.dump(cert,f,indent=2,sort_keys=True)
print("ALL M2 EASY-AXIOM-IV CHECKS PASSED")
print(json.dumps(cert,indent=2,sort_keys=True))
