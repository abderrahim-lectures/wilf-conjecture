#!/usr/bin/env python3
"""Exact verifier for direction d7 (factorization / Apéry structure, (star), vm<=2 theorem).
All arithmetic is integer. Prints CHECK lines; exit 0 iff all pass.
"""
import itertools, json, sys
from faclib import (apery_from_generators, apery_from_kunz, kunz_is_valid,
                    invariants_from_apery, vm_exact, vm_bruteforce,
                    generators_from_invariants, factorizations, deg_map)

CHECKS = []

def check(name, cond, detail=""):
    CHECKS.append((name, bool(cond), detail))
    print(("PASS " if cond else "FAIL ") + name + ((" | "+detail) if detail else ""))
    if not cond:
        raise SystemExit("FAILED: "+name)

def special_kunz_vectors(m,q):
    """All special Kunz vectors k with k[m-1]=q and 1<=k_i<=q, via incremental pruning
    (independently reimplemented; full validity rechecked before yield)."""
    k=[0]*m
    k[m-1]=q
    out=[]
    def rec(pos):
        if pos==m-1:
            if max(k[1:])==q and kunz_is_valid(k):
                out.append(tuple(k))
            return
        for v in range(1,q+1):
            k[pos]=v
            good=True
            for i in range(1,pos+1):
                for j in range(i,pos+1):
                    t=i+j; r=t%m
                    if r==0 or r>pos: continue
                    eps=1 if t>=m else 0
                    if k[r] > k[i]+k[j]+eps:
                        good=False; break
                if not good: break
            if good:
                rec(pos+1)
        k[pos]=0
    rec(1)
    return out

def shape_of(V, edges, loops):
    """Classify looped graph with no isolated vertices and vm<=2."""
    E=list(edges)
    if len(V)==1:
        return ('single_loop', next(iter(V))) if loops else ('impossible',None)
    if not loops:
        if len(E)==1: return ('single_edge',None)
        # pairwise intersecting?
        inter=None
        ok=True
        for e in E:
            s=set(e)
            inter = s if inter is None else (inter & s)
            if not inter: ok=False
        if ok: return ('star_noloop', next(iter(inter)))
        if len(E)==3 and len(V)==3: return ('triangle',None)
        return ('other_noloop',None)
    # loops present
    if len(loops)==1:
        c=next(iter(loops))
        if all(c in e for e in E):
            return ('star_loop', c)
        return ('other_loop',None)
    if len(loops)==2:
        l=sorted(loops); c,a=l
        Etrue=[e for e in E if e[0]!=e[1]]
        if all(set(e)=={c,a} for e in Etrue):
            return ('two_loops_edge',None) if Etrue else ('two_loops',None)
        return ('other_2loops',None)
    return ('three_loops',None)

# =====================================================================
# 1. Examples (positive and negative controls)
# =====================================================================
# 1a. Abstract divset obstruction [x1,x2]_{deg<=3}
mons=[(a,b) for a in range(4) for b in range(4) if a+b<=3]  # includes (0,0)
assert len(mons)==10
def mono_edges(mons_vars):
    # edges among nonzero monomials with product in X
    X=[m for m in mons_vars if m!=(0,0)]
    Xs=set(X); E=set(); L=set(); V=set()
    for i,u in enumerate(X):
        for v in X[i:]:
            w=(u[0]+v[0],u[1]+v[1])
            if w in Xs:
                E.add(tuple(sorted((u,v)))); V.add(u); V.add(v)
                if u==v: L.add(u)
    return X,E,L,V
Xo,Eo,Lo,Vo=mono_edges(mons)
Do=[m for m in Xo if sum(m)>=2]
vm_o=vm_exact(Vo,Eo,Lo); vm_o_bf=vm_bruteforce(Vo,Eo,Lo)
check("control_abstract_divset_vm", vm_o==4==vm_o_bf, f"|V|={len(Vo)} |E|={len(Eo)} loops={len(Lo)} D={len(Do)}")
check("control_abstract_divset_wild", 3*vm_o-2*len(Do)==-2, "n+1=3, D=7, margin -2")
# no injective linear residue map mod 10
inj=None
for a in range(10):
    for b in range(10):
        rs=[(a*i+b*j)%10 for i,j in Xo]
        if len(set(rs))==len(rs) and 0 not in rs:
            inj=(a,b)
check("control_abstract_divset_no_residue_injection", inj is None, "exhaustive over (a,b) mod 10")

# 1b. Residue-distinct but non-Kunz violating set (negative control: residue injection alone insufficient)
m_bad=14; k_bad=[0,4,6,1,5,2,3,2,3,1,3,4,2,4]
X_bad=[i+m_bad*k_bad[i] for i in range(1,m_bad)]
assert len({x % m_bad for x in X_bad})==m_bad-1  # residues 1..13 distinct (k>=1 gives w_i = i mod m)
Kbad=dict(m=m_bad, X=X_bad)
def inv_from_X_generic(m, X):
    Xs=set(X); assert len(Xs)==m-1
    D=set(); E=set(); L=set(); V=set()
    XL=sorted(Xs)
    for i,a in enumerate(XL):
        for b in XL[i:]:
            s=a+b
            if s in Xs:
                E.add((a,b)); V.add(a); V.add(b)
                if a==b: L.add(a)
                D.add(s)
    d=len(D); e=m-d
    vm=vm_exact(V,E,L)
    return dict(m=m, d=d, e=e, vm=vm, margin=e*vm-2*d, D=D, V=V, E=E, L=L)
bad_inv=inv_from_X_generic(m_bad,X_bad)
check("control_residue_distinct_nonKunz_violation", bad_inv['margin']==-4,
      f"e={bad_inv['e']} d={bad_inv['d']} vm={bad_inv['vm']} margin={bad_inv['margin']}")
# count Kunz violations of k_bad
viol=[]
for i in range(1,m_bad):
    for j in range(i,m_bad):
        t=i+j; r=t%m_bad
        if r==0: continue
        eps=1 if t>=m_bad else 0
        if k_bad[r] > k_bad[i]+k_bad[j]+eps:
            viol.append((i,j,r,k_bad[r]-(k_bad[i]+k_bad[j]+eps)))
check("control_residue_distinct_nonKunz_violates_3_ineq", len(viol)==3, str(viol))

# 1c. Near-miss S=<14,22,23> U [56,infinity)
def nearmiss_member(n):
    if n<0: return False
    if n>=56: return True
    for a in range(n//14+1):
        for b in range(n//22+1):
            rem=n-14*a-22*b
            if rem>=0 and rem%23==0: return True
    return False
w_nm=[]
for i in range(14):
    x=i
    while x<14 or not nearmiss_member(x): x+=14
    w_nm.append(x)
nm=invariants_from_apery(w_nm)
P_nm=generators_from_invariants(14,nm['X'],nm['D'])
check("nearmiss_invariants", (nm['c'],nm['q'],nm['rho'],nm['e'],nm['d'],nm['vm'],nm['margin'])==(56,4,0,7,7,4,14),
      f"c={nm['c']} q={nm['q']} e={nm['e']} d={nm['d']} vm={nm['vm']} margin={nm['margin']}")
check("nearmiss_P", P_nm==[14,22,23,57,61,62,63], str(P_nm))
check("nearmiss_unique_apery_factorizations",
      all(len(factorizations(z,[p for p in P_nm if p!=14]))==1 for z in nm['X']),
      "all 13 nonzero Apéry elements have a unique factorization over P*")

# 1d. Tight loopy-star equality examples and two-generated family
for m,K in [(8,1),(8,2),(10,1),(10,2)]:
    b=K*m+1
    w=[0]+[i*b for i in range(1,m)]
    ap=invariants_from_apery(w)
    check(f"twogen_m{m}_b{b}", (ap['e'],ap['d'],ap['vm'],ap['margin'])==(2,m-2,m-2,0),
          f"e={ap['e']} d={ap['d']} vm={ap['vm']} margin={ap['margin']}")
star_cases=[(8,[0,1,2,3,2,3,3,4]),(10,[0,1,2,3,2,3,2,3,3,4])]
for m,kv in star_cases:
    w=apery_from_kunz(kv)
    check(f"star_kunz_valid_m{m}", kunz_is_valid(kv))
    ap=invariants_from_apery(w)
    sh=shape_of(ap['V'],ap['edges'],ap['loops'])
    check(f"star_tight_m{m}", (ap['e'],ap['d'],ap['vm'],ap['margin'])==(m//2,m//2,2,0) and sh[0]=='star_loop',
          f"e={ap['e']} d={ap['d']} vm={ap['vm']} shape={sh[0]} center={sh[1]}")
    # verify V∩D == {2c} and V∪D == X
    c=sh[1]
    check(f"star_tight_structure_m{m}", ap['V'] & ap['D'] == {2*c} and ap['V']|ap['D']==ap['X'],
          f"V∩D={sorted(ap['V']&ap['D'])} 2c={2*c}")

# 1e. m=3 single loop equality, m=4 <4,5> equality
for gens in ([3,4],[4,5]):
    w=apery_from_generators(gens); ap=invariants_from_apery(w)
    check(f"eq_gens{gens}", ap['margin']==0, f"e={ap['e']} d={ap['d']} vm={ap['vm']}")

# 1f. two-chain 3-generated family example <14,29,205>
w2=apery_from_generators([14,29,205]); ap2=invariants_from_apery(w2)
check("twochain_example", (ap2['e'],ap2['d'],ap2['vm'],ap2['margin'])==(3,11,8,2),
      f"e={ap2['e']} d={ap2['d']} vm={ap2['vm']} margin={ap2['margin']}")

# =====================================================================
# 2. Graph classification for vm<=2 (brute force n<=5, plus structural checks)
# =====================================================================
def graph_vm(n, true_edges, loops):
    V=set(range(n))
    E=set()
    for a,b in true_edges: E.add((a,b))
    for a in loops: E.add((a,a))
    return vm_exact(V,E,set(loops))

type_counts={}
for n in range(1,6):
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    for mask in range(1<<len(pairs)):
        te=[pairs[k] for k in range(len(pairs)) if mask>>k&1]
        for lmask in range(1<<n):
            loops=[i for i in range(n) if lmask>>i&1]
            cov=set(loops)
            for a,b in te: cov.add(a); cov.add(b)
            if len(cov)<n: continue
            vm=graph_vm(n,te,loops)
            if vm<=2 and vm>0:
                E=set(te)|{(a,a) for a in loops}
                sh,_=shape_of(set(range(n)),E,set(loops))
                type_counts[sh]=type_counts.get(sh,0)+1
                if sh.startswith('other') or sh=='impossible' or sh=='three_loops':
                    check("vm_le2_graph_classification", False, f"unexpected n={n} te={te} loops={loops} shape={sh}")
check("vm_le2_graph_classification", True,
      "all looped graphs n<=5, no isolated vertices, 1<=vm<=2 are single_loop/single_edge/star_loop/star_noloop/triangle/two_loops/two_loops_edge: "+str(sorted(type_counts.items())))

# =====================================================================
# 3. Special Kunz box: m<=10, 1<=q<=4. Independent enumeration + checks.
# =====================================================================
total=0; eq=0; bad=0; minmarg=10**9
type_vm2={}
eq_vm_gt2=[]
prop44_checked=0
union_bound_checked=0
for m in range(2,11):
    for q in range(1,5):
        vecs=special_kunz_vectors(m,q)
        for kv in vecs:
            total+=1
            w=apery_from_kunz(kv)
            ap=invariants_from_apery(w)
            marg=ap['margin']
            if marg<0: bad+=1
            if marg<minmarg: minmarg=marg
            V=ap['V']; E=ap['edges']; L=ap['loops']; D=ap['D']; X=ap['X']
            # Prop 44: u|v (v-u in S*) and u!=v in V => deg(u)>deg(v)
            deg=deg_map(V,E,L)
            def in_S(s):
                if s<=0: return False
                r=s % m
                return s >= w[r]
            for u in V:
                for v in V:
                    if u!=v and in_S(v-u):
                        prop44_checked+=1
                        if not (deg[u] > deg[v]):
                            check("prop44_box", False, f"m={m} q={q} k={kv} u={u} v={v} deg {deg[u]} {deg[v]}")
            if ap['vm']<=2 and ap['vm']>0:
                sh,center=shape_of(V,E,L)
                key=(sh, len(V), len(D), len(V&D))
                type_vm2[key]=type_vm2.get(key,0)+1
                # structural facts proved in the report
                if sh=='star_loop':
                    if not (D == {2*center} | {center+y for y in V if y!=center} and len(D)==len(V) and (V&D) <= {2*center}):
                        check("star_loop_box", False, f"m={m} q={q} k={kv}")
                    if ap['e'] < ap['d']:
                        check("star_loop_count_box", False, f"m={m} {kv}")
                elif sh=='star_noloop':
                    if not (len(V)==len(D)+1 and not (V&D)):
                        check("star_noloop_box", False, f"m={m} q={q} k={kv}")
                elif sh=='triangle':
                    if not (len(V)==3 and len(D)==3 and not (V&D)):
                        check("triangle_box", False, f"m={m} q={q} k={kv}")
                elif sh=='two_loops_edge':
                    if not (len(V)==2 and len(D)==3 and not (V&D)):
                        check("two_loops_edge_box", False, f"m={m} q={q} k={kv}")
                elif sh=='two_loops':
                    if not (len(V)==2 and len(D)==2 and not (V&D)):
                        check("two_loops_box", False, f"m={m} q={q} k={kv}")
                elif sh=='single_edge':
                    if not (len(V)==2 and len(D)==1 and not (V&D)):
                        check("single_edge_box", False, f"m={m} q={q} k={kv}")
                elif sh=='single_loop':
                    if not (len(V)==1 and len(D)==1 and not (V&D)):
                        check("single_loop_box", False, f"m={m} q={q} k={kv}")
                union_bound_checked+=1
            if marg==0:
                eq+=1
                if ap['vm']>2 and ap['d']>0:
                    eq_vm_gt2.append((ap['e'],ap['d'],ap['vm'],m,q,kv))
                elif ap['vm']>0:
                    sh,center=shape_of(V,E,L)
                    ok_kind=False
                    if ap['vm']==1:
                        ok_kind = (sh=='single_loop' and ap['e']==2)
                    elif ap['vm']==2:
                        ok_kind = (sh=='star_loop' and ap['e']==ap['d'] and (V&D)=={2*center})
                    if not ok_kind:
                        check("box_equality_vm_le2_classification", False,
                              f"m={m} q={q} k={kv} e={ap['e']} d={ap['d']} vm={ap['vm']} shape={sh}")
check("box_no_violation", bad==0, f"total={total} bad={bad} min_margin={minmarg}")
check("box_min_margin_zero", minmarg==0)
check("box_prop44_all", True, f"checked {prop44_checked} comparable vertex pairs")
check("box_equality_structure", all(e==2 for e,d,vm,m,q,kv in eq_vm_gt2),
      f"equality cases with vm>2 all have e=2: count {len(eq_vm_gt2)}; all equality cases with vm<=2 have the classified form")
# two-loops-edge equality would force e=d=3, X={c,a,2c,2a,c+a} bijective mod 6; impossible
inj6=None
for aa in range(6):
    for bb in range(6):
        if {(aa),(bb),(2*aa)%6,(2*bb)%6,(aa+bb)%6}=={1,2,3,4,5}: inj6=(aa,bb)
check("two_loops_edge_equality_impossible_mod6", inj6 is None, "exhaustive over c,a mod 6")

print("BOX_SUMMARY", json.dumps(dict(total=total, equalities=eq, min_margin=minmarg,
      vm_le2_types={str(k):v for k,v in sorted(type_vm2.items())},
      eq_vm_gt2_count=len(eq_vm_gt2), eq_vm_gt2_e_values=sorted({t[0] for t in eq_vm_gt2}))))

# =====================================================================
# 4. Save certificate
# =====================================================================
cert=dict(
  direction="d7",
  checks=[dict(name=n, pass_=p, detail=d) for n,p,d in CHECKS],
  box=dict(m_max=10,q_max=4,total=total,equalities=eq,min_margin=minmarg,
           vm_le2_types={str(k):v for k,v in sorted(type_vm2.items())},
           eq_vm_gt2_count=len(eq_vm_gt2)),
  examples=dict(
    abstract_divset=dict(V=len(Vo),E=len(Eo),loops=len(Lo),D=len(Do),vm=vm_o,margin_n_plus_1=3*vm_o-2*len(Do)),
    residue_distinct_nonKunz=dict(m=m_bad,k=k_bad,d=bad_inv['d'],e=bad_inv['e'],vm=bad_inv['vm'],margin=bad_inv['margin'],kunz_violations=viol),
    near_miss=dict(P=P_nm,c=nm['c'],q=nm['q'],e=nm['e'],d=nm['d'],vm=nm['vm'],margin=nm['margin'],tau=nm['tau']),
  )
)
with open("certificate.json","w") as f:
    json.dump(cert,f,indent=1,sort_keys=True,default=str)
print("ALL D7 CHECKS PASSED; certificate.json written")
