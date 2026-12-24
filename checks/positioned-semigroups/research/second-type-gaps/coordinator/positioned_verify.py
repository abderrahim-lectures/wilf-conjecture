#!/usr/bin/env python3
"""Coordinator exact verifier: positioned extension of the BFR Proposition 37 map.

For every numerical semigroup S (enumerated exactly through genus 14 by the
Frobenius tree) we check:
  * for positioned S (F+m-positioned) and all x in N: x in L(S) iff
    {x+m, F-x+m} subset Ap(S,m);
  * for positioned S with F >= 2m the map f_m(x)=min(x+m,F-x+m) sends
    L(S) into L(S), has fibres of size <=2, hence d <= 2|L|;
  * every positioned S satisfies W = (e-2)|L|-d >= 0;
  * the general shift lemma: for any s in S with 1 <= s and F > 2s, if S is
    (F+s)-positioned then d <= 2|L| (tested for all 1<=s<=F//2, s in S).
All arithmetic is exact Python integer.
"""
import json, hashlib, sys
from pathlib import Path

HERE=Path(__file__).resolve().parent

def children(gaps):
    gaps=frozenset(gaps)
    if not gaps: return [frozenset([1])]
    F=max(gaps)
    m=1
    while m in gaps: m+=1
    def inS(x): return x>=0 and (x==0 or x not in gaps)
    gens=[]
    for x in range(m,F+m+1):
        if not inS(x): continue
        ok=True
        for a in range(1,x//2+1):
            if inS(a) and inS(x-a): ok=False; break
        if ok: gens.append(x)
    return [gaps|{x} for x in gens if x>F]

def enum_genus(maxg):
    byg={0:[frozenset()]}
    for g in range(maxg):
        nxt=set()
        for gaps in byg[g]:
            for ch in children(gaps): nxt.add(ch)
        byg[g+1]=sorted(nxt,key=lambda z: sorted(z))
    return byg

def stats(gaps):
    gaps=frozenset(gaps); g=len(gaps)
    if g==0:
        return dict(g=0,F=-1,c=0,m=1,ell=0,e=1,d=0,W=0,q=0,tech=True)
    F=max(gaps); c=F+1; ell=c-g; d=c-2*ell
    def inS(x): return x>=0 and (x==0 or x not in gaps)
    m=next(x for x in range(1,F+3) if inS(x))
    gens=[]
    for x in range(1,F+m+1):
        if not inS(x): continue
        ok=True
        for a in range(1,x//2+1):
            if inS(a) and inS(x-a): ok=False; break
        if ok: gens.append(x)
    e=len(gens); W=e*ell-c; q=(c+m-1)//m
    return dict(g=g,F=F,c=c,m=m,ell=ell,e=e,d=d,W=W,q=q,gens=gens)

def is_k_pos(gaps, k):
    return all((k-x)==0 or (k-x)>0 and (k-x) not in gaps for x in gaps)

def inS_gap(x,gaps): return x==0 or (x>0 and x not in gaps)

byg=enum_genus(14)
total=sum(len(byg[g]) for g in range(15))
pos=[]; ap_not_pos=[]; pos_not_ap=[]; pos_bad=[]; fib_bad=[]; shift_bad=[]
extra_shift=[]; counts_by_genus={}; pos_e_ge5_nonAP_nonAS_nonIrr=0
for g in range(1,15):
    cnt=0
    for gaps in byg[g]:
        st=stats(gaps); F=st['F']; m=st['m']; e=st['e']; ell=st['ell']; d=st['d']; W=st['W']
        POS=is_k_pos(gaps,F+m); AP=is_k_pos(gaps,F+m+1)
        # L(S) = second-type gaps
        Ls=[x for x in gaps if (F-x) in gaps]
        assert len(Ls)==d
        if POS:
            pos.append(gaps); cnt+=1
            # Prop 37 shifted iff for all x in 0..F
            for x in range(F+1):
                lhs=(x in gaps and (F-x) in gaps)
                rhs=((m+x) in range(0,10**9) and inS_gap(m+x,gaps) and not inS_gap(x,gaps)
                     and inS_gap(F+m-x,gaps) and not inS_gap(F-x,gaps))
                # rhs is {x+m,F-x+m} subset Ap(S,m)
                rhs = (inS_gap(m+x,gaps) and not inS_gap(x,gaps)
                       and inS_gap(F+m-x,gaps) and not inS_gap(F-x,gaps))
                if lhs!=rhs: pos_bad.append(('prop37m',g,sorted(gaps),x))
            if F>=2*m:
                vals={}
                for x in Ls:
                    y1=x+m; y2=F+m-x
                    assert inS_gap(y1,gaps) and inS_gap(y2,gaps)
                    y=min(y1,y2)
                    if not (y<F and inS_gap(y,gaps)): pos_bad.append(('codomain',g,sorted(gaps),x,y))
                    vals.setdefault(y,[]).append(x)
                if max((len(v) for v in vals.values()),default=0)>2:
                    fib_bad.append((g,sorted(gaps)))
                if d>2*ell: pos_bad.append(('d',g,sorted(gaps)))
            if W<0: pos_bad.append(('W',g,sorted(gaps)))
        if AP and not POS: ap_not_pos.append((g,sorted(gaps)))
        if POS and not AP: pos_not_ap.append((g,sorted(gaps)))
        # general shift lemma for s in S, 1<=s<=F//2, F>2s: check F+s positioned -> d<=2ell
        S_elems=[x for x in range(1,F//2+1) if inS_gap(x,gaps)]
        for s in S_elems:
            if F<=2*s: continue
            if is_k_pos(gaps,F+s):
                if d>2*ell: shift_bad.append((g,sorted(gaps),s))
                if not AP and not POS:
                    extra_shift.append((g,sorted(gaps),s,e,ell,d,W))
    counts_by_genus[g]=cnt
print('genus_le_14 total',total,'positioned',len(pos),'by_genus',counts_by_genus)
print('AP_not_positioned',len(ap_not_pos),'positioned_not_AP',len(pos_not_ap))
print('pos_bad',len(pos_bad),'fib_bad',len(fib_bad),'shift_bad',len(shift_bad))
print('extra shift class (not AP not positioned) count',len(extra_shift))
print('extra shift first', extra_shift[:8])
print('first AP_not_positioned', ap_not_pos[:5])
print('first positioned_not_AP', pos_not_ap[:5])
assert total==4107 and counts_by_genus[14]==784
assert not pos_bad and not fib_bad and not shift_bad
assert pos
cert=dict(max_genus=14,total_semigroups=total,positioned_count=len(pos),
          positioned_by_genus=counts_by_genus,
          ap_not_positioned_count=len(ap_not_pos),
          positioned_not_ap_count=len(pos_not_ap),
          first_ap_not_positioned=[dict(genus=g,gaps=gs) for g,gs in ap_not_pos[:5]],
          first_positioned_not_ap=[dict(genus=g,gaps=gs) for g,gs in pos_not_ap[:5]],
          extra_shift_count=len(extra_shift),
          extra_shift_first=[dict(genus=g,gaps=gs,s=s,e=e,ell=ell,d=d,W=W) for g,gs,s,e,ell,d,W in extra_shift[:8]],
          failures=dict(pos_bad=len(pos_bad),fib_bad=len(fib_bad),shift_bad=len(shift_bad)),
          claims=[
            'For positioned S ((F+m)-positioned), x in L(S) iff {x+m,F-x+m} subset Ap(S,m).',
            'For positioned S with F>=2m, f_m(x)=min(x+m,F-x+m) maps L(S) into L=S cap [0,F), fibres <=2, so d<=2*ell.',
            'Every positioned numerical semigroup satisfies W=(e-2)*ell-d>=0.',
            'For any s in S with F>2s, if S is (F+s)-positioned then d<=2*ell.'
          ])
cert['canonical_sha256']=hashlib.sha256(json.dumps(cert,sort_keys=True,separators=(',',':')).encode()).hexdigest()
out=HERE/'positioned_certificate.json'
out.write_text(json.dumps(cert,indent=1,sort_keys=True)+'\n')
print('canonical_sha256',cert['canonical_sha256'])
print('file_sha256',hashlib.sha256(out.read_bytes()).hexdigest())
print('POSITIONED_VERIFY_OK')
