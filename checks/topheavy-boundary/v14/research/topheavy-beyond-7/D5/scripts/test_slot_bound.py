#!/usr/bin/env python3
"""Deterministic soundness test of the two new exact pruning ingredients:

  (i) Golomb-span lower bound: for any pair-sum-distinct (all i<=j pair sums
      distinct) set of t+1 future elements with first element >= next,
      f_t >= next + t(t+1)/2.
  (ii) Slot/matching upper bounds Vslot_ub, Wslot_ub on the final V and W
      triple-sum counts, using the elementwise lower-bound completion g and
      available integer slots in (0,tau) / [tau,T) minus currently occupied or
      permanently bad slots.

It generates deterministic random *search-reachable* candidate sets Delta
(all pair sums distinct and disjoint from Delta, conductor condition, and
forced-both high-pair Bad_U condition for a chosen rho), computes the exact
final V,W from the definitions, and checks at every prefix k=0..K-1 that
  g_t <= suffix_t  for all t,
  Vslot_ub >= V_final,   Wslot_ub >= W_final.
Zero violations is the empirical differential check; the proof is in REPORT.md.
Exact Python integer arithmetic only.
"""
import random
from collections import Counter

def build_prefix_bounds(Delta,k,K,tau,m,a2):
    T=m+tau
    pref=Delta[:k]; nk=k; rem=K-k
    if rem<=0: return None
    inD=set(pref); pair=set()
    for i in range(nk):
        for j in range(i,nk): pair.add(pref[i]+pref[j])
    tri=Counter()
    for i in range(nk):
        for j in range(i,nk):
            for l in range(j,nk): tri[pref[i]+pref[j]+pref[l]]+=1
    bad=set()
    for s in pair:
        if tau<=s<T:
            t=s-m
            if 0<t<tau: bad.add(t)
    low=sum(1 for s in pair if s<tau)
    rb=a2-low
    if rb<0: return ("INFEASIBLE",)
    nxt=pref[-1]+1 if k else 1
    LB=[nxt+t*(t+1)//2 for t in range(rem)]
    r0=0
    while (r0+1)*(r0+2)//2 <= rb: r0+=1
    for w in range(1,nk+1):
        idx=rb//w
        if idx<rem:
            th=tau-pref[w-1]
            if th>LB[idx]: LB[idx]=th
    if r0<rem:
        th2=(tau+1)//2
        if th2>LB[r0]: LB[r0]=th2
    g=[]; prev=pref[-1] if nk else 0
    for t in range(rem):
        val=max(LB[t],prev+1)
        while val<tau and (val in pair or val in bad or val==tau-1): val+=1
        if val>=tau: return ("INFEASIBLE",)
        g.append(val); prev=val
    def goodWcur(s):
        if s in pair: return False
        if s<m: return True
        t=s-m
        if t<=0 or t>=tau: return False
        if t in inD or t in pair or tri[t]>0: return False
        return True
    Vcur=sum(1 for s in tri if 0<s<tau and s not in inD and s not in pair)
    Wcur=sum(1 for s in tri if tau<=s<T and goodWcur(s))
    Z=pref+g; hv=Counter(); hw=Counter()
    for i in range(K):
        for j in range(i,K):
            for l in range(j,K):
                if l<nk: continue
                s=Z[i]+Z[j]+Z[l]
                if s<=0: continue
                if s<tau: hv[s]+=1
                if s<T:
                    Lw=s if s>tau else tau
                    if Lw<T: hw[Lw]+=1
    ps=tau-1; mv=0
    for L in range(tau-1,0,-1):
        cnt=hv.get(L,0)
        while cnt>0 and ps>=L:
            s=ps; ps-=1
            if tri[s]==0 and s not in inD and s not in pair:
                mv+=1; cnt-=1
    ps=T-1; mw=0
    for L in range(T-1,tau-1,-1):
        cnt=hw.get(L,0)
        while cnt>0 and ps>=L:
            s=ps; ps-=1
            ok=(tri[s]==0 and s not in pair and (s<m or (s-m>0 and s-m<tau and (s-m) not in inD and (s-m) not in pair and tri[s-m]==0)))
            if ok: mw+=1; cnt-=1
    return Vcur+mv,Wcur+mw,g,(Vcur,Wcur)

def full_VW(Delta,K,tau,m):
    T=m+tau; inD=set(Delta); pair=set()
    for i in range(K):
        for j in range(i,K): pair.add(Delta[i]+Delta[j])
    tri=Counter()
    for i in range(K):
        for j in range(i,K):
            for l in range(j,K): tri[Delta[i]+Delta[j]+Delta[l]]+=1
    def goodW(s):
        if s in pair: return False
        if s<m: return True
        t=s-m
        if t<=0 or t>=tau: return False
        if t in inD or t in pair or tri[t]>0: return False
        return True
    V=sum(1 for s in tri if 0<s<tau and s not in inD and s not in pair)
    W=sum(1 for s in tri if tau<=s<T and goodW(s))
    return V,W

def random_reachable(seed,K,tau):
    rnd=random.Random(seed)
    Delta=[]; inD=set(); pair=set()
    for step in range(K):
        lo=(Delta[-1]+1) if Delta else 1
        found=-1
        for attempt in range(2000):
            if lo>=tau: return None
            v=rnd.randint(lo,tau-1)
            if v==tau-1 or v in inD or v in pair: continue
            newps=[2*v]+[v+d for d in Delta]
            if len(set(newps))!=len(newps): continue
            if any(s in pair for s in newps): continue
            if any(s==tau-1 for s in newps): continue
            if any(s in inD for s in newps): continue
            if any(s==v for s in newps): continue
            newtris=[3*v]+[2*v+d for d in Delta]+[v+a+b for i,a in enumerate(Delta) for b in Delta[i:]]
            if any(s==tau-1 for s in newtris): continue
            found=v; break
        if found<0: return None
        v=found
        Delta.append(v); inD.add(v)
        for d in Delta: pair.add(v+d)
    return Delta

def main():
    targets={8:50,9:40,10:20}
    tested=0; prefixes=0; viol=0
    for K,want in targets.items():
        got=0; trial=0
        while got<want:
            trial+=1
            if trial>20000: break
            tau=random.Random(100000*K+trial).randint(K+20, 300)
            Delta=random_reachable(900000*K+trial,K,tau)
            if Delta is None: continue
            inD=set(Delta); pair=set()
            for i in range(K):
                for j in range(i,K): pair.add(Delta[i]+Delta[j])
            a2=sum(1 for s in pair if s<tau)
            # choose deterministic valid rho (forced-both high-pair bad condition)
            rng=random.Random(700000*K+trial)
            rhos=[]
            for rho in range(0,min(40,tau//2)):
                m=tau+rho; T=m+tau
                bad=False
                for s in pair:
                    if tau<=s<T:
                        t=s-m
                        if t==0 or t in inD or (t<tau and t in {x for x in pair if x<tau}): bad=True; break
                if not bad: rhos.append(rho)
            if not rhos: continue
            rho=rhos[rng.randrange(len(rhos))]
            m=tau+rho
            V,W=full_VW(Delta,K,tau,m)
            got+=1; tested+=1
            for k in range(K):
                prefixes+=1
                r=build_prefix_bounds(Delta,k,K,tau,m,a2)
                if r[0]=="INFEASIBLE":
                    print("INFEASIBLE VIOLATION",K,tau,m,a2,Delta,k); viol+=1; break
                Vub,Wub,g,cur=r
                suffix=Delta[k:]
                if any(g[t]>suffix[t] for t in range(len(suffix))):
                    print("G VIOLATION",K,tau,m,a2,Delta,k,g,suffix); viol+=1; break
                if Vub<V or Wub<W:
                    print("SLOT VIOLATION",K,tau,m,rho,a2,Delta,k,g,Vub,V,Wub,W,cur); viol+=1; break
            if viol>0: break
        if viol>0: break
    assert viol==0,viol
    print(f"SLOT BOUND SOUNDNESS TEST PASSED: {tested} random search-reachable sets (K=8,9,10), {prefixes} prefix checks, violations=0")

if __name__=="__main__": main()
