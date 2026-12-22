"""Standalone exact verifier for member m5 (swarm smxyihfw5, d6).
All arithmetic is Python integer arithmetic; no floating point.
Writes CERTIFICATE.json beside itself.
"""
import json, itertools

def valid_kunz(k):
    m=len(k)
    if k[0]!=0 or any(k[r]<1 for r in range(1,m)): return False
    for a in range(1,m):
        for b in range(1,m):
            r=(a+b)%m; carry=1 if a+b>=m else 0
            if k[r] > k[a]+k[b]+carry: return False
    return True

def stats_from_kunz(k):
    m=len(k); w=[k[r]*m+r for r in range(m)]
    c=max(w)-m+1; q=(c+m-1)//m; rho=q*m-c
    prim=[False]*m
    for r in range(1,m):
        dec=False
        for a in range(1,m):
            b=(r-a)%m
            if b==0: continue
            if w[a]+w[b]==w[r]: dec=True; break
        prim[r]=not dec
    e=1+sum(1 for r in range(1,m) if prim[r])
    s=m-e; g=sum(k); ell=c-g
    Dq=sum(q-k[r] for r in range(1,m)); Delta=ell-q; W=e*ell-c
    return dict(m=m,k=k,w=w,c=c,q=q,rho=rho,e=e,s=s,ell=ell,Dq=Dq,Delta=Delta,W=W)

def ideal_stats(st, lam):
    w=st['w']; m=st['m']
    if len(lam)!=m or lam[0]<1 or any(x<0 for x in lam): return None
    cvec=[w[i]+lam[i]*m for i in range(m)]
    for i in range(m):
        ci=cvec[i]
        for j in range(1,m):
            if ci+w[j] < cvec[(i+j)%m]: return None
    delta=sum(lam); alpha=max(0,max(cvec)-max(w))
    r=0
    for i in range(m):
        minimal=True
        for j in range(m):
            if i==j: continue
            d=cvec[i]-cvec[j]
            if d>0 and d>=w[(i-j)%m]:
                minimal=False; break
        if minimal: r+=1
    eta=st['ell']+alpha-delta
    slack=2*r*st['ell']+2*(st['e']+r-1)*alpha+2*st['W']-(st['e']+r)*delta
    Cmargin=(m+st['e'])*st['ell']-2*st['c']
    rhs=Cmargin+(m+st['e'])*eta+(m+st['e']-2)*alpha
    if st['W'] != st['e']*st['ell']-st['c']: raise AssertionError
    if st['Dq'] != st['Delta']+st['rho']: raise AssertionError
    return dict(r=r,delta=delta,alpha=alpha,eta=eta,slack=slack,Cmargin=Cmargin,rhs=rhs,lam=lam)

def conditions(st):
    m=st['m']; e=st['e']; s=st['s']; q=st['q']; rho=st['rho']; Delta=st['Delta']
    L=[]
    if s==0: L.append('s0')
    if s==1: L.append('s1')
    if e==2: L.append('e2')
    if q<=2: L.append('qle2')
    if q==3: L.append('q3_Eliahou')
    if s>=2 and 2*e*q >= (m+e-2)*rho: L.append('smallrho')
    if s>=2 and Delta>=q: L.append('Deltageq')
    if s>=2 and Delta>=1 and (2*e-s+2)*Delta >= 2*(s-2): L.append('linear')
    return L

out={}
semis=[]; ideal_count=0; r_eq_m=0; id_fail=0; neg=0; eq_T=0; eq_nonT=0
cond_sem=0; cond_neg=0; cond_eq_nonT=0; qbound_fail=0
for m in range(2,6):
  for kt in itertools.product((1,2,3), repeat=m-1):
    k=(0,)+kt
    if not valid_kunz(k): continue
    st=stats_from_kunz(k); semis.append(st)
    Cm=(m+st['e'])*st['ell']-2*st['c']; T=(st['s']==0 and st['Dq']==0)
    cs=conditions(st)
    if cs:
      cond_sem+=1
      if Cm<0: cond_neg+=1
      if Cm==0 and not T: cond_eq_nonT+=1
    if st['s']>0 and st['Delta']>0 and st['q']>2*st['Delta']+2: qbound_fail+=1
    for lam in itertools.product(range(4), repeat=m):
      if lam[0]<1: continue
      res=ideal_stats(st,lam)
      if res is None: continue
      ideal_count+=1
      if res['r']==m:
        r_eq_m+=1
        if res['slack']!=res['rhs']: id_fail+=1
        if res['slack']<0: neg+=1
        if res['slack']==0:
          cvec=[st['w'][i]+lam[i]*m for i in range(m)]
          isE=[min(x for x in range(st['c'],st['c']+m) if x%m==i)==cvec[i] for i in range(m)]
          if T and all(isE): eq_T+=1
          else: eq_nonT+=1
# m=6, lam in 0..2
m=6
for kt in itertools.product((1,2,3), repeat=m-1):
  k=(0,)+kt
  if not valid_kunz(k): continue
  st=stats_from_kunz(k); semis.append(st)
  Cm=(m+st['e'])*st['ell']-2*st['c']; T=(st['s']==0 and st['Dq']==0)
  if conditions(st):
    cond_sem+=1
    if Cm<0: cond_neg+=1
    if Cm==0 and not T: cond_eq_nonT+=1
  if st['s']>0 and st['Delta']>0 and st['q']>2*st['Delta']+2: qbound_fail+=1
  for lam in itertools.product(range(3), repeat=m):
    if lam[0]<1: continue
    res=ideal_stats(st,lam)
    if res is None: continue
    ideal_count+=1
    if res['r']==m:
      r_eq_m+=1
      if res['slack']!=res['rhs']: id_fail+=1
      if res['slack']<0: neg+=1
      if res['slack']==0:
        cvec=[st['w'][i]+lam[i]*m for i in range(m)]
        isE=[min(x for x in range(st['c'],st['c']+m) if x%m==i)==cvec[i] for i in range(m)]
        if T and all(isE): eq_T+=1
        else: eq_nonT+=1
out['box_m_le_6_Q_le_3_lam_le_3_or_2']={
 'semigroups':len(semis),'ideals':ideal_count,'r_eq_m_ideals':r_eq_m,
 'r_eq_m_identity_fail':id_fail,'r_eq_m_negative_slack':neg,
 'r_eq_m_equality_T_c':eq_T,'r_eq_m_equality_nontrivial':eq_nonT,
 'semigroups_satisfying_conditions':cond_sem,'condition_Cmargin_negative':cond_neg,
 'condition_Cmargin_zero_nonT':cond_eq_nonT,'q_le_2Delta_plus_2_fail':qbound_fail}

q2_rows=0; q2_fail=0; q2_eq=0; q2_eq_T=0
for m in range(2,13):
  for mask in range(1<<(m-1)):
    k=(0,)+tuple(1 if (mask>>(r-1))&1 else 2 for r in range(1,m))
    if max(k)==1: continue
    st=stats_from_kunz(k); q2_rows+=1
    Cm=(m+st['e'])*st['ell']-2*st['c']; T=(st['s']==0 and st['Dq']==0)
    if Cm<0: q2_fail+=1
    if Cm==0:
      if T: q2_eq+=1; q2_eq_T+=1
      else: q2_fail+=1
out['q2_exhaustive_m_le_12']={'rows':q2_rows,'failures':q2_fail,'eq_T_rows':q2_eq_T}

q1_rows=0;q1_fail=0
for m in range(2,51):
  k=(0,)+tuple([1]*(m-1)); st=stats_from_kunz(k); q1_rows+=1
  if (m+st['e'])*st['ell']-2*st['c']!=0 or st['s']!=0 or st['Dq']!=0: q1_fail+=1
out['q1_family_m_le_50']={'rows':q1_rows,'failures':q1_fail}

Trows=0;Tfail=0
for m in range(2,13):
  for q in range(1,7):
    k=(0,)+tuple([q]*(m-1)); st=stats_from_kunz(k); Trows+=1
    if not(st['c']==q*m and st['ell']==q and st['e']==m and st['Dq']==0 and (m+m)*st['ell']-2*st['c']==0):
      Tfail+=1
out['T_mq_family_m_le_12_q_le_6']={'rows':Trows,'failures':Tfail}

party=all(v.get('failures',0)==0 and v.get('r_eq_m_identity_fail',0)==0 and v.get('r_eq_m_negative_slack',0)==0 and v.get('r_eq_m_equality_nontrivial',0)==0 and v.get('condition_Cmargin_negative',0)==0 and v.get('condition_Cmargin_zero_nonT',0)==0 and v.get('q_le_2Delta_plus_2_fail',0)==0 for v in out.values())
out['ALL_CHECKS_PASS']=party
with open('CERTIFICATE.json','w') as f: json.dump(out,f,indent=2,sort_keys=True)
print(json.dumps(out,indent=2,sort_keys=True))
