#!/usr/bin/env python3
"""Exact enumeration of all numerical semigroups of genus <= G via Kunz vectors.
Computes true primitive set P and checks e+g >= 2m-1, g >= 2m-e-1,
equality classification, and the series form ell <= (q-2)m+e+1-rho.
Only Python integers are used."""
import sys, hashlib, json

def positive_vectors(nparts, budget):
    cur=[1]*nparts
    def rec(i, rem):
        if i == nparts:
            yield tuple(cur); return
        for extra in range(0, rem+1):
            cur[i]=1+extra
            yield from rec(i+1, rem-extra)
    yield from rec(0, budget-nparts)

def is_kunz(m, x):
    xs=[0]+list(x)
    for i in range(1,m):
        for j in range(i,m):
            s=i+j
            if s < m:
                if xs[i]+xs[j] < xs[s]: return False
            else:
                if xs[i]+xs[j]+1 < xs[s-m]: return False
    return True

def semigroup_from_kunz(m, x):
    w=[0]+[i + m*x[i-1] for i in range(1,m)]
    c=max(w)-m+1
    F=c-1
    g=sum(x)
    assert F==max(w)-m
    def inS(n): return n>=0 and n>=w[n%m]
    ell=sum(1 for n in range(c) if inS(n))
    # true minimal generators: s in S, s-m not in S, and no decomposition s=a+b, a,b in S+
    lim=F+m
    memo={n:inS(n) for n in range(lim+1)}
    P=[]
    for s in range(m,lim+1):
        if not memo[s]: continue
        if s-m>0 and memo[s-m]: continue
        decomposable=False
        for a in range(m, s-m+1):
            if memo[a] and memo[s-a]:
                decomposable=True; break
        if not decomposable:
            P.append(s)
    return dict(m=m,x=x,w=w,c=c,F=F,g=g,ell=ell,e=len(P),P=P)

def main():
    G = int(sys.argv[1]) if len(sys.argv)>1 else 13
    records=[]; by_genus={}
    for m in range(2, G+2):
        if m-1 > G: break
        for x in positive_vectors(m-1, G):
            g=sum(x)
            if g<1 or g>G: continue
            if not is_kunz(m,x): continue
            r=semigroup_from_kunz(m,x)
            records.append(r); by_genus[g]=by_genus.get(g,0)+1
    bad=0; bad_frac=0; eq=0; eq_cond=0; strict=0; min_slack_qge3=10**9
    for r in records:
        m,e,g,c,ell,F=r['m'],r['e'],r['g'],r['c'],r['ell'],r['F']
        q=(c+m-1)//m
        rho=q*m-c
        assert ell==c-g and 0<=rho<m
        assert g>=2*m-e-1
        slack=g-(2*m-e-1)
        assert slack>=0
        if slack<0: bad+=1
        cond = (F <= 2*m-1) and (max(r['P']) <= 2*m-1)
        if slack==0:
            eq+=1
            if not cond: bad+=1
        else:
            assert not cond, (r,cond)
        if cond: eq_cond+=1
        if q>=3: min_slack_qge3=min(min_slack_qge3,slack)
        # series form ell <= (q-2)m+e+1-rho
        assert ell <= (q-2)*m+e+1-rho
        # strengthened fractional chain failure on F<m, m>=3
        if F < m and m>=3:
            # g >= 1+(m-2)e/(e-1) fails: check cross-multiplied
            # (g-1)(e-1) < (m-2)e
            assert (g-1)*(e-1) < (m-2)*e
        r['q']=q; r['rho']=rho; r['slack']=slack
    assert bad==0
    assert eq==eq_cond, (eq,eq_cond)
    records.sort(key=lambda r:(r['g'], r['m'], r['x']))
    h=hashlib.sha256()
    for r in records:
        h.update(("g=%d m=%d x=%s e=%d c=%d ell=%d q=%d rho=%d slack=%d Pmax=%d F=%d\n" %
                  (r['g'],r['m'],','.join(map(str,r['x'])),r['e'],r['c'],r['ell'],r['q'],r['rho'],r['slack'],max(r['P']),r['F'])).encode())
    print('genus<=%d proper_semigroups=%d counts_by_genus=%s' % (G, len(records), json.dumps({str(k):by_genus[k] for k in sorted(by_genus)})))
    print('inequality_checked=%d bad=%d equality_slack0=%d equality_cond(F<=2m-1 and maxP<=2m-1)=%d strict=%d' % (len(records),bad,eq,eq_cond,len(records)-eq))
    print('record_sha256=%s' % h.hexdigest())
    print('min_slack_qge3=%d max_generator_ge_2m_count=%d' % (min_slack_qge3, sum(1 for r in records if max(r['P'])>=2*r['m'])))
    out=dict(G=G,total=len(records),by_genus={str(k):by_genus[k] for k in sorted(by_genus)},bad=bad,equality=eq,equality_cond=eq_cond,record_sha256=h.hexdigest(),
             max_generator_ge_2m_count=sum(1 for r in records if max(r['P'])>=2*r['m']))
    open('research/universal-genus-bound/certificates/kunz_genus%d.json'%G,'w').write(json.dumps(out,indent=2,sort_keys=True)+'\n')

if __name__=='__main__': main()
