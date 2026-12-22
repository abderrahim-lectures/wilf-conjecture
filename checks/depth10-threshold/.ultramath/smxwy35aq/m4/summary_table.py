import gzip,json,re
from fractions import Fraction as F
from explore_task4 import profiles, band_integral, Lp_fun, Bfun, Rfun, Phifun
C={}
for q in [10,11,12]:
    for n in [2,3,4,5]:
        for line in gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','rt'):
            r=json.loads(line); C[(r['q'],tuple(r['p']))]=F(r['lb'][0],r['lb'][1])
sharp=json.load(open('sharp_witnesses.json'))
Bs={}
for rec in sharp:
    q=rec['q']; p=tuple(rec['p']); n=sum(p)
    if n in (2,3,4,5):
        Bs[(q,p)]=rec
# split m<=10 table
rows={}
for line in open('split_m10_q12.txt'):
    mm=re.match(r'SPLIT q=(\d+) n=(\d+) cnt=(\d+) cnt_conc=(\d+) minAll=(-?\d+) mAll=(\d+) rhoAll=(-?\d+) minNon=(-?\d+) mNon=(\d+) rhoNon=(-?\d+) minConc=(-?\d+) mConc=(\d+) rhoConc=(-?\d+)',line)
    if mm:
        v=list(map(int,mm.groups()))
        rows[(v[0],v[1])]=dict(cnt=v[2],cc=v[3],minAll=v[4],minNon=v[7],mNon=v[8],rhoNon=v[9],minConc=v[10])
print("m<=10 nonconcentrated minima table (q=10..12, n=2..9):")
for q in [10,11,12]:
    xs=[]
    for n in range(2,10):
        if (q,n) in rows:
            d=rows[(q,n)]
            xs.append(f"n={n}:{d['minNon'] if d['minNon']<10**15 else '-'}")
    print(f"  q={q}: "+", ".join(xs))
print()
print("|q|n|m<=10 min nonconc|best known|witness (m,rho,profile)|C_T min nonconc|I_full min nonconc|sharp nonconc|")
print("|---|---:|---:|---:|---|---:|---:|---:|")
for q in [10,11,12]:
    for n in [2,3,4,5]:
        profs=list(profiles(n,q)); nonp=[p for p in profs if p[0]<n]
        minC=min(C[(q,p)] for p in nonp)
        minI=min(band_integral(p,q)-n*Lp_fun(p) for p in nonp)
        # best known among witnesses in sharp+others: reload from profmin/sl? use nonsharp_profiles json + sharp
        best=None;bestp=None;bestm=None;bestrho=None
        for rec in sharp:
            if rec['q']==q and sum(rec['p'])==n:
                w0=rec['w0r']
                if best is None or w0<best:
                    best=w0;bestp=tuple(rec['p']);bestm=rec['m'];bestrho=rec['rho']
        for rec in json.load(open('nonsharp_profiles.json')):
            if rec['q']==q and sum(rec['p'])==n and rec['best'] is not None:
                w0=rec['best']
                if best is None or w0<best:
                    best=w0;bestp=tuple(rec['p'])
        # find witness details for bestp from best? search all witness files via sharp json only misses nonsharp best; parse sl/point/profmin? skip detail if missing
        sh=sum(1 for p in nonp if (q,p) in Bs)
        mm10=rows[(q,n)]['minNon'] if (q,n) in rows else None
        print(f"|{q}|{n}|{mm10}|{best}|{bestp}|{minC}|{minI}|{sh}/{len(nonp)}|")
