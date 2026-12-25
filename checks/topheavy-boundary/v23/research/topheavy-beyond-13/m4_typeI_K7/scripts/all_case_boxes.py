import sys,os,json
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__))))
import ref_verify_n16 as V
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.dirname(HERE)
rows=[]
with open(os.path.join(PKG,'data','residual_candidates_82.txt')) as f:
    hdr=f.readline().split()
    for line in f:
        d={}
        for kk,vv in zip(hdr,line.split()): d[kk]=vv if kk=='worst_case' else int(vv)
        rows.append(d)
def cases_with_margin_le0(R):
    n,U=16,120; p1,p2,p3=R['p1'],R['p2'],R['p3']; k=p1-1
    A,m,rho=R['A'],R['m'],R['rho']; tau=m-rho; a=R['al2']-p2
    res=[]
    for box in V.enum_boxes_maxb4(R):
        u,b2,b4=box['u'],box['b2'],box['b4']; S=U-u-b2; Stotal=U-u
        for p in range(S+1):
            qA2,qB4,qzero=V.q1_bounds(k,p2,rho,p)
            cap_pair=Stotal-p
            if cap_pair<b2: continue
            ub=V.ub_delta3_general(k,tau,rho,p)
            q2=V.q2_sound(k,p2,rho,tau,p,a)
            for cs,q1 in [('A2',qA2),('B4',qB4),('zero',qzero)]:
                if cs in ('A2','B4') and cap_pair<max(1,b2): continue
                if cs=='zero' and b2!=0: continue
                marg=A-(ub+q1+q2+b2+b4)
                if marg<=0:
                    res.append(dict(idx=R['idx'],k=k,p2=p2,a=a,rho=rho,tau=tau,al3=R['al3'],A=A,
                                    u=u,r=R['al3']-u,b2=b2,b4=b4,S=S,p=p,case=cs,ub=ub,q1=q1,q2=q2,slack=-marg))
    return res
allc=[]
for R in rows:
    allc += cases_with_margin_le0(R)
print('total nonpositive (row,box,p,case) configs:',len(allc))
print('rows involved:',len(set(c['idx'] for c in allc)))
from collections import Counter
print('case/b2/b4/r/u patterns:',Counter((c['case'],c['b2'],c['b4'],c['r'],c['u']==c['al3']) for c in allc))
print('p=0 configs:',sum(1 for c in allc if c['p']==0))
print('k values:',Counter(c['k'] for c in allc),'p2:',Counter(c['p2'] for c in allc),'a:',Counter(c['a'] for c in allc))
print('slack max:',max(c['slack'] for c in allc),'p max',max(c['p'] for c in allc))
# evaluate single shave (k-p)+p2 for all configs
weak=[]
for c in allc:
    sh=(c['k']-c['p'])+c['p2'] if c['p']>0 else 0
    if sh<=c['slack']:
        weak.append(c)
print('configs not killed by single shave (sh<=slack):',len(weak),'rows',sorted(set(c['idx'] for c in weak)))
print('their p values:',Counter(c['p'] for c in weak),'slacks',sorted(set(c['slack'] for c in weak)))
json.dump(allc,open(os.path.join(PKG,'data','all_nonpos_case_boxes_82.json'),'w'),indent=1)
