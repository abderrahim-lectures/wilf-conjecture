import json,sys
from fractions import Fraction as F
sys.path.insert(0,'scripts')
from cad_support_exact import make_cad
setup, run, cells_fn = make_cad(9,F(1,3))
S=setup(0); H=S['H']; ah=[h for h in H if h[0]!=0]
def aval(h,x,y):
    A,B,C,D=h; return F(D-B*x-C*y,A)
recs=[json.loads(l) for l in open('work/bad_q9_smallrho.jsonl')]
out=[]
for i,r in enumerate(recs):
    x=F(*r['x']); y=F(*r['y']); alpha=F(*r['alpha'])
    lh=tuple(r['low_h']); lv=aval(lh,x,y)
    if r['is_point']:
        uh=None; uv=None
    else:
        uv=2*alpha-lv
        cands=[h for h in ah if aval(h,x,y)==uv]
        uh=cands[0] if cands else None
    rec=dict(i=i,dim=r['dim'],C=r['C'],is_point=r['is_point'],low_h=lh,low_val=[lv.numerator,lv.denominator],
             up_h=uh,up_val=None if uv is None else [uv.numerator,uv.denominator],
             x=[x.numerator,x.denominator],y=[y.numerator,y.denominator],
             verts=r['verts'],hits=r['hits'])
    out.append(rec)
    print(i,'dim',r['dim'],'C',r['C'],'pt',r['is_point'],'lh',lh,'lv',lv,'uh',uh,'uv',uv,'x',x,'y',y)
json.dump(out,open('work/bad_q9_enriched.json','w'),indent=1)
