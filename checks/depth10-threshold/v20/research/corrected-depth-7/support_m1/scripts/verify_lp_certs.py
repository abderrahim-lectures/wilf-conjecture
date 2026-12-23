#!/usr/bin/env python3
import os,sys,json
from fractions import Fraction as F
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0,os.path.join(HERE,'scripts'))
from typewindow import model, profile_cache
def check(rec, recs_by_key):
    q=rec['q']; p=tuple(rec['p']); cache=profile_cache(p,q)
    if rec['kind']=='cellfree':
        m=model(p,q,cellfree=True,cache=cache)
    else:
        lam=F(*rec['lam']); mu=F(*rec['mu']); op=rec['open']
        m=model(p,q,lam,mu,op,cache=cache)
    assert m['N']==rec['N'] and len(m['rows'])==rec['nrows']
    acc=[F(0)]*m['N']; dobj=F(0); seen=set()
    for ri,num,den in rec['y']:
        assert isinstance(ri,int) and 0<=ri<len(m['rows']) and ri not in seen
        assert den>0
        seen.add(ri)
        yi=F(num,den)
        assert yi<=0, (ri,yi)
        d,ub=m['rows'][ri]
        dobj+=yi*F(ub)
        for k,a in d.items():
            acc[k]+=yi*F(a)
    for k in range(m['N']):
        assert acc[k]<=m['c'][k], (k,acc[k],m['c'][k])
    lb=m['const']+dobj
    assert lb==F(*rec['lb'])
    return lb
def main():
    recs=json.load(open(os.path.join(HERE,'certs','lp_typewindow_q8_q10.json')))
    by={}
    for rec in recs:
        key=(rec['q'],rec['pid'],rec['kind'],tuple(rec['lam']) if 'lam' in rec else None,tuple(rec['mu']) if 'mu' in rec else None,rec.get('open'))
        assert key not in by
        by[key]=check(rec,by)
    print('LP typewindow exact dual records verified:',len(recs))
    # summary min lb per q,pid over kind
    for q in (8,10):
        for pid in (0,1,2):
            l=true=None
            vals=[by[(q,pid,'cellfree',None,None,None)]]
            cellvals=[v for k,v in by.items() if k[0]==q and k[1]==pid and k[2]=='cell']
            print(q,pid,'cellfree',vals[0],'cell min',min(cellvals),'ncell',len(cellvals))
if __name__=='__main__': main()
