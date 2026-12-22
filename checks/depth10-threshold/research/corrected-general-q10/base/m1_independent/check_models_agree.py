import q10_base as B, independent_q10 as I
from fractions import Fraction as F
for p in [(1,1,1,0,0,0,0,0),(2,1,0,0,0,0,0,0),(7,1,0,0,0,0,0,0),(1,2,1,2,1,0,0,0),(1,1,1,1,1,1,1,3)]:
  for raw in I.RAW_CELLS[::7]:
    lam,mu,op=raw
    A=B.base_model(p,lam,mu,op); C=I.build_model(p,I.CellInfo(*raw))
    assert A['N']==C['N']
    assert A['const']==F(C['const_num'],C['const_den'])
    assert A['c']==[F(x,C['cden']) for x in C['cnum']]
    assert len(A['rows'])==len(C['rows'])
    for i,((da,ua),(db,ub)) in enumerate(zip(A['rows'],C['rows'])):
      if {k:F(v) for k,v in da.items()}!=db or F(ua)!=F(ub):
        raise AssertionError(('row mismatch',p,raw,i))
print('independent integer model matches q10_base on samples')
