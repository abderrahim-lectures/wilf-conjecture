import sys
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxw5r45s/m2')
from fractions import Fraction as F
from q9model import build_model, cell_list

def crude(p,lam,mu,op, mode='perj'):
    m=build_model(p,lam,mu,op,with_C=False)
    # group vars by type; cap T[2], level range
    bytype={}
    for i,(ti,j) in enumerate(m['vars']): bytype.setdefault(ti,[]).append((i,j))
    tot=m['const']
    # upper bound negative sum: for each j, c_j * U_j; if c_j<0 max at U_j
    U={}
    for ti,T in enumerate(m['types']):
        if ti not in bytype: continue
        for i,j in bytype[ti]:
            c=m['c'][i]
            if c<0:
                U[j]=U.get(j,0)+T[2]
    for j,u in U.items():
        c=m['c'][bytype[0][0][0]] if False else None
    # get coeff by j
    coeff_by_j={}
    for i,(ti,j) in enumerate(m['vars']): coeff_by_j[j]=m['c'][i]
    for j,u in U.items(): tot+=coeff_by_j[j]*u
    return tot

if __name__=='__main__':
    cells=cell_list()
    bad=[]
    for n in range(3,10):
      for a in range(1,n):
        b=n-a; p=(a,b,0,0,0,0,0)
        for lam,mu,op in cells:
            v=crude(p,lam,mu,op)
            if v<=F(-1): bad.append((n,a,b,str(lam),str(mu),op,v))
    print('crude bad',len(bad))
    from collections import Counter
    print(Counter((x[1],x[2]) for x in bad))
    for x in bad[:30]: print(x,float(x[-1]))
