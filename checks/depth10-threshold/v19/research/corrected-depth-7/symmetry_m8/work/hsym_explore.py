import sys
from fractions import Fraction as F
sys.path.insert(0,'../../../research/corrected-depth-6/farey_m7/code')
from h_farey import farey_sequence, G_mid

def H_full(q,n):
    fs=farey_sequence(q)
    vals=[]
    for i in range(len(fs)-1):
        a,b=fs[i]; c,d=fs[i+1]
        vals.append(G_mid(q,n,a,b,c,d))
    m=min(vals)
    opt=[(fs[i][0],fs[i][1],fs[i+1][0],fs[i+1][1]) for i,v in enumerate(vals) if v==m]
    return m,opt,fs

def refl_cell(cell):
    a,b,c,d=cell
    # (a/b, c/d) -> (1-c/d, 1-a/b) = ((d-c)/d, (b-a)/b)
    return (d-c,d,b-a,b)

for q in range(7,13):
  for n in range(3,q):
    m,opt,fs=H_full(q,n)
    optset=set(opt)
    imgs=set(refl_cell(c) for c in opt)
    inv=(imgs==optset)
    fixed=[c for c in opt if refl_cell(c)==c]
    print(q,n,'H=',m,'#opt=',len(opt),'refl_invariant=',inv,'#fixed_opt=',len(fixed),'opt=',opt if len(opt)<=3 else str(opt[:3])+'...')
