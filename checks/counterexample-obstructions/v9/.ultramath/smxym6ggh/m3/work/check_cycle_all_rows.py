import glob, os, math, sys
from fractions import Fraction
def A1kill(t):
    for A in range(1,10000):
        # floor(9 + 2(t+5)/(A-1)) <=13 for A>=2
        if A>=2 and (9 + (2*(t+5))//(A-1)) <= 13:
            return A
    raise Exception
def check_file(fn):
    # infer t from filename
    base=os.path.basename(fn)
    t=int(base.split('_t')[1].split('.')[0])
    K=A1kill(t)
    qstab=t+7*K+1
    bad=[]; n=0; maxA=0
    for line in open(fn):
        line=line.strip()
        if not line: continue
        toks=line.split()
        m=int(toks[0]); A1=int(toks[1]); A2=int(toks[2])
        rest=[] if toks[3]=='-' else [int(x) for x in toks[3].split(',')]
        M=max(rest) if rest else 0
        qeff=max(qstab,2*M+2,2*A2-1,41)
        # closure inequalities at qeff
        if not (qeff-A1-A2-1>M and qeff-2*A1-1>M and 2*M<qeff-1):
            bad.append((m,A1,A2,M,qeff))
        n+=1; maxA=max(maxA,A1+A2+M)
    return t,K,qstab,n,len(bad),bad[:3],maxA
files=sorted(glob.glob('../../../.ultramath/smxy17dm3/m7/dp_input_t*.txt'))
files+=sorted(glob.glob('../../../.ultramath/smxym6ggh/m7/dp_input_t*.txt'))
for fn in files:
    print(os.path.basename(fn), check_file(fn))
