import sys, os
from collections import Counter
M7='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxym6ggh/m7'
sys.path.insert(0, M7)
from run_dp_cpp import parse_classifier, stabilized_pairs
t=27
S=parse_classifier(os.path.join(M7,'ce_t27.out'))
print('survivors', len(S))
bad=[]; qmins=Counter(); bad41=[]
for key,(h,pa,pp,msat,coef,const,q0) in S.items():
    A1,A2,rest=key
    M=max(rest) if rest else 0
    qmin=max(41,2*M+2)
    qmins[qmin]+=1
    if not (qmin-A1-A2-1 > M and qmin-2*A1-1 > M):
        bad.append((key,M,qmin,41-A1-A2-1-M,41-2*A1-1-M))
    if not (41-A1-A2-1>M and 41-2*A1-1>M):
        bad41.append((key,M))
print('qmin distribution max', max(qmins), 'top', sorted(qmins.items())[-10:])
print('closure failures at qmin', len(bad), bad[:10])
print('closure failures at q=41', len(bad41), bad41[:5])
stab=stabilized_pairs(S,t)
print('stabilized pairs', len(stab))
ms=Counter(m for (_,m) in stab)
print('m max', max(ms), 'm dist', sorted(ms.items())[:40])
print('max h', max(v[0] for v in S.values()), 'max pa', max(v[1] for v in S.values()))
