import sys, os
M7='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxym6ggh/m7'
sys.path.insert(0,M7)
from run_dp_cpp import parse_classifier, stabilized_pairs
S=parse_classifier(os.path.join(M7,'ce_t27.out'))
stab=stabilized_pairs(S,27)
items=sorted(stab, key=lambda x:(x[0][0],x[0][1],x[0][2],x[1]))
with open('out/dp_input_t27.txt','w') as fh:
    for (key,m) in items:
        A1,A2,rest=key
        fh.write(f"{m} {A1} {A2} {','.join(map(str,rest)) if rest else '-'}\n")
print('total pairs',len(items))
# also write first 300 for benchmark
with open('out/dp_input_t27_head300.txt','w') as fh:
    for (key,m) in items[:300]:
        A1,A2,rest=key
        fh.write(f"{m} {A1} {A2} {','.join(map(str,rest)) if rest else '-'}\n")
