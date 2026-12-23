import sys, os, random
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
import export_input as ei
# monkey simple: load rows via load_residual
import load_residual as lr, pairbound as pb
cnt,hits,alive=lr.load_all()
random.seed(31337)
sample=random.sample(alive,500)
rows=[]
for idx,rho in sample:
    h=hits[idx]; n=pb.level_counts(h['lam'],h['alpha_q'])
    aq=h['alpha_q']; rem=h['n']-n[1]-1
    rows.append((idx,rho,h['m'],*[n[u] for u in range(1,10)],aq,rem))
rows.sort()
with open('work/sample500.tsv','w') as f:
    f.write('#idx\trho\tm\tn1\tn2\tn3\tn4\tn5\tn6\tn7\tn8\tn9\taq\trem\n')
    for r in rows: f.write('\t'.join(map(str,r))+'\n')
print('wrote sample500')
