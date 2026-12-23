import sys, os, pickle
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import load_residual as lr
from collections import Counter
cnt,hits,alive=lr.load_all()
byhit=Counter(i for i,r in alive)
# print first 3 alive hits details
for i in list(byhit)[:5]:
    h=hits[i]
    print(i, {k:h[k] for k in ['m','n','alpha_q','h','rho','lam']}, 'alive rhos', sorted(r for j,r in alive if j==i)[:10])
