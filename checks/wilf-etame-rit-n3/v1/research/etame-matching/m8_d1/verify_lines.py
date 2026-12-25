import re,sys
from search_star import apery,invariants_from_apery
fn=sys.argv[1]; pat=sys.argv[2] if len(sys.argv)>2 else ''
for line in open(fn):
    if not line.startswith('RISKY'): continue
    if pat and pat not in line: continue
    if ' e=2 ' in line: continue
    m=re.search(r'gens (.*)$',line)
    gs=[int(x) for x in m.group(1).split()]
    inv=invariants_from_apery(apery(gs))
    print(gs, {k:inv[k] for k in ('m','q','rho','e','D','vm','margin')}, flush=True)
