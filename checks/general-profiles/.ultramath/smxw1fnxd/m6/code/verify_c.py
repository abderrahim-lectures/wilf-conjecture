import subprocess, sys
sys.path.insert(0,'.')
from ns import kunz_to_apery, invariants_from_apery
for m in [5,6,7]:
    out = subprocess.check_output(['./enum_kunz',str(m),'7']).decode().split()
    # enum_kunz writes to file only; with out NULL doesn't print vectors. use /dev/stdout? modify
