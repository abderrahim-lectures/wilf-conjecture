#!/usr/bin/env python3
import hashlib, os
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..'))
def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for c in iter(lambda:f.read(1<<20),b''): h.update(c)
    return h.hexdigest()
files=[]
for dp,dn,fn in os.walk(HERE):
    for n in fn:
        p=os.path.join(dp,n)
        if p.endswith('SHA256SUMS') or '__pycache__' in p: continue
        if os.path.basename(p) in ('row_prune','row_verify','enum_signatures_fast'): continue
        files.append(os.path.relpath(p,ROOT))
files.sort()
with open(os.path.join(HERE,'SHA256SUMS'),'w') as f:
    for rel in files:
        f.write('%s  %s\n'%(sha(os.path.join(ROOT,rel)),rel))
print('MANIFEST entries',len(files))
