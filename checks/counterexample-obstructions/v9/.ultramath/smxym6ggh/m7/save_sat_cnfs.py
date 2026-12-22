import sys, os, tarfile, io, json, hashlib, time
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from collect_sat import sat_needed_cases
from sat_kunz import build_cnf

t0=time.time()
rows=[json.loads(l) for l in open('certs/sat_certificates.jsonl')]
bylookup={(r['t'],r['origin'],r['q'],tuple(r['A']),tuple(r['mu']),r['m'],r['rho']):r for r in rows}
os.makedirs('certs',exist_ok=True)
with tarfile.open('certs/sat_cnfs.tar.gz','w:gz') as tf:
    for t in [27,28,29,30]:
        for (origin,q,A,mu,m,Db) in sat_needed_cases(t):
            lam=[q-a for a in A]+list(mu)
            for rho in range(m-1):
                ok,nv,cls=build_cnf(q,lam,m,rho)
                assert ok
                text=('p cnf %d %d\n'%(nv,len(cls)))+''.join(' '.join(map(str,c))+' 0\n' for c in cls)
                data=text.encode()
                rec=bylookup[(t,origin,q,tuple(A),tuple(mu),m,rho)]
                assert hashlib.sha256(data).hexdigest()==rec['cnf_sha256']
                name=f"t{t}_{origin}_q{q}_m{m}_rho{rho}_{rec['cnf_sha256'][:12]}.cnf"
                ti=tarfile.TarInfo(name); ti.size=len(data); ti.mtime=0
                tf.addfile(ti, io.BytesIO(data))
print("wrote certs/sat_cnfs.tar.gz size", os.path.getsize('certs/sat_cnfs.tar.gz'), "time", round(time.time()-t0,1))
