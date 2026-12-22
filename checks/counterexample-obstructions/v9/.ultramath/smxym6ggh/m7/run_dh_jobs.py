import sys, time, subprocess
sys.path.insert(0,'.'); sys.path.insert(0,'baseline')
from dh_full_check import check_t

for t in map(int,sys.argv[1:]):
    t0=time.time()
    jobs,unkilled,stats=check_t(t)
    assert not unkilled
    items=sorted(jobs)
    inp=f'dh_jobs_t{t}.txt'
    with open(inp,'w') as fh:
        for (m,A1,A2,mu) in items:
            fh.write(f"{m} {A1} {A2} {','.join(map(str,mu)) if mu else '-'}\n")
    r=subprocess.run(['./order3_dp'],stdin=open(inp),capture_output=True,text=True)
    assert r.returncode==0,r.stderr
    lines=r.stdout.strip().splitlines()
    assert len(lines)==len(items),(len(lines),len(items))
    worst=None; bad=0
    out=[]
    for (m,A1,A2,mu),line in zip(items,lines):
        toks=line.split(); d=int(toks[4])
        if d>2*m//3: bad+=1
        gap=d-2*m//3
        if worst is None or gap>worst[0]: worst=(gap,m,A1,A2,mu,d,toks[5] if len(toks)>5 else '')
        # parse output m A1 A2 rest maxD info
        out.append(f"t={t} m={m} A1={A1} A2={A2} mu={','.join(map(str,mu))} maxD={d} Dcrit={2*m//3+1} info={toks[5] if len(toks)>5 else ''}\n")
    with open(f'dh_dp_t{t}.out','w') as fh: fh.writelines(out)
    print(f"t={t}: jobs={len(items)} bad={bad} worst={worst} time={round(time.time()-t0,1)}")
