#!/usr/bin/env python3
"""Fast exact CNF coverage/status and scan-regeneration checks for C=45,46,47."""
import os,json,collections
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.abspath(os.path.join(HERE,'..'))
CERT=os.path.join(PKG,'certs'); LOG=os.path.join(PKG,'logs')
for C in [45,46,47]:
    tf=[json.loads(l) for l in open(f'{CERT}/tasks_C{C}_needed.jsonl') if l.strip()]
    kf=[json.loads(l) for l in open(f'{CERT}/kunz_C{C}_needed.jsonl') if l.strip()]
    ts=collections.Counter((t['q'],t['L'],tuple(t['lam']),t['m'],t['T'],t['rho']) for t in tf)
    ks=collections.Counter((r['q'],r['L'],tuple(r['lam']),r['m'],r['T'],r['rho']) for r in kf)
    assert ts==ks and all(v==1 for v in ks.values()) and len(tf)==len(kf)==sum(ts.values())
    assert all(r['status'] in ('unsat','empty') for r in kf)
    st=collections.Counter(r['status'] for r in kf)
    # regen residual comparison
    def load_res(path):
        c=collections.Counter()
        for l in open(path):
            if l.strip():
                r=json.loads(l)
                c[(r['q'],r['L'],r['C'],r['m'],r['T'],r['h'],r['Ppos'],r['Pany'],r['Bmatch'],tuple(r['lam']))]+=1
        return c
    a=load_res(f'{CERT}/res_C{C}_ours.jsonl'); b=load_res(f'{LOG}/regen_C{C}_residuals.jsonl')
    assert a==b
    print(f'C={C} PASS tasks={len(kf)} statuses={dict(st)} regen_rows={sum(b.values())}')
print('ALL CNF/REGEN CHECKS PASSED')
