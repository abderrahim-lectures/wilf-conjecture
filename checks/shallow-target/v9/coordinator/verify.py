#!/usr/bin/env python3
# Independent coordinator exact checks for Shallow target V:
# (1) D=q-2 boundary Kunz boxes (q=4..8), exact enumeration of all valid Kunz vectors
#     with sum_r max(d_r-1,0)=q-2, rho consistency k_{r0}=q enforced, recomputed invariants.
# Uses only exact Python ints and the compiled C++ exact-integer enumerator dq2_enum.cpp.
import json, os, subprocess, sys
HERE=os.path.dirname(os.path.abspath(__file__))
SRC=os.path.join(HERE,'dq2_enum.cpp'); EXE=os.path.join(HERE,'build_dq2_enum')
subprocess.run(['g++','-O2','-std=c++17',SRC,'-o',EXE],check=True)
EXPECTED={
 (4,16): {'rows':6931777,'viol':0,'eq_rows':0,'eq_n3':0,'minF':1,'minF3':1,'minFopen':5,'openrows':16626},
 (5,14): {'rows':3630657,'viol':0,'eq_rows':0,'eq_n3':0,'minF':2,'minF3':2,'minFopen':4,'openrows':529},
 (6,12): {'rows':1068804,'viol':0,'eq_rows':1,'eq_n3':0,'minF':0,'minF3':1,'minFopen':0,'openrows':0},
 (7,12): {'rows':2310788,'viol':0,'eq_rows':0,'eq_n3':0,'minF':1,'minF3':2,'minFopen':0,'openrows':0},
 (8,12): {'rows':4537981,'viol':0,'eq_rows':0,'eq_n3':0,'minF':1,'minF3':1,'minFopen':0,'openrows':0},
}
out={}
for (q,M),exp in EXPECTED.items():
    p=subprocess.run([EXE,str(q),str(M)],capture_output=True,text=True,check=True)
    line=[ln for ln in p.stdout.splitlines() if ln.startswith('{')][0]
    got=json.loads(line)
    for k,v in exp.items():
        if got[k]!=v: raise SystemExit(f"MISMATCH q={q} M={M} {k}: {got[k]} != {v}")
    out[f"q{q}_m{M}"]={'expected':exp,'got':got}
    print(f"PASS D=q-2 box q={q}, m<={M}: rows={got['rows']} viol={got['viol']} eq_n3={got['eq_n3']} minF_open={got['minFopen']}")
# Also record exact witness for the rare standard equality at q=6,m<=12 (must be n<3).
p=subprocess.run([EXE,'6','12'],capture_output=True,text=True,check=True)
tl=[ln for ln in p.stdout.splitlines() if ln.startswith('FIRST_EQANY')][0]
assert 'n=2' in tl and 'pq=0' in tl, tl
print("PASS equality row at q=6 is standard n=2,pq=0:",tl)
cert={'status':'ALL COORDINATOR DQ2 CHECKS PASSED','boxes':out,'first_eq_q6':tl}
with open(os.path.join(HERE,'coordinator_certificate.json'),'w') as f: json.dump(cert,f,indent=2,sort_keys=True)
print("ALL COORDINATOR DQ2 CHECKS PASSED")
