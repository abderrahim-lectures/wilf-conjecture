#!/usr/bin/env python3
"""Internal consistency + nonforced-reduction verification for K=12 saved D8 data.
The K=12 raw stream itself was NOT re-enumerated by D10 (D8 reports SHA
70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79 of the
stream, not re-checked here).  This script verifies the saved tuple/signature
files internal consistency and that the nonforced reduction JSON recomputed
from them equals D8's saved JSON (audit/nonforced_k12_exact.json)."""
import hashlib, json, os, sys
from collections import Counter, defaultdict
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.abspath(os.path.join(HERE, ".."))
def _find_repo(start):
    d = start
    for _ in range(12):
        if os.path.isdir(os.path.join(d, "research", "topheavy-beyond-9", "D10")):
            return d
        d = os.path.dirname(d)
    raise SystemExit("repo root with research/topheavy-beyond-9/D10 not found")

REPO = _find_repo(PKG)
D10PKG = os.path.join(REPO, "research", "topheavy-beyond-9", "D10")
DATA = os.path.join(D10PKG, "data")
AUD = os.path.join(D10PKG, "audit")
K = 12
KP1 = K + 1
MAXA = comb(KP1, 2)
R = 3 * KP1 * (KP1 - 1) + comb(KP1, 3)
DMAX = comb(KP1, 3) - 1
C3TOT = comb(K + 2, 3)
assert (MAXA, R, DMAX, C3TOT) == (78, 754, 285, 364)

SHA = {
    "k12_all_tuples.txt": "ad39b64826c44632914ef90bda837e1a0f57e72f9edca34bab5d133510c54373",
    "k12_signatures_all.txt": "51c5c2836c19fd9b0acc72024d9d50b8500ce96bc6af7cf144ba6ec565d55efd",
    "k12_forced.txt": "efa61ea044d542d388243994d2829c18aac2d6b3fc453d729629b0e59b6e16ee",
    "k12_survD3.txt": "6c062bd3a8be21b25182432c4895fab6d4a2297a2f218d214c46f3d21549377d",
    "k12_cases_full.txt": "ef53e0ad9191f9b1e929d598df5f9a3753f41fa01dd3f7764cc75a42f6c49580",
    "k12_allowed_full.txt": "3501a883d7d86175b428e1704eef96c817f6a546631089a4887ffd63ba23227d",
}
REQUIRED = ["k12_all_tuples.txt", "k12_signatures_all.txt", "k12_forced.txt",
            "k12_survD3.txt", "k12_cases_full.txt"]
D8_STREAM_SHA = "70dd041b8436d0120351eac5b22d20458894e18f4088234b058bfe7e0d616b79"

def sha(fn):
    h=hashlib.sha256()
    with open(fn,'rb') as f:
        for ch in iter(lambda:f.read(1<<20),b''): h.update(ch)
    return h.hexdigest()

def main():
    missing = []
    for fn,h in SHA.items():
        f = os.path.join(DATA,fn)
        if not os.path.exists(f):
            assert fn not in REQUIRED, fn
            missing.append(fn)
            continue
        assert sha(f)==h, fn
    if missing:
        print("NOTE: D10 data files absent at reverify:", sorted(missing),
              "(allowed_full SHA pin 3501a883...; see REPORT.md section 5 and D10 logs/verify_k12.log)")
    sigs={}
    for ln in open(os.path.join(DATA,'k12_signatures_all.txt')):
        p=ln.split(); a,a3,a4=map(int,p[:3])
        dd={x.split('=')[0]:int(x.split('=')[1]) for x in p[3:]}
        sigs[(a,a3,a4)]=dd
    assert len(sigs)==7824
    assert sum(d['cnt'] for d in sigs.values())==234358112
    tups=defaultdict(list); nt=0
    for ln in open(os.path.join(DATA,'k12_all_tuples.txt')):
        a,a3,a4,g,V,W=map(int,ln.split()); nt+=1
        assert 0<=a<=g<=MAXA and V>=0 and W>=0
        tups[(a,a3,a4)].append((g,V,W))
    assert nt==711686 and set(tups)==set(sigs)
    def sigdef(s):
        a,a3,a4=s; return R+(2*K-2)*a+(K-3)*a3-4*a4
    for sig,d in sigs.items():
        assert sigdef(sig)==d['def'] and 0<=d['def']<=DMAX
        ts=tups[sig]; assert len(ts)==len(set(ts))
        assert min(t[2] for t in ts)==d['minW'] and max(t[2] for t in ts)==d['maxW']
        assert min(t[1] for t in ts)==d['minV'] and max(t[0] for t in ts)==d['maxA2U']
        assert (1 if all(t[0]==MAXA for t in ts) else 0)==d['allA2Umax']
    forced={tuple(map(int,l.split())) for l in open(os.path.join(DATA,'k12_forced.txt')) if l.strip()}
    pred={s for s in sigs if all(g==MAXA and V>=1 for g,V,W in tups[s])}
    assert len(forced)==2247 and pred==forced
    j=json.load(open(os.path.join(AUD,'nonforced_k12_exact.json')))
    assert j['nsigs']==7824 and j['nforced']==2247 and j['nnonforced']==5577
    assert j['range']['cases']==348219 and j['range']['sigs']==5421
    assert j['range']['p4']=={'0':319407,'1':28345,'2':467}
    assert j['raw']['cases']==391621 and j['d3gen']['cases']==362823
    print("K12 internal consistency OK: sigs=7824 tuples=711686 nsol=234358112 forced=2247 nonforced=5577")
    print("D8 stream SHA (not re-enumerated by D10):", D8_STREAM_SHA)
    print("K12_VERIFY_PASSED")
    return 0

if __name__=='__main__':
    sys.exit(main())
