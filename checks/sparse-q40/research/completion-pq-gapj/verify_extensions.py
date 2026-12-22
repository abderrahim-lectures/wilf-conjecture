#!/usr/bin/env python3
"""Exact verification of the extended small-depth sparse frontier:
  q=10: |L|<=37; q=11: <=40; q=12: <=43; q=13: <=44; q=14: <=47;
  q=15: <=50; q=16: <=53; q=17: <=56; q=18: <=59.
Checks every partition and every integer m>=max(20,h+1) with negative B3
margin using (a) B3, (b) the exact B_match max flow, (c) the per-m
two-large-deficit Kunz lemma, and (d) the exact C++ Kunz enumerations of
the finitely many remaining cases.  All arithmetic exact."""
import sys, subprocess, os
sys.path.insert(0,'research/completion-pq-gapj')
from match_b3 import partitions, b_counts_and_match
from fast_b3 import b3_counts
from scan6 import two_large_ok

# Final proved |L| bounds by q (Cmax = |L|-2q)
FRONTIER = {10:37, 11:40, 12:43, 13:44, 14:47, 15:50, 16:53, 17:56, 18:59}
BASE_C = {10:13, 11:13}  # base theorem 2.5 (2q+13)
for q in range(12,19): BASE_C[q]=18  # base theorem 2.4 (2q+18)

# Exact enumerated residual cases: (q,m,lam,Delta,maxD,minW)
ENUM_CASES = [
 (10,20,(5,5,5,5,5,1),26,12,88),
 (11,20,(5,5,5,5,5),25,12,81),
 (11,21,(5,5,5,5,5),25,13,76),
 (11,21,(6,5,5,5,5),26,13,74),
 (11,21,(6,6,5,5,5),27,13,80),
 (11,21,(6,5,5,5,5,1),27,13,82),
 (15,21,(7,7,7,7,7),35,13,104),
]
ENUM_SET = {(q,m,tuple(sorted(lam,reverse=True))) for q,m,lam,D,md,mw in ENUM_CASES}

def run_enums():
    binary='research/completion-pq-gapj/enum_residuals'
    if not os.path.exists(binary):
        subprocess.run(['g++','-O3','-o',binary,'research/completion-pq-gapj/enum_residuals.cpp'],check=True)
    for q,m,lam,D,md,mw in ENUM_CASES:
        out=subprocess.run([binary,str(m),str(q)]+[str(x) for x in lam],
                           capture_output=True,text=True,check=True).stdout
        line=out.splitlines()[0]
        # parse maxD and minW and any_neg
        assert 'any_neg=0' in line, (q,m,lam,line)
        assert f'maxD={md} ' in line and f'minW={mw} ' in line, (q,m,lam,line)
        # independent sufficient inequality W>=rho>=0
        assert md*(q+D) <= m*D, (q,m,lam,md,D)
    print(f"Enumerated cases checked: {len(ENUM_CASES)} (all any_neg=0, maxD*(q+Delta)<=m*Delta)")

def check_frontier():
    for q in range(10,19):
        Cmax = FRONTIER[q]-2*q
        assert Cmax >= BASE_C[q], (q,Cmax)
        for C in range(BASE_C[q]+1, Cmax+1):
            Delta = q+C
            for lam in partitions(Delta, q-1):
                h=len(lam); Ppos,Pany=b3_counts(lam,q)
                mstart=max(20,h+1)
                mhi=(Pany*(q+Delta))//Delta + 1
                for m in range(mstart, mhi+1):
                    B3=min(Pany,Ppos+m-1-h)
                    if m*Delta - B3*(q+Delta) >= 0: continue
                    if two_large_ok(q,m,lam): continue
                    _,_,Bm,_=b_counts_and_match(lam,q,m)
                    if m*Delta - Bm*(q+Delta) >= 0: continue
                    if (q,m,tuple(lam)) in ENUM_SET: continue
                    raise AssertionError(("unresolved",q,C,m,lam))
        print(f"q={q}: all layers C={BASE_C[q]+1}..{Cmax} pass -> |L|<={FRONTIER[q]}")
    print("EXTENDED FRONTIER VERIFIED EXACTLY")

if __name__=='__main__':
    if '--no-enums' not in sys.argv:
        run_enums()
    else:
        print('Enumerated cases assumed from ENUM_CASES cache (already checked)')
    check_frontier()
