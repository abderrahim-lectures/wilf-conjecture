#!/usr/bin/env python3
"""Coordinator check of the m8 gcd erratum: full unfiltered enumeration logs
and coprime subset logs both have the claimed minima, and the unfiltered
counts are the valid support-{1,2} counts (gcd=1 is not required because
S contains [c,infinity))."""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
B = os.path.join(HERE, 'audit_m8_support_farey', 'logs')
def read(fn): return open(os.path.join(B, fn)).read()
full8 = read('finite_q8_n3_M120.log')
sub8 = read('finite_q8_n3_M120_coprime.log')
full9 = read('finite_q9_n3_M182.log')
sub9 = read('finite_q9_n3_M182_coprime.log')
need_full8 = ['prof0 count=6342410 min_W0=-6','prof1 count=20688842 min_W0=1','prof2 count=21901143 min_W0=-3']
need_sub8 = ['prof0 count=5251502 min_W0=-6','prof1 count=17249197 min_W0=1','prof2 count=18266319 min_W0=-3']
need_full9 = ['prof0 count=35778893 min_W0=-9','prof1 count=115053605 min_W0=0','prof2 count=120292030 min_W0=-1']
need_sub9 = ['prof0 count=29738026 min_W0=-9','prof1 count=96053473 min_W0=0','prof2 count=100446533 min_W0=-1']
for log, needs in [(full8,need_full8),(sub8,need_sub8),(full9,need_full9),(sub9,need_sub9)]:
    for s in needs:
        assert s in log, (s, log[:200])
print('M8 full-universe and coprime-subset logs both checked; unfiltered logs are authoritative for all valid semigroups.')
