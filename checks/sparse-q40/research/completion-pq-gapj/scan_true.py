#!/usr/bin/env python3
import sys
sys.path.insert(0,'research/completion-pq-gapj')
from scan6 import scan
# base: q=10,11: C<=13; q=12..18: C<=18
for q in range(10,19):
    base = 13 if q<=11 else 18
    scan(q, base+1, base+2)
