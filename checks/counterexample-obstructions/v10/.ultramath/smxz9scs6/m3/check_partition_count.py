#!/usr/bin/env python3
"""Exact triangulation of the Delta=43 partition-candidate count 14,008.

Counts partitions of 43 into parts at most 8 by number of parts h via an
exact integer DP.  The scan's recursion restricts to h in [4, Delta-3]
(the h <= Delta-3 bound is the top-heaviness condition delta=Delta-h>=3;
h>=4 follows from n>=5, n<=h+1).  Since min parts for sum 43 with parts<=8
is 6, only h=41,42,43 are excluded by the upper bound.
"""
from collections import defaultdict

D = 43
MAXPART = 8
# dp[h][s] = number of partitions of s into exactly h parts each <= MAXPART
dp = [[0] * (D + 1) for _ in range(D + 1)]
dp[0][0] = 1
for v in range(1, MAXPART + 1):
    for s in range(v, D + 1):
        for h in range(1, D + 1):
            dp[h][s] += dp[h - 1][s - v]
total = sum(dp[h][D] for h in range(D + 1))
restricted = sum(dp[h][D] for h in range(4, D - 3 + 1))
excluded = {h: dp[h][D] for h in range(D + 1) if dp[h][D] and h > D - 3}
print('partitions of 43 into parts <= 8:', total)
print('restricted 4 <= h <= 40:', restricted)
print('excluded h > 40:', excluded)
assert total == 14012, total
assert restricted == 14008, restricted
assert excluded == {41: 2, 42: 1, 43: 1}, excluded
print('PARTITION COUNT DP PASS: 14012 total - 4 top-heavy-inadmissible = 14008')
