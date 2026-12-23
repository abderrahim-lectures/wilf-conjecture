#!/usr/bin/env python3
"""Independent exact DP check of the Delta=44 partition count: the number of
integer partitions of 44 with parts in {1,...,8} and 4 <= length <= 41 is
exactly 15761 (the four excluded partitions have lengths 42,43,44)."""
dp = [[0] * 45 for _ in range(45)]  # dp[k][s] = # partitions of s with k parts <=8
dp[0][0] = 1
for part in range(1, 9):
    for k in range(1, 45):
        for s in range(part, 45):
            dp[k][s] += dp[k - 1][s - part]
total = sum(dp[k][44] for k in range(45))
kept = sum(dp[k][44] for k in range(4, 42))
excluded = [(k, dp[k][44]) for k in range(45) if dp[k][44] and not (4 <= k <= 41)]
assert total == 15765
assert kept == 15761
assert excluded == [(42, 2), (43, 1), (44, 1)]
print(f'PASS partition DP: partitions(44,parts<=8)={total}; kept(4<=h<=41)={kept}; excluded={excluded}')
