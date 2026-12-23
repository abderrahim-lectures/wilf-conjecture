# Complete classification of the Boolean truncation defect for n>=5 (m3, accepted)

Coordinator package for the accepted m3 submission of swarm `smxzjkzvg`
(direction d6). All assertions use Python integers only.

Single reproduction command (~17 s):

```sh
python3 research/corrected-depth-6/boolean/verify_boolean_classification.py
```

## Theorem (n>=5, all q>=4)

For n>=5 and q>=4, (BT) holds iff one of:
1. n=5 and q in {8,12};
2. n>=6 and 5 <= q <= n-1;
3. n>=6 and q = a n + b + 1 with 1 <= a <= n-3, 1 <= b <= n-2-a.

Every hold satisfies max_k F_q^(k)(n) = Slack_q(n); no q>T=(n-1)(n-2)
satisfies (BT). Combined with the accepted all-q failures for n=2
(Theorem E.3 of corrected-depth-4) and n=3,4 (Theorem G.2 of
corrected-depth-5), this classifies (BT) for every q>=4, n>=2.

Corollaries: for q<T the sporadic hold sets are explicit (n=5: only q=8;
n>=6: 5<=q<=n-1 or the same formula with (a,b)!=(n-3,1)); for the
small-n strip q>200, (BT) holds iff n>=6 and q=an+b+1 with the same
bounds.

## Exact verifier results (coordinator rerun, exit 0)

* 1,073 algebraic-reduction cells (q=4..40, n=2..30);
* literal (BT) vs closed form: 2,747 cells q=4..70, 25,450 cells
  q=201..300, 20,882 cells of the accepted q=4..200 table, 0 mismatches;
* 22,648 threshold non-integrality/spacing values; 392 automatic
  inequalities, tie_hits=0; n=5 exception table; count formula n=5..30;
  small-n strip q=201..300.

Deterministic certificate SHA-256
`b50cbc01d35dc7517439f6e95ed3f4a4bb6a8348892b49a1ac7c9e24599c9ee5`.
`PROOF.md`, `REPORT.md`, `verify_boolean_classification.py`,
`certificate.json`, `SHA256SUMS` are the accepted m3 files.
