# Boolean truncation-defect for q > 60 (direction d2, member m3)

All assertions below use exact integer/rational arithmetic.  The finite
statements are verified by `verify.py` (Python `int` only, no floats) and
summarised in `certificate.json`; the analytic statements are proved here.

## 0. Definitions

For integers `q >= 4`, `n >= 2`:
```
B_q^(k)(n) = (q-k) (n^2 - C(n+k-1,k)),       1 <= k <= q,
B_q(n)     = min_{1<=k<=q} B_q^(k)(n),
Phi_q(n)   = B_q^(q-1)(n) = n^2 - C(n+q-2,q-1),
Delta_q(n) = Phi_q(n) - B_q(n),
Slack_q(n) = Delta_q(n) - Delta_{q-1}(n),
F_q^(k)(n) = q C(n+k-2,k) - (n-1) C(n+k-2,k-1) - C(n+q-3,q-1),  2<=k<=q,
M_noB_q(n) = -(n-1)n - C(n+q-3,q-1).
```
The Boolean truncation-defect inequality is
```
I(q,n):   max( max_{2<=k<=q} F_q^(k)(n), M_noB_q(n) ) <= Slack_q(n).
```
We shall prove `I(q,n)` for all `q > 60` (indeed for all `q >= 17`) on the
interval `ceil((q+2)/2) <= n <= q-2`, for all `n >= q+1` when `q >= 5`, and
show it fails at `n = q-1, q` and at `n = 2`.  For fixed `n >= 3` we prove
`I(q,n)` fails for all sufficiently large `q` (with the exact asymptotic ratio).
The remaining finite range below the interval is tabulated exactly for
`q <= 200`.

## 1. Elementary algebraic identities

Write `C = C(n+q-3,q-1)`.

1. `F_q^(q-1)(n) = 0` for all `q >= 2`.  Indeed
   `C(n+q-3,q-1) = (n-1)/(q-1) C(n+q-3,q-2)` because
   `C(N,k)/C(N,k-1) = (N-k+1)/k` with `N=n+q-3, k=q-1`.  Hence
   `q C(N,q-1) - (n-1) C(N,q-2) = (n-1) C(N,q-2) [q/(q-1)-1] = C(N,q-1)`.
2. `F_q^(q)(n) = -C`.  Indeed
   `q C(n+q-2,q) = q * (n-1)/q * C(n+q-2,q-1) = (n-1)C(n+q-2,q-1)`,
   which cancels the middle term, leaving `-C(n+q-3,q-1)`.
3. `M_noB_q(n) < F_q^(q)(n)` for `n >= 2`, since
   `M_noB_q(n) = -(n-1)n - C < -C = F_q^(q)(n)`.
   Consequently
   `max(max_k F_q^(k)(n), M_noB_q(n)) = max_{2<=k<=q} F_q^(k)(n)`.

So `I(q,n)` is equivalent to `max_{2<=k<=q} F_q^(k)(n) <= Slack_q(n)`.

## 2. Lemma 1 (maximiser of F)

**Lemma 1.** Let `q >= 4`, `n >= 2`, and
`ceil((q+2)/2) <= n <= q+1`.  Then
```
max_{2<=k<=q} F_q^(k)(n) = F_q^(q-2)(n).
```
**Proof.**  Put
```
a_k = (q-k)/k * C(n+k-2,k-1)  (2 <= k <= q-1),    a_q = 0.
```
Since `F_q^(k)(n) = (n-1) a_k - C(n+q-3,q-1)`, it suffices to maximise `a_k`.
For `2 <= k <= q-2`, using `C(n+k-1,k)/C(n+k-2,k-1) = (n+k-1)/k`, one gets
```
a_{k+1}/a_k = (q-k-1)(n+k-1) / ((q-k)(k+1)).
```
Therefore
```
a_{k+1} - a_k = a_k * D_k / ((q-k)(k+1)),
D_k := (q-k-1)(n+k-1) - (k+1)(q-k) = q(n-2) - n + 1 - k(n-1).
```
`D_k` is strictly decreasing in `k` (difference `-(n-1)`).  Its two last
values are
```
D_{q-3} = 2n - q - 2,       D_{q-2} = n - q - 1.
```
If `ceil((q+2)/2) <= n <= q+1`, then `D_{q-3} >= 0` and `D_{q-2} <= 0`.
Since `D_k` decreases, `D_k >= 0` for all `2 <= k <= q-3` and `D_{q-2} <= 0`.
Hence
`a_2 <= a_3 <= ... <= a_{q-2}` and `a_{q-1} <= a_{q-2}`.
Also `a_q = 0 < a_{q-2}` (as `q >= 4`, `n >= 2`).  Thus `a_{q-2}` is a maximum
of `a_k` over `2 <= k <= q`; equivalently `F_q^(q-2)(n)` is a maximum of
`F_q^(k)(n)`.  QED

## 3. Lemma 2 (minimiser of B)

**Lemma 2.** Let `Q >= 10`, `max(9, ceil(Q/2)) <= n <= Q-1`.  Then
```
B_Q(n) = B_Q^(Q-2)(n) = 2 (n^2 - C(n+Q-3, Q-2)).
```
**Proof.**  Put `c_k = C(n+k-1,k)` (strictly increasing in `k`, positive) and
```
w_k = (Q-k)(c_k - n^2)  (1 <= k <= Q-1);   w_Q = 0.
```
Since `B_Q^(k) = -w_k` for `k <= Q-1` and `B_Q^(Q)=0`, it suffices to show
`w_{Q-2} >= w_k` for all `k <= Q-1` and `w_{Q-2} > 0`.

Using `c_{k+1} = (n+k)/(k+1) c_k`,
```
E_k := w_{k+1} - w_k = c_k * [ n(Q-k-1) - Q ] / (k+1) + n^2.
```
For `1 <= k <= Q-3` we have `Q-k-1 >= 2`, hence
`n(Q-k-1) >= 2n >= 2 ceil(Q/2) >= Q`.  If the bracket is positive then
`E_k > 0`; if it is zero then `E_k = n^2 > 0`.  Thus
`w_1 < w_2 < ... < w_{Q-2}`.

For `k = Q-2`,
```
E_{Q-2} = w_{Q-1} - w_{Q-2} = c_{Q-2} (n-Q)/(Q-1) + n^2
        = n^2 - c_{Q-2} (Q-n)/(Q-1).
```
Since `n <= Q-1`, `Q-n >= 1`.  We claim `c_{Q-2} > (Q-1)^3`; then
`c_{Q-2}(Q-n) > (Q-1)^3 >= n^2 (Q-1)` (as `n <= Q-1`), so `E_{Q-2} < 0`
and `w_{Q-1} < w_{Q-2}`.

To prove the claim: from `n >= 9`,
`c_{Q-2} = C(n+Q-3,Q-2) >= C(Q+6,Q-2) = C(Q+6,8)`.
For `Q = 10`, `C(16,8) = 12870 > 729 = 9^3 = (Q-1)^3`.  Moreover
`C(Q+7,8)/C(Q+6,8) = (Q+7)/(Q-1)` while `((Q)/(Q-1))^3` is the growth of
`(Q-1)^3`; the inequality `(Q+7)/(Q-1) > Q^3/(Q-1)^3` is equivalent to
`(Q+7)(Q-1)^2 > Q^3`, i.e. `5Q^2 - 13Q + 7 > 0`, true for `Q >= 2`.
Induction gives `C(Q+6,8) > (Q-1)^3` for all `Q >= 10`.

Finally `w_{Q-2} > 0` because `c_{Q-2} > (Q-1)^3 > n^2` (as `n <= Q-1`).
Hence `-w_{Q-2} < 0 = B_Q^(Q)`, and `B_Q^(k) = -w_k >= -w_{Q-2}` for
`1 <= k <= Q-1`.  So `B_Q^(Q-2)` is the minimum.  QED

## 4. Theorem B (the interval `ceil((q+2)/2) <= n <= q-2`, all q >= 17)

**Theorem B.** Let `q >= 17` and `ceil((q+2)/2) <= n <= q-2`.  Then
```
I(q,n) holds, and in fact  max_{2<=k<=q} F_q^(k)(n) = Slack_q(n) = F_q^(q-2)(n).
```
**Proof.**  Put `u = C(n+q-4,q-3)`.

Apply Lemma 2 with `Q = q`: since `q >= 17`,
`ceil((q+2)/2) >= 10 >= max(9, ceil(q/2))` and `n <= q-2 <= q-1`, so
`B_q(n) = 2(n^2 - C(n+q-3,q-2))`.
Apply Lemma 2 with `Q = q-1 >= 16`: we have
`ceil((q+2)/2) >= max(9, ceil((q-1)/2))` and `n <= q-2 = (q-1)-1`, so
`B_{q-1}(n) = 2(n^2 - C(n+q-4,q-3)) = 2(n^2 - u)`.

Using `C(n+q-3,q-2) = (n+q-3)/(q-2) * u` and
`C(n+q-2,q-1) = (n+q-2)/(q-1) * C(n+q-3,q-2)`, a direct calculation
gives
```
Delta_q(n)   = -n^2 + u (q-n)(n+q-3) / ((q-1)(q-2)),
Delta_{q-1}(n) = -n^2 + u (q-1-n)/(q-2).
```
Hence
```
Slack_q(n) = u * [ (q-n)(n-2) + q-1 ] / ((q-1)(q-2)).
```
On the other hand, by Lemma 1 (valid since `ceil((q+2)/2) <= n <= q-2 <= q+1`),
`max_k F_q^(k)(n) = F_q^(q-2)(n)`.  From
`C(n+q-4,q-2) = (n-1)/(q-2) u` and
`C(n+q-3,q-1) = (n-1)(n+q-3)/((q-1)(q-2)) u`, one gets
```
F_q^(q-2)(n) = u (n-1)(q+1-n) / ((q-1)(q-2)).
```
The two numerators are identically equal:
`(n-1)(q+1-n) = nq - n^2 + 2n - q - 1 = (q-n)(n-2) + q - 1`.
Thus `max_k F_q^(k)(n) = Slack_q(n)`.  By §1, `M_noB` is dominated by
`F_q^(q)(n) <= max_k F`, so `I(q,n)` holds with equality.  QED

Remark: the theorem gives the exact equality observed empirically for
`17 <= q <= 60`; the proof is valid for all `q >= 17` (in particular all
`q > 60`).

## 5. Theorem A (large n: n >= q+1)

**Lemma 3.** Let `Q >= 4` and `n >= Q+1`.  Then
`B_Q(n) = B_Q^(Q-1)(n) = Phi_Q(n)` and `Delta_Q(n) = 0`.

**Proof.**  Keep `c_k = C(n+k-1,k)`, `w_k = (Q-k)(c_k - n^2)`.  With the
formula for `E_k` from Lemma 2:
* for `1 <= k <= Q-3`, `n(Q-k-1) >= 2n >= 2Q+2 > Q`, so `E_k > 0`;
* for `k = Q-2`, `E_{Q-2} = c_{Q-2}(n-Q)/(Q-1) + n^2 > 0` because `n-Q >= 1`.
Hence `w_1 < ... < w_{Q-1}`.  It remains to see `w_{Q-1} > 0`, i.e.
`C(n+Q-2,Q-1) > n^2`.

For fixed `Q >= 4`, the ratio of `c_{Q-1}(n+1)/c_{Q-1}(n) = (n+Q-1)/n`.
Comparing with `(n+1)^2/n^2`, we need `(n+Q-1)/n > (n+1)^2/n^2`, i.e.
`n(Q-3) > 1`, true for `n >= Q+1 >= 5` and `Q >= 4` (for `Q=4`,
`n(Q-3)=n>=5>1`).  So it suffices to check `n = Q+1`:
`C(2Q-1,Q-1) >= (Q+1)^2`.  For `Q=4`, `C(7,3)=35 >= 25`; the ratio
`C(2Q+1,Q)/C(2Q-1,Q-1) = 2(2Q+1)/(Q+1)` exceeds `((Q+2)/(Q+1))^2` for
`Q >= 4`, so induction gives the claim.

Thus `w_{Q-1}` is the maximum of `w_k` over `1 <= k <= Q` (with `w_Q=0`), and
`B_Q^(Q-1) = -w_{Q-1}` is the minimum.  As `B_Q^(Q-1) = Phi_Q(n)`, we obtain
`B_Q(n) = Phi_Q(n)` and `Delta_Q(n)=0`.  QED

**Theorem A.** For every `q >= 5` and every `n >= q+1`,
`I(q,n)` holds with equality:
`max_{2<=k<=q} F_q^(k)(n) = Slack_q(n) = 0` (attained at `k=q-1`).
For `q=4` and every `n >= 5`, `I(4,n)` fails:
`Slack_4(n) = -n(n-1)/2` while `max_k F_4^(k)(n) >= F_4^(3)(n) = 0`.

**Proof.**  Let `q >= 5`, `n >= q+1`.  By Lemma 3 with `Q=q` (as `q >= 5 >= 4`
and `n >= q+1`) and with `Q=q-1 >= 4` (as `n >= q+1 >= q = (q-1)+1`),
`Delta_q(n)=Delta_{q-1}(n)=0`, hence `Slack_q(n)=0`.

For the `F`-maximiser, recall `D_k = q(n-2) - n + 1 - k(n-1)` and
`a_{k+1}-a_k = a_k D_k/((q-k)(k+1))` for `2 <= k <= q-2`.
Here `D_{q-2} = n-q-1 >= 0`, and `D_k` decreases in `k`, so `D_k >= 0` for
`2 <= k <= q-2`.  Thus `a_2 <= ... <= a_{q-1}`, and `a_q=0 < a_{q-1}`, so the
maximum is at `k=q-1`.  By §1, `F_q^(q-1)(n)=0`, hence
`max_k F_q^(k)(n)=0`.  Since `M_noB < F_q^(q) <= 0`, `I(q,n)` holds.

For `q=4, n>=5`: `Delta_4(n)=0` by Lemma 3 (`Q=4, n>=5`), while
`Phi_3(n) = n^2 - C(n+1,2) = n(n-1)/2 > 0` and
`B_3(n) = min(2(n^2-n), n(n-1)/2, 0) = 0`, so `Delta_3(n)=n(n-1)/2` and
`Slack_4(n)=-n(n-1)/2`.  Also `F_4^(3)(n)=0` by §1, so `max_k F = 0 > Slack`. QED

## 6. Boundary cases `n=q-1`, `n=q`, and `n=2`

**Lemma 4.** For every `Q >= 4`, `Delta_Q(Q) = 0`.

**Proof.**  Let `n=Q` in the `w`-analysis of Lemma 2.  For `1<=k<=Q-3`,
`n(Q-k-1)=Q(Q-k-1)>=2Q>Q`, so `E_k>0`; for `k=Q-2`,
`E_{Q-2}=c_{Q-2}(Q-Q)/(Q-1)+Q^2=Q^2>0`.  Hence `w_1<...<w_{Q-1}`.
Moreover `c_{Q-1}=C(2Q-2,Q-1)>Q^2`: for `Q=4`, `20>16`; for `Q>=5`,
`C(2Q-2,Q-1) >= C(2Q-2,2) = (Q-1)(2Q-3) > Q^2` iff `Q^2-5Q+3>0`, true for
`Q>=5`.  So `w_{Q-1}>0`, `B_Q^(Q-1)` is the minimum, and
`B_Q(Q)=Phi_Q(Q)`, giving `Delta_Q(Q)=0`.  QED

**Theorem C1 (`n=q` fails for all q >= 5).**
For `q >= 5`, `Delta_q(q)=Delta_{q-1}(q)=0`, `Slack_q(q)=0`,
`max_k F_q^(k)(q) = F_q^(q-2)(q) = C(2q-4,q-3)/(q-2) = Catalan(q-2) > 0`.

**Proof.**  `Delta_q(q)=0` is Lemma 4.  For `Delta_{q-1}(q)`, use Lemma 3 with
`Q=q-1 >= 4` and `n=q=Q+1`.  So `Slack_q(q)=0`.  For `n=q`,
`D_{q-3}=q-2>0` and `D_{q-2}=-1<0`; since `D_k` decreases, the maximum of
`a_k` is at `k=q-2`.  Direct substitution into `F_q^(q-2)(q)` gives
`C(2q-4,q-3)/(q-2) = C(2q-4,q-2)/(q-1) = Catalan(q-2) > 0`.  Hence
`max_k F > 0 = Slack`.  QED

**Theorem C2 (`n=q-1` fails for all q >= 5).**
For `q >= 7`,
```
Slack_q(q-1) = 2 C(2q-5,q-3)/(q-1) - (q-1)^2,
max_k F_q^(k)(q-1) = F_q^(q-2)(q-1) = 2 C(2q-5,q-3)/(q-1),
```
so `max_k F - Slack = (q-1)^2 > 0`.  For `q=5,6`, `Slack_q(q-1)=0` and
`max_k F = 2 C(2q-5,q-3)/(q-1) = 5, 14 > 0`.

**Proof.**  For `q>=10`, `n=q-1` satisfies the hypotheses of Lemma 2 with
`Q=q`; for `q=7,8,9` the identity `B_q(n)=B_q^(q-2)(n)` is checked directly
by `verify.py` (and also follows from the same `E_k` inequalities).  Hence
`Delta_q(q-1) = - (q-1)^2 + u (q-n)(n+q-3)/((q-1)(q-2))` with `u=C(2q-5,q-3)`
and `q-n=1, n+q-3=2q-4`; this evaluates to
`2 C(2q-5,q-3)/(q-1) - (q-1)^2`.  Since `Delta_{q-1}(q-1)=0` by Lemma 4,
this is `Slack_q(q-1)`.  For `n=q-1`, `D_{q-3}=q-4>0`,
`D_{q-2}=-2<0`, so the `F`-maximum is at `k=q-2`, and the formula
`F_q^(q-2)(n) = u (n-1)(q+1-n)/((q-1)(q-2))` with `n=q-1` gives
`2C(2q-5,q-3)/(q-1)`.  For `q=5,6` the values follow by direct evaluation
(included in the verifier).  QED

**Theorem C3 (`n=2` fails for all q >= 4).**
For every `q >= 4`,
```
B_q(2) = - floor((q-3)^2/4),
Delta_q(2) = 4-q + floor((q-3)^2/4),
Slack_q(2) = -1 + floor((q-3)^2/4) - floor((q-4)^2/4),
max_k F_q^(k)(2) = F_q^(2)(2) = q-3,
```
and `q-3 > Slack_q(2)`, so `I(q,2)` fails.

**Proof.**  `B_q^(k)(2) = (q-k)(3-k)`.  Writing `d=q-k` this is
`d(d-(q-3))`, a convex quadratic in `d`; its minimum over integers `d` is
`-floor((q-3)^2/4)` (attained at `d` nearest `(q-3)/2`, which lies in
`[1,q-1]` for `q>=4`; the value at `k=q` is 0, larger for `q>=4`).
`Phi_q(2)=4-C(q,q-1)=4-q`, giving the formula for `Delta_q(2)`; subtracting
`Delta_{q-1}(2)` gives `Slack_q(2)`.  Finally
`F_q^(k)(2) = q - k - 1` (since `C(k,k)=1`, `C(k,k-1)=k`, `C(q-1,q-1)=1`),
maximised at `k=2` with value `q-3`.  By parity, if `m=q-3=2s` then
`floor(m^2/4)-floor((m-1)^2/4)=s`, and if `m=2s+1` it is `s`; in both cases
`Slack_q(2)=s-1 <= m-1 < m = q-3`.  QED

## 7. Theorem D (fixed n, q -> infinity: exact asymptotic ratio)

Fix `n >= 3` and put `m = n-1 >= 2`.

**Theorem D.** As `q -> infinity` with `n` fixed:
```
Delta_q(n) = C_m q^{m+1} + D_m q^m + O_m(q^{m-1}),
Slack_q(n) = C_m (m+1) q^m + O_m(q^{m-1}),
max_{2<=k<=q} F_q^(k)(n) = E_m q^m + O_m(q^{m-1}),
```
where
```
C_m = m^m / ((m+1)^{m+1} m!),
D_m = ( m^m/(2(m+1)^{m-1}) - 1 ) / m!,
E_m = (m-1)^{m-1} / (m^m (m-1)!).
```
Consequently
```
lim_{q->infty} Slack_q(n) / max_k F_q^(k)(n)
  = R_n := m^{2m-1}/((m+1)^m (m-1)^{m-1})
  = (n-1)^{2n-3}/(n^{n-1}(n-2)^{n-2})  <  1,
```
and therefore for every fixed `n >= 3` there exists `q_0(n)` such that
`I(q,n)` **fails** for all `q >= q_0(n)`.  (For `n=2` it fails for all
`q >= 4` by Theorem C3.)

**Proof.**  Put `c_k = C(k+m,m)` and `C_q = C(q+m-1,m)`.  From the definition,
```
D_q^(k) := Phi_q(n) - B_q^(k)(n)
         = (q-k) C(k+m,m) - C_q - (q-k-1)n^2 .
```
Note `Delta_q(n) = max_{1<=k<=q} D_q^(k)`.

For `k >= m`, write `x=k/q` and use
`C(k+m,m) = k^m/m! * prod_{j=1}^m (1+j/k) = k^m/m! (1 + S_1/k + O_m(k^{-2}))`
with `S_1 = m(m+1)/2`.  Also `C(q+m-1,m) = q^m/m! + O_m(q^{m-1})`.  Hence
uniformly for `m <= k <= q`:
```
D_q^(k) = q^{m+1} f(x)/m! + q^m (h(x)-1)/m! + O_m(q^{m-1}),
f(x) = (1-x) x^m,    h(x) = S_1 (1-x) x^{m-1},
```
(the term `-(q-k-1)n^2` is `O(q) = O_m(q^{m-1})` as `m>=2`).  For the
finitely many `k<m`, `D_q^(k) = O_m(q) - C(q+m-1,m) + O(q) < 0` for all
sufficiently large `q`, so they contribute nothing to the positive maximum.

The function `f` on `[0,1]` has its unique maximum at `b = m/(m+1)`, with
`f(b) = m^m/(m+1)^{m+1}`.  Outside any fixed neighbourhood of `b`,
`q^{m+1} f(x)` is smaller than `q^{m+1}f(b)` by a multiple of `q^{m+1}`,
so those `k` cannot be maximisers for large `q`.  On a fixed neighbourhood,
`phi_q(x) := q^{m+1}f(x) + q^m(h(x)-1)` has
`phi_q''(b) = q^{m+1}f''(b) + O(q^m) < 0` (as `f''(b)<0`), so its maximum is
at `x_q = b + O_m(1/q)`, and
`phi_q(x_q) = q^{m+1}f(b) + q^m(h(b)-1) + O_m(q^{m-1})`.
The integer `k` nearest `x_q q` differs from the real maximiser by `O(1/q)`
in `x`, causing a loss `O_m(q^{m-1})`.  Therefore
`Delta_q(n) = q^{m+1}f(b)/m! + q^m(h(b)-1)/m! + O_m(q^{m-1})`.
Now
`h(b) = S_1(1-b)b^{m-1} = m^m/(2(m+1)^{m-1})`,
which gives the stated `C_m,D_m`.

Subtracting the expansion at `q-1`:
```
q^{m+1}-(q-1)^{m+1} = (m+1)q^m + O_m(q^{m-1}),
q^m-(q-1)^m = m q^{m-1} + O_m(q^{m-2}),
```
so `Slack_q(n) = Delta_q(n)-Delta_{q-1}(n) = C_m(m+1)q^m + O_m(q^{m-1})`
with `C_m(m+1) = m^m/((m+1)^m m!)`.

For the `F` side, for `k >= m` (and `k<m` again contributes `O_m(q)`):
`C(k+m-1,m-1) = k^{m-1}/(m-1)! (1+O_m(1/k))` and
`C(k+m-1,m) = k^m/m! (1+O_m(1/k))`, while
`C(q+m-2,m-1) = O_m(q^{m-1})`.  Thus uniformly for `m <= k <= q`,
```
F_q^(k)(n) = q^m/(m-1)! * psi(x) + O_m(q^{m-1}),
psi(x) = x^{m-1}(1-x).
```
`psi` has its unique maximum on `[0,1]` at `a=(m-1)/m` (since `m>=2`), with
`psi(a) = (m-1)^{m-1}/m^m`.  The same compactness/integer-rounding argument
gives
`max_k F_q^(k)(n) = q^m/(m-1)! * psi(a) + O_m(q^{m-1}) = E_m q^m + O_m(q^{m-1})`.

Dividing the two expansions yields the limit `R_n = [C_m(m+1)]/E_m`.
To see `R_n < 1`, let `a_k = (1+1/k)^k`.  The sequence `a_k` is strictly
increasing (`a_k = sum_{j=0}^k C(k,j)/k^j`; standard termwise/induction
comparison).  One checks
```
R_n = (m/(m+1))^m (m/(m-1))^{m-1}
    = a_m^{-1} * a_{m-1} < 1.
```
Hence for large `q`, `Slack_q(n)/max_k F_q^(k)(n) = R_n + O_m(1/q) < 1`,
i.e. `max_k F_q^(k)(n) > Slack_q(n)`.  QED

**Asymptotics of the individual terms (fixed n).**
* `M_noB_q(n) = -(n-1)n - C(q+n-3,n-2) = -q^{n-2}/(n-2)! + O_n(q^{n-3})`,
  so `M_noB_q(n)` is negative and of order `q^{n-2}`, while `Slack_q(n)` is
  positive of order `q^{n-1}`; it is always dominated by `F_q^(q)` (§1).
* For fixed `k >= 2` (with `q -> infinity`),
  `F_q^(k)(n) = (n-1)(q-k)/k * C(n+k-2,k-1) - C(n+q-3,q-1)
              = -q^{n-2}/(n-2)! + O_n(q)` (for fixed `k` the first term is
  `O(q)`), so the maximum is not at fixed `k`; it is at `k ~ a q` with
  `a=(n-2)/(n-1)`, as in the proof above.
* The exact leading terms for `n=2` are in Theorem C3:
  `Delta_q(2) ~ q^2/4`, `Slack_q(2) ~ q/2`, `max_k F = q-3`.

## 8. Exact finite verification (`verify.py`)

`verify.py` uses only Python `int` (no floats) and runs in about 17 seconds.
Single reproduction command from this directory:
```
python3 verify.py
```
It checks, for `QMAX = 200`:

1. `F_q^(q-1)(n)=0`, `F_q^(q)= -C(n+q-3,q-1)`, and
   `M_noB_q(n) < F_q^(q)(n)` for all `q=4..200`, `n=2..q+5`.
2. Lemma 1 at `k=q-2` for `q=4..200`, `ceil((q+2)/2) <= n <= q+1`.
3. Lemma 2 at `k=Q-2` for `Q=10..200`, `max(9,ceil(Q/2))<=n<=Q-1`.
4. Theorem A: for `q=5..200`, `n=q+1..q+5`, `maxF = Slack = 0 = F_q^(q-1)`;
   for `q=4`, `n=5..201`, `Slack=-n(n-1)/2` and `maxF>Slack`.
5. Theorem B: for `q=17..200`, `ceil((q+2)/2)<=n<=q-2`,
   `maxF = Slack = F_q^(q-2)`.
6. Theorems C1-C3 with their exact formulas for `q=5..200` (and `q=4..200`
   for `n=2`).
7. Exact reproduction of the `q=4..60` table (`q=4` holds nowhere,
   large `n>=q+1` holds for `q>=5`, `n=q-1,q` fail, interval holds).
8. Full extended exact table for `q=61..200`, `n=2..q+5` (18,830 cells).
   The SHA-256 of all `(q,n,maxF,Slack,hold)` records is
   ```
   cb478fa5fd11185c38a2dad5be1f118d467884f9a1d8c7f893ef6981ca4a3d00
   ```
   (saved in `certificate.json`; also `table_q61_200_small_n.json` records
   the exact holding and failing `n` below the interval for each `q`).
9. Sharp-threshold finite check: for `n=5..20`, the inequality holds at
   `q=(n-1)(n-2)` (equality) and fails at `q=(n-1)(n-2)+1,+2,+3`.
   For `n=3,4` it fails at `T+1..T+3` (it also fails at `T` for `n=4`; at
   `n=3`, `T=2` is outside the range of interest).
10. Fixed-`n` holding sets for `n=2..15`, `q<=200`, recorded in
    `certificate.json`.

## 9. What is proved, verified, and what remains

**Proved analytically (all parameter values).**
* `M_noB` is always dominated by `F_q^(q)`; `F_q^(q-1)=0`.
* Large-`n` theorem: for all `q>=5, n>=q+1`, `I(q,n)` holds with
  `maxF=Slack=0` (at `k=q-1`); for `q=4, n>=5` it fails with
  `Slack=-n(n-1)/2`.
* Interval theorem: for all `q>=17` and `ceil((q+2)/2)<=n<=q-2`,
  `I(q,n)` holds with `maxF=Slack=F_q^(q-2)(n)`.
* Boundary theorems: `n=q` and `n=q-1` fail for all `q>=5` with explicit
  positive gaps (`Catalan(q-2)` and `(q-1)^2` respectively); `n=2` fails
  for all `q>=4` with exact closed forms.
* Fixed-`n` asymptotics: exact leading coefficients of `Delta_q`, `Slack_q`
  and `max_k F_q^(k)`, and `Slack/maxF -> R_n<1`; hence for every fixed
  `n>=3` the set of `q` with `I(q,n)` is finite (`n=2`: empty for `q>=4`).

**Verified exactly (finite, certified).**
* The complete exact table for all `q<=200` and `2<=n<=q+5` (including
  reproduction of the previously tabulated `q<=60` table), with SHA-256.
* The sharp threshold pattern `q=(n-1)(n-2)` for `n=5..20`
  (holds with equality at `q=T`, fails at `T+1..T+3`).
* Fixed-`n` sporadic holding sets for `n<=15`, `q<=200`.  Examples of
  sporadic holding `n` below the interval at `q>60`: e.g. `q=61` holds at
  `n=14,17,18,19,22,23,24,25,26,27,28,29`; `q=200` holds at
  `18,21,22,24,26,...` (full lists in `table_q61_200_small_n.json`).

**Not proved / remaining open.**
* A proof of the observed sharp eventual-failure threshold
  `q > (n-1)(n-2)` for all `n>=5` (Theorem D proves eventual failure but
  not the exact threshold).  The finite check covers `T..T+3` for `n<=20`.
* A uniform explicit bound `q_0(n)` in Theorem D from the `O_m` constants;
  the proof is asymptotic (constants exist but are not extracted).
* The exact case-by-case characterisation of the sporadic holding set in
  `3 <= n < ceil((q+2)/2)` for all `q>200`; the table is exact through
  `q=200`, and Theorem D says each fixed `n` has only finitely many holds.
