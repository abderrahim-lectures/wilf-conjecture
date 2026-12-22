# Independent exact audit of shallow-target III (member m2, direction d4)

**Swarm.** `smxyo5fti`, member `m2`, registered direction `d4` (independent
verification/audit).
**Package files.** `report.md`, `verify.py`, `indep_layers.cpp`,
`certificate.json`, `layers.out`, `verify.out` (the compiled binary
`indep_layers` is rebuilt by `verify.py`).
**One reproduction command (from this directory):**
```bash
python3 verify.py
```
It uses Python integers only (no floating point anywhere) and C++
`int`/`long long` in `indep_layers.cpp`; it compiles the C++ enumerator with
`g++ -O2 -std=c++17`, runs all checks, writes `certificate.json` and
`layers.out`, and prints `ALL AUDIT CHECKS PASSED` (exit 0; about 2 min on
the present VM, the C++ enumeration being ~80.4 million assignments).

---

## 0. Outcome

This is an audit package, not a new proof of (T) or (E).  It independently
reproduces and checks the core identities, the strict-parent and
deficit-support lemmas, the m6 structural lemmas and profile table, the m4
boundary enumeration, and **all 31 finite equality layers** used in
`results/shallow-target-3.md`.  No discrepancy, missing candidate, or
counterexample was found in the audited range.  Two new pieces of exact data
useful to the swarm are also recorded: the two u=8 profile failures of m6
are confirmed to be exactly the reported pair, and u=9 already has 9
profile-regime failures of the `A <= n` profile bound.

---

## 1. What was audited, exactly

All references below are to the accepted package
`research/shallow-target-3/` and `results/shallow-target-3.md`.

1. **Exhaustive axis, genus <= 18.**  Using valid normalized Kunz vectors
   (`k_r >= 1` and the Kunz inequalities), we enumerate every numerical
   semigroup of genus `g <= 18`:
   `1, 2, 4, 7, 12, 23, 39, 67, 118, 204, 343, 592, 1001, 1693, 2857, 4806,
   8045, 13467` for `g=1..18`; total **33,281** semigroups (33,263 with
   `q >= 2` and 18 ordinary `q=1` rows, audited separately).
   For **every** row we reconstruct the semigroup from its Apéry set and the
   membership predicate (not from the identities under test), compute the
   minimal generators from the definition (no representation as a sum of
   two positive semigroup elements), verify that those generators generate
   `S` by exact shortest residue paths, and recompute `c, q, rho, L, ell, n,
   p_q, e, s, Delta, h, D, T, alpha_q, W, W_0`, all level counts and
   witnesses.  Checked counts:
   * all exact identities of `results/shallow-target-2/3`: 33,263 rows, 0
     failures;
   * strict-parent lemma on every witness pair: **153,835** witness-pair
     checks, 0 failures;
   * deficit-support bound `q <= D+3` for `s >= 2`: 26,044 rows, 0 failures;
   * m4 pair bound (4.2): 22,337 rows with `q >= 3`, 0 failures; m4 boundary
     implications for `D_q=q+1` and `D_q=q+2` (`e>=5`): 0 failures;
   * target (T): **0 violations**, minimum slack `min(W_0+p_q)=0`; 21
     equality rows, all with `e=2`, `p_q=0`, `m>=3` (exactly two-generated
     target equality in this box);
   * equality (E) `W_0=-p_q`: same 21 rows, all `e=2, p_q=0, m>=3`, 0
     nonstandard rows;
   * `E_0 = {4<=e<m, W=0}`: **0 rows** up to genus 18 (none with
     `e=4, m>4, p_q=0, W=0`);
   * m1 finite audit: 2,265 rows with `s=0` (all target slack > 0), 4,954
     rows with `s=1` (no violation; equality only `e=2`), 25,622 rows with
     `s>=2, n>=s` (strict for `n>=s+1`; equality at `n=s` only `(s,n,m)=
     (2,2,4)`), 0 failures;
   * m3 strict audit: 18,964 rows with `4<=e<m` and (`n<=3` or `p_q>0`)
     have `W>=1`; 0 failures.  Svoray's `e=3<m` strict inequality was also
     checked on the 215 rows with `e=3, m>3`: all have `W>0`;
   * 105 rows lie in the still-open target range `q>=4, n>=3, s>=2, n<s`;
     all have `W_0+p_q>=0` in this box.

2. **m6 structural lemmas (Lemma 1 and Lemma 2).**  Independently
   brute-forced for `u=2..8` and `t=2u+1..2u+4`, `q=t+1`: 21,778
   partitions scanned, 604 qualifying partitions tested.  The exact
   characterization
   `lambda=(t-d)∪mu`, `0<=d<=floor(u/2)`, `mu⊢u+d`, `#{i:mu_i>=d}>=3`,
   `N_t=1+#{i:mu_i>=d}` matched on every partition for `u=2..8`; the
   admissibility formula of Lemma 2 matched direct admissibility on every
   qualifying partition for `u=3..8` (the formula is stated for `u>=3`; for
   `u=2` direct admissibility has the extra exceptional row
   `lambda=(4,1,1,1), t=5`, so the `u>=3` hypothesis is necessary, not an
   error).  All parts of `mu` were `< t/2` and no non-cross pair was
   admissible.

3. **m6 profile table (1.5).**  Independently recomputed shapes, profiles,
   `A`, `T_max` and the minimum `n-A` for `u=4..9`.  The `u=4,5,6,7` rows
   match m6 exactly:
   `(|P_u|, #profiles, max A, max T_max, min n-A) =
   (7,14,5,1,1), (13,26,6,2,0), (24,48,7,2,0), (39,78,8,2,0)`.
   For `u=8`, there are 64 shapes/128 profiles; `A<=n` fails for **exactly
   two** profiles, both in the `rho>0` regime:
   `(d,mu)=(1,(3,2,2,1,1))` (`h=6, A=5, T_max=3`, failing at `T=3` where
   `n=4, n-A=-1`) and `(d,mu)=(1,(2,2,2,1,1,1))` (`h=7, A=6, T_max=3`,
   failing at `T=3` where `n=5, n-A=-1`).  This confirms the recorded m6
   exceptions precisely.
   For `u=9` (new audit data, not used for any theorem) there are 98
   shapes/196 profiles and **9** failing profiles:
   `(d,mu)=(0,(3,2,2,1,1))` and `(0,(2,2,2,1,1,1))` in both regimes,
   plus in the `rho>0` regime
   `(1,(2,2,2,1,1,1,1))`, `(1,(3,2,2,1,1,1))`, `(1,(3,3,2,1,1))`,
   `(1,(4,2,2,1,1))`, `(1,(4,3,2,1))`.
   This shows the plain `A<=n` profile bound cannot be extended to `u>=8`
   without extra structural input.

4. **m4 boundary enumeration.**  Independently enumerated all normalized
   valid Kunz vectors with `m=11, q=4, D_q=6` by compositions of
   `D_q=sum(q-k_r)` with `x_r=q-k_r in [0,3]`, `min x_r=0`, exact Kunz
   inequalities, and recomputed decomposability from the Apéry set.  Result:
   **3,067** valid Kunz vectors, maximum `s=m-e` equal to **5**, attained by
   10 rows.  This matches m4's theorem proof and verifier.

5. **m6 all 31 finite equality layers (independent C++ re-enumeration).**
   The independent program `indep_layers.cpp` implements the exact necessary
   profile reduction and then exhaustively enumerates every Kunz realization
   of every candidate.  A candidate is a partition `lambda` of `Delta` with
   parts `<= q-1`, a rho-regime, counts `T_v` for positive target deficits
   satisfying `T_v<=mult_lambda(v)` and every Hall inequality over subsets
   of possible positive deficits (including `v=0` with demand `alpha`),
   `s=T+alpha>0`, `n=1+h-T>=3`, and integers `rho,p_q,m` satisfying
   `W_0=-p_q`, equivalently
   `q s - n Delta = rho + p_q =: rp >= 0`,
   `m=1+h+p_q+alpha`, and `rho<=m-2`.  For each candidate all injections of
   the `h` part occurrences into distinct residues `1..m-1` are tested
   (choose residues and all distinct multiset permutations); each assignment
   gives `d_r`, then `k_r=b_r-d_r`, and is accepted only if `k_r>=1`, the
   normalization `max k_r=q` and last `q`-position `m-1-rho` hold, and all
   Kunz inequalities hold.  For every valid Kunz vector the code recomputes
   the Apéry set, decomposability, `e,n,p_q,W,W_0` and checks
   `W_0+p_q=0`; it also checks the algebraic identities.  Every actual
   equality semigroup with `n>=3` in a layer must pass this test (the
   profile/Hall conditions are necessary by the strict-parent lemma and
   distinct-residue witness counting), so zero equality rows is a complete
   exclusion for that layer.

   Result: all 31 layers produce **zero equality rows**, and all
   candidate/max-m/assignment/valid-Kunz counts agree exactly with the
   accepted m6 certificate (`totals: 1,116 candidates, 80,353,381
   assignments, 20,470,083 valid Kunz vectors, 0 equality`).  Per-layer
   output is in `layers.out` and `certificate.json`.  A compact table:

   | q | Delta | candidates | max_m | assignments | valid Kunz | eq |
   |---:|---:|---:|---:|---:|---:|---:|
   | 4 | 7 | 82 | 26 | 3515229 | 2108371 | 0 |
   | 5 | 8 | 71 | 24 | 391463 | 128588 | 0 |
   | 6 | 9 | 13 | 10 | 7728 | 536 | 0 |
   | 7 | 10 | 12 | 12 | 11244 | 752 | 0 |
   | 8 | 11 | 0 | 0 | 0 | 0 | 0 |
   | 9 | 12 | 6 | 15 | 1239 | 931 | 0 |
   | 4 | 8 | 168 | 31 | 29679858 | 14789685 | 0 |
   | 5 | 9 | 165 | 29 | 11196316 | 2630391 | 0 |
   | 6 | 10 | 43 | 14 | 274001 | 18305 | 0 |
   | 7 | 11 | 22 | 17 | 19425 | 1009 | 0 |
   | 8 | 12 | 9 | 11 | 7146 | 233 | 0 |
   | 9 | 13 | 8 | 13 | 15804 | 298 | 0 |
   | 10 | 14 | 0 | 0 | 0 | 0 | 0 |
   | 11 | 15 | 6 | 15 | 1239 | 931 | 0 |
   | 6 | 11 | 123 | 32 | 14659054 | 270724 | 0 |
   | 7 | 12 | 90 | 24 | 1279779 | 92017 | 0 |
   | 8 | 13 | 15 | 17 | 251720 | 2047 | 0 |
   | 9 | 14 | 24 | 20 | 30702 | 832 | 0 |
   | 10 | 15 | 1 | 10 | 84 | 56 | 0 |
   | 11 | 16 | 2 | 11 | 612 | 226 | 0 |
   | 12 | 17 | 0 | 0 | 0 | 0 | 0 |
   | 13 | 18 | 6 | 15 | 1239 | 931 | 0 |
   | 7 | 13 | 167 | 27 | 16895216 | 400498 | 0 |
   | 8 | 14 | 42 | 14 | 555492 | 9312 | 0 |
   | 9 | 15 | 24 | 17 | 1547784 | 11982 | 0 |
   | 10 | 16 | 4 | 9 | 3780 | 80 | 0 |
   | 11 | 17 | 4 | 11 | 5292 | 135 | 0 |
   | 12 | 18 | 1 | 10 | 84 | 56 | 0 |
   | 13 | 19 | 2 | 11 | 612 | 226 | 0 |
   | 14 | 20 | 0 | 0 | 0 | 0 | 0 |
   | 15 | 21 | 6 | 15 | 1239 | 931 | 0 |

---

## 2. Analytic proof audit: core lemmas checked line-by-line

The finite checks above do not replace proofs for arbitrary parameters; we
also reviewed the analytic proofs in `research/shallow-target-3/m1` and
`m6` and record the exact arguments and any notation points.

**Strict-parent lemma (m1 Lemma 1).** Write
`lambda_r=floor((w_r+rho)/m)` and `u_r=w_r+rho-lambda_r m in [0,m)`.
For `w_r=w_a+w_b` with nonzero Apéry `a,b`,
`lambda_r=lambda_a+lambda_b+kappa` with
`kappa=floor((u_a+u_b-rho)/m) in {-1,0,1}`.  Since `w_r>=w_a+m` and each
level interval has length `m`, `lambda_r>=lambda_a+1,lambda_b+1`, hence
`d_a,d_b>=d_r+1` using `d_t=q-lambda_t`; and
`d_a+d_b-d_r=q+kappa in {q-1,q,q+1}`, reduced to `{q,q+1}` when `rho=0`
because then `u_a,u_b>=0`.  I verified the level identity
`d_t=q-lambda_t` directly in `verify.py` for every genus<=18 row and every
witness pair (153,835 checks); no failure.

**Deficit-support lemma (m1 Lemma 2).** If `s>=2`, two distinct decomposable
Apéry residues have distinct witness pairs.  A non-loop pair gives
`(d_a-1)+(d_b-1)=d_a+d_b-2>=q-3`; two distinct loops at distinct vertices
give `2(ceil((q-1)/2)-1)>=q-3`; therefore
`D=sum_{H}(d_v-1)>=q-3`, i.e. `q<=D+3`, and `h>=2` gives
`q<=Delta+1`.  The constants at `q=2r,2r+1` were checked; exhaustive
verification covers all rows with `s>=2, g<=18` (26,044 rows, zero
failures).

**m6 Lemma 1 / Lemma 2.**  The proof of Lemma 1 in `m6/report.md` uses the
claim that a qualifying pair cannot lie entirely in `mu`, why `s_0<=1`, why
`c>=3`, and why `d<=u/2`; all steps were checked algebraically and the
resulting equivalence plus `N_t=1+#{mu_i>=d}` was brute-checked for
`u=2..8` (21,778 partitions).  Lemma 2's admissibility formula
`v=mu_i-d-delta`, `delta in {1,2}` (resp. `{0,1,2}`), with
`v>=0`, `(v=0 or (v>0 and d+delta>=1 and v in mu))`, matched the direct
definition on all qualifying partitions for `u>=3`.  Note that `u=2` is
outside Lemma 2's stated `u>=3` range and indeed has the exceptional
partition `(4,1,1,1)`; this is not a flaw in the theorem statement.

**m3/Svoray citation check.**  Against `sources/svoray-2026.txt`:
eq. (4.8) occurs at lines 1264--1284, the strict inequality for `e=3<m`
is Lemma 2.5 (lines 401--418, also Theorem A line 100), and the
Apéry-diagram distribution argument is lines 1468--1487.  The m3 report's
derivation of (1.9) matches these lines.  Minor notation caution only: in
Step 3 of the proof of m3 Theorem 1, `s` denotes `|B|=n-1`, whereas in
Corollary 4 `s` denotes `m-e`; both usages are internally consistent.

---

## 3. Honest scope, gaps, and non-claims

* This package proves no new general parameter range for (T), (E) or
  `E_0`.  Its new outputs are exact finite audit certificates: the positive
  verification of all audited claims in the stated finite boxes and the
  independent exclusion of all 31 m6 finite layers.
* The genus<=18 axis and the m6/m4 finite enumerations are finite exact
  assertions, not substitutes for the analytic arguments covering infinite
  families.  We did not independently re-prove the full m8 shifted-family
  theorem, the m7 Lean formalization, or the m2 C3 package.
* For the m6 31-layer table we went beyond the original request: the
  independent C++ enumerator re-ran the complete assignment/Kunz enumeration
  (80,353,381 assignments) and matched every reported count; zero equality
  rows were found.
* The two `u=8` exceptions and the nine `u=9` profile failures above are
  necessary-condition failures only; they are not counterexamples to (T) or
  (E).  The open problem remains open.
* Files `paper/`, `ledger/`, `results/shallow-target-*.md` and
  `research/shallow-target-*/` were only read, never modified.
