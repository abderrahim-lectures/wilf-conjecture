# Member m2 (swarm smxy17cya, direction d8): exact q=4 minimal-depth frontier through |L|=29

## Result

**Theorem (exact, certified).** Every minimal-depth counterexample to Wilf's
conjecture of depth $q=4$ satisfies
$$\boxed{|L(S)|\ge 30.}$$
Equivalently, there is no numerical semigroup of depth $q=4$ satisfying the
minimal-depth top-heavy necessary conditions (N1)–(N5), the exact $p_4$
interval criterion, the depth-$4$/depth-$3$ profile bounds and $W(S)<0\le W(T)$
with $|L(S)|\le29$.  The cells $(q,|L|)=(4,L)$ for every $L=4,\dots,29$ are
excluded.  For $L=4,\dots,12$ the exact necessary-signature enumeration is
empty; for $L=13,\dots,29$ every enumerated row is eliminated by exact
rational Hilbert–Macaulay Farkas certificates (level-profile LP, sharpened
window LP, and width LP at $L=29$) or by the exact level-freezing search.

**Corollary (type-I / non-type-I).** Every depth-$4$ minimal-depth
counterexample with $|L|\le29$ would have to be critical type II, and in fact
none exists: all sharp/width-feasible surviving rows at every $L=13,\dots,29$
have $p_4=0$ (whereas critical type I has $M=c+m-1$ primitive in $I_4$, hence
$p_4\ge1$).  Thus the result also settles the non-type-I $q=4$ cases through
$|L|=29$, and excludes type-I $q=4$ counterexamples in that range.

## Exact counts (all logs saved under this directory)

For $L=4..12$: 0 rows.  For $L=13..29$:

| $L$ | rows | keys | LP certs | LP-surv rows | sharp certs | sharp-feas | width certs | width-feas | search rows | search nodes |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 55 | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 14 | 157 | 25 | 25 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 15 | 453 | 60 | 57 | 9 | 9 | 0 | 0 | 0 | 0 | 0 |
| 16 | 987 | 125 | 120 | 18 | 16 | 2 | 0 | 0 | 2 | 3,037 |
| 17 | 2,015 | 215 | 207 | 38 | 30 | 8 | 0 | 0 | 8 | 14,656 |
| 18 | 3,774 | 345 | 331 | 57 | 37 | 20 | 0 | 0 | 20 | 62,110 |
| 19 | 6,666 | 539 | 517 | 86 | 61 | 25 | 0 | 0 | 25 | 113,356 |
| 20 | 11,166 | 780 | 753 | 126 | 91 | 35 | 0 | 0 | 35 | 365,326 |
| 21 | 18,088 | 1,116 | 1,079 | 187 | 117 | 70 | 0 | 0 | 70 | 1,010,534 |
| 22 | 29,245 | 1,566 | 1,519 | 257 | 149 | 108 | 0 | 0 | 108 | 3,422,371 |
| 23 | 46,602 | 2,212 | 2,148 | 330 | 223 | 107 | 0 | 0 | 107 | 13,417,212 |
| 24 | 72,384 | 2,930 | 2,861 | 412 | 270 | 142 | 0 | 0 | 142 | 43,773,753 |
| 25 | 111,149 | 3,992 | 3,906 | 542 | 343 | 199 | 0 | 0 | 199 | 141,604,570 |
| 26 | 165,409 | 5,207 | 5,104 | 729 | 426 | 303 | 0 | 0 | 303 | 407,181,420 |
| 27 | 242,042 | 6,743 | 6,619 | 917 | 507 | 410 | 0 | 0 | 410 | 1,300,440,932 |
| 28 | 348,935 | 8,632 | 8,487 | 1,175 | 649 | 526 | 0 | 0 | 526 | 4,776,751,752 |
| 29 | 498,009 | 11,048 | 10,861 | 1,532 | 833 | 699 | 465 | 234 | 234 | 4,423,550,558 |
| **total** | **1,557,136** | **45,542** | **44,601** | **6,415** | **3,761** | **2,654** | **465** | **234** | **2,189** | **11,111,711,587** |

Every search log is `leaves=0 valid=0 found=0`.  All exact LP/sharp/width
Farkas certificates were re-checked in exact `Fraction`/integer arithmetic:
`verify_farkas.py` checked 44,601 certificates (`bad=0`);
`verify_sharp_m1.py` checked 3,761 sharp + 465 width certificates (`bad=0`).
For every $L=4,\dots,29$ the canonical enumeration was independently
reproduced by `tools/indep_enum.py` with symmetric difference 0.

## Method and dependencies

The signature enumeration (`tools/enum_signatures.py`) is the accepted exact
top-heavy minimal-depth enumeration used in `results/topheavy-beyond-3/4.md`
(identical script, SHA-256 verified) and enforces the proved necessary
conditions: $n\ge5$ (Svoray Theorem A(3)), $m\ge20$ (Kliem–Stump),
$e<m/3$ (Eliahou 2020), $0\le\rho\le m-2$, top-heavy $\alpha_q\ge1$ from
conductor truncation, $\delta\ge\lfloor q/2\rfloor-1$, $n(T)\ge2$, the
depth bounds $W_0(S)\ge\Phi_q(n)$ and $W_0(T)\ge\Phi_{q-1}(n(T))$, the exact
$p_q$ interval criterion (Theorem 3.1 of `results/near-miss-topheavy.md`),
and the level-pair sumset/carry caps (N5).  Every minimal-depth
counterexample satisfies these conditions (both critical types I and II), so
their exhaustion excludes all of them.

Pipeline per layer (exact scripts in `tools/`, copied from the audited
packages and used read-only from their originals):
1. `enum_signatures.py 4 L` — exact integer enumeration.
2. `gen_farkas.py` / `verify_farkas.py` — level-profile Hilbert–Macaulay LP;
   floating point is used only to propose duals, every saved dual is checked
   exactly in `Fraction` arithmetic.
3. `filter_surv.py`, `sharp_filter_cell.py`, `verify_sharp_m1.py` — exact
   sharpened-window LP certificates.
4. `width_lp_q4.py` / `verify_sharp_m1.py` — additional exact width-LP
   certificates for $L=29$ (465 certified, 234 remaining).
5. `indep_search` — exact level-freezing sequential search with exact
   integer arithmetic (`leaves=0 valid=0 found=0` on all 2,189 rows; node
   total 11,111,711,587).

Positive controls: `tools/pos_control_q4.py` builds four distinct realizable
$q=4$ signatures from Kunz vectors; `indep_search 4 data/q4_controls.txt`
returns `rows=4 leaves=45 valid=10 found=0` (and controls in
`smxx4ptj3/m1/data/controls_big.txt` return `valid=21`).

## Partial reduction at $L=30$ (open, not claimed)

The same pipeline at $(q,|L|)=(4,30)$ produces 704,049 rows; 13,734 exact LP
certificates leaving 1,908 LP-surviving rows; 1,038 exact sharp certificates
leaving 870 sharp-feasible rows; and 529 exact width certificates leaving 341
width-feasible rows.  The 341-row exact search was **not completed** (a
single heavy row test exceeded the allotted single-command time), so
$(4,30)$ remains open.  It is included in `cells/q4_L30/` and `data/` with
status `OPEN_NOT_SEARCHED`; no search claim is made for it.

## Explicitly stated status

- **Proved / exact certified:** no minimal-depth counterexample of depth
  $q=4$ has $|L|\le29$; hence every depth-$4$ minimal-depth counterexample
  has $|L|\ge30$.  All cells $L=4..29$ have exact enumeration, exact Farkas
  certificates and/or exact sequential search logs, all checked by
  `tools/verify_saved.py`.
- **Checked exactly:** independent re-enumeration symmetric difference 0 for
  all $L=4..29$; all 44,601 + 3,761 + 465 certificates verify with `bad=0`;
  positive controls pass.
- **Refuted / corrected:** none in this work.
- **Open:** depth-$4$ cells $|L|\ge30$ (only $L=30$ reduced here), and of
  course the general top-heavy exclusion, completion inequality and Wilf's
  conjecture.  This work does not touch the open type-I $q=4$ $n\ge15$
  row-search or $q\ge5$ frontier cells owned by other directions.

## Reproduction and files

Single command from the repository root (full regeneration, ~70 min with 2
threads; quick exact re-verification of all saved artifacts ~2.5 min):

```sh
bash .ultramath/smxy17cya/m2/run_all.sh                 # full reproduction
bash .ultramath/smxy17cya/m2/run_all.sh --verify-only   # re-verify saved
```

Key paths under `.ultramath/smxy17cya/m2/`:
- `REPORT.md` (this file), `run_all.sh`, `verify_saved.out`
- `tools/` (exact scripts/copies), `cells/q4_L*/`, `data/`
- `SHA256SUMS` (manifest of all saved artifacts)
- `tools/verify_saved.py` (exact verifier; prints `Q4_FRONTIER_VERIFY_PASSED`)
