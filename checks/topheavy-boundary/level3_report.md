# m7 (d8) report: realisability constraints on depth-4 band data

**Scope.**  Work under direction d8 (Apéry-sumset/Kunz realisability
constraints).  All arithmetic below is exact Python integer arithmetic
(no floats).  Reproduction command:

```sh
python3 .ultramath/smxy1oera/m7/scripts/verify_level3_bound.py
```

## 1. Proved lemma (level-3 witness capacity)

Let $S$ be a numerical semigroup of depth $q\ge4$ with Kunz level
function $\ell_i$ ($i\in\mathbb Z/m\mathbb Z$), $x_i=\ell_i-\varepsilon_i$
($\varepsilon_i=\mathbf 1_{i\ge m-\rho}$), and let
$X_1=\{i\ge1:x_i=1\}$, $n_1=|X_1|$.  Put
$B_2=\{i\ge m-\rho:x_i=2\}$ (so $|B_2|\le\rho$), and
$A_2=\{i<m-\rho:x_i=2\}$.  If $p_3=0$ (no primitive Apéry element at
level 3), then
$$
\alpha_3 \ \le\ \binom{n_1+1}{2}+n_1\,|A_2|. \tag{1}
$$
**Proof.**  Every level-3 Apéry element is decomposable.  Decomposability
$w_i=w_a+w_b$ is equivalent to a Kunz equality
$x_i=x_a+x_b+\delta$ with $\delta=\mathbf 1_{a+b\ge m}$ (take the
summands ordered).  A level-3 element has $x_i=3$ (if $i<m-\rho$) or
$x_i=2$ (if $i\ge m-\rho$).  The only possible value pairs are
$(x_a,x_b,\delta)=(1,1,1)$, $(1,2,0)$ (and symmetric), so each witness
uses either a pair of elements of $X_1$ (at most $\binom{n_1+1}{2}$
unordered pairs with repetition) or one element of $X_1$ and one element
with $x=2$; for the latter, nonwrap and target $x=3$ forces the $x=2$
summand into $A_2$ (a $B_2$ summand is $\ge m-\rho$ and makes the sum
wrap).  Distinct level-3 targets need distinct pairs (each pair has one
sum residue), giving (1).  $\square$

Consequences checked exactly by the script:
* (1) holds on all 39 depth-4 Kunz vectors with $m\le5$, $p_3=0$
  (enumerated exhaustively; 0 violations);
* applying the maximized form
  $\max_{0\le b_1\le\min(\alpha_2,p_2,\rho)}
  [\binom{\alpha_1+b_1+1}{2}+(\alpha_1+b_1)(\alpha_2-b_1)]$
  to the m4 residual lists gives **0 killed** rows:
  `final_n12.txt` 32 rows (min slack 0, max 36),
  `final_n13.txt` 280 rows (0, 78), `final_n14.txt` 957 rows (0, 126).
  Thus this capacity inequality is sharp on the whole current frontier
  and cannot by itself improve m4's type-I exclusions.

## 2. Exact realisability CNF for q=4 signatures

`scripts/realise_hybrid.py`, `scripts/realise_exact2.py` and
`scripts/x1_only_cnf.py` encode exact realizability of a q=4 signature
row (m,rho,alpha,p) as DIMACS CNF over one-hot Kunz values, Kunz
inequalities, binary-adder exact level cardinalities, exact
decomposability for levels 2/3 and one-way primitive saturation for
level 4.  `scripts/realise_cnf.py` contains an independent
from-definitions verifier `verify_model(row,x)`.  Validation used:
* row 1 of `final_n12.txt`: the relaxed CNF (`scripts/realise_relax.py`)
  is SAT (cadical, 3 s); extracted Kunz vector has the correct histogram
  and Kunz inequalities but actual primitive counts level-3 45 (target
  0), level-4 272 (target 2), so the one-way relaxation is strictly
  insufficient;
* an X1-only CNF for slack-0 rows (`scripts/x1_only_cnf.py`, row 2,
  $m=361,\rho=43,\alpha_1=8,\alpha_2=3$) is SAT in 1 s; the extracted
  X1 has 11 elements and gives level4 decomposable count 99 (target 281);
* `scripts/sa_x1.cpp` (exact X1 objective local search) reaches
  geometric/Kunz-feasible X1 sets with level-4 primitive count still
  far above the required 2 (best cost 170 at 30k iterations).

**Status.**  The exact CNF characterisations are complete and
reproducible; proving UNSAT (or finding a model) for the 30 open
concentrated/central n=12 rows remains open — cadical on the hybrid CNF
run >20 s CPU per row without decision, so no new non-realisability
statement is claimed here.  No counterexample was found.
