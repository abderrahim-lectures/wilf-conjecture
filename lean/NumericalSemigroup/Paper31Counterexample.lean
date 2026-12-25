import NumericalSemigroup.Paper31Core
import NumericalSemigroup.Paper31Bound

/-!
# Paper 31, Section 4: counterexample consequences, vacuity and redundancy

This module formalizes the seven statements of Section 4 of
`papers/wilf-universal-genus.tex` (slug `wilf-universal-genus`, v2):

* `thm:counterexample-bound`      -> `thm_counterexample_bound`
* `prop:counterexample-interval`  -> `prop_counterexample_interval`
* `prop:counterexample-first-values` -> `prop_counterexample_first_values`
* `prop:formal-vacuity`           -> `prop_formal_vacuity`
* `thm:negative-locus-redundancy` -> `thm_negative_locus_redundancy`
* `thm:search-redundancy`         -> `thm_search_redundancy`
* `thm:integer-vacuity`           -> `thm_integer_vacuity`

All proofs are exact integer arithmetic over `ℕ` / `ℤ`; no `axiom`, no
`native_decide`, and no `sorry`.  The recalled source statements are used only
through the explicit hypotheses `RecKliem`, `RecEliahou`, `RecSvoray` defined
in `Paper31Core`.

Sharpness controls from the paper (Section "Checks and open problems") are
formalized as explicit formal rows witnessing that the hypotheses matter:
`negLocusRow` (n = 2, W0 < 0, slack -5), `sharpSearchRow` (W = 83 >= 0,
slack -1), `sharpQ2Row` (q = 2, W = -5, slack -5), and the integer witness
`(3, 200, 5, 198, 80)` (slack -72).

Audit note on `prop:formal-vacuity`: the paper writes "Delta_U >= (q-3)m + 8 - L,
and hence Delta_U >= 20q - 52 - L".  The second implication uses `q >= 3`
(multiplying `m >= 20` by `q - 3` reverses the inequality when `q < 3`).
The formalization therefore states the second inequality and the cut
implication conditionally on `3 <= q`, and records the explicit q = 2 formal
row `vacuityQ2Row` showing that the unconditional implication is false.
The applications in the paper all have `q >= 5` (or `q >= 26`), where the
condition holds.  The first inequality (and the cut when `L <= 20q - 52`,
whose hypothesis already forces `q >= 3` for a formal row with `L >= 1`) are
unconditional.
-/

namespace NumericalSemigroup
namespace Paper31

/-! ## Universal slack arithmetic -/

/-- The universal slack of a numeric tuple `(q, m, e, rho, L)`, as an integer:
`Delta_U = (q - 2) m + e + 1 - rho - L`. -/
def ceSlack (q m e rho L : ℕ) : ℤ :=
  ((q : ℤ) - 2) * (m : ℤ) + (e : ℤ) + 1 - (rho : ℤ) - (L : ℤ)

lemma formalRow_slack_eq_ceSlack (R : FormalRow) :
    R.slack = ceSlack R.q R.m R.e R.rho R.L := rfl

/-! ## Integer vacuity (`thm:integer-vacuity`) -/

/-- Arithmetic core of `thm:integer-vacuity`: for integers `q >= 4`, `m >= 1`,
`0 <= rho <= m - 1`, `e >= 3` and `L >= 0` satisfying
`e L - (q m - rho) < 0`, the universal slack is at least `1`. -/
theorem ce_integer_vacuity (q m e rho L : ℕ)
    (hq : 4 ≤ q) (hm : 1 ≤ m) (hrho : rho + 1 ≤ m) (he : 3 ≤ e)
    (hW : (e : ℤ) * (L : ℤ) - ((q : ℤ) * (m : ℤ) - (rho : ℤ)) < 0) :
    1 ≤ ceSlack q m e rho L := by
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have he' : (3 : ℤ) ≤ e := by exact_mod_cast he
  have hrho' : (rho : ℤ) ≤ (m : ℤ) - 1 := by
    have : (rho : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hrho
    linarith
  set c : ℤ := (q : ℤ) * (m : ℤ) - (rho : ℤ)
  have hc : ((q : ℤ) - 1) * (m : ℤ) + 1 ≤ c := by
    simp only [c]; nlinarith [hrho', hm']
  have hLle : (e : ℤ) * (L : ℤ) ≤ c - 1 := by
    simp only [c]; omega
  have hLmul : (e : ℤ) * (c - (L : ℤ)) ≥ ((e : ℤ) - 1) * c + 1 := by
    have h1 : (e : ℤ) * (c - (L : ℤ)) = (e : ℤ) * c - (e : ℤ) * (L : ℤ) := by ring
    nlinarith
  have hc2 : ((e : ℤ) - 1) * (((q : ℤ) - 1) * (m : ℤ) + 1) ≤ ((e : ℤ) - 1) * c := by
    apply mul_le_mul_of_nonneg_left hc
    linarith
  have hexp : (e : ℤ) * ceSlack q m e rho L =
      (e : ℤ) * (c - (L : ℤ)) - 2 * (e : ℤ) * (m : ℤ) + (e : ℤ) ^ 2 + (e : ℤ) := by
    simp only [ceSlack, c]; ring
  have hcoef : ((e : ℤ) - 1) * ((q : ℤ) - 1) - 2 * (e : ℤ) ≥ 0 := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (e : ℤ) - 3 by omega)
      (show (0 : ℤ) ≤ (q : ℤ) - 4 by omega)]
  have hmain : (e : ℤ) * ceSlack q m e rho L ≥
      (m : ℤ) * (((e : ℤ) - 1) * ((q : ℤ) - 1) - 2 * (e : ℤ)) + (e : ℤ) ^ 2 + (e : ℤ) := by
    rw [hexp]
    nlinarith [hLmul, hc2]
  have hpos : (0 : ℤ) < (e : ℤ) * ceSlack q m e rho L := by
    nlinarith [hmain, hcoef, hm', he']
  have : (0 : ℤ) < ceSlack q m e rho L := by
    nlinarith
  omega

/-- `thm:integer-vacuity`.  Let integers `q >= 4`, `m >= 1`, `0 <= rho <= m - 1`,
`e >= 3` and `L >= 0` satisfy `e L - (q m - rho) < 0`.  Then the universal
slack `(q - 2) m + e + 1 - rho - L` is at least `1`.  No level or profile
identity is assumed. -/
theorem thm_integer_vacuity (q m e rho L : ℕ)
    (hq : 4 ≤ q) (hm : 1 ≤ m) (hrho : rho + 1 ≤ m) (he : 3 ≤ e)
    (hW : (e : ℤ) * (L : ℤ) - ((q : ℤ) * (m : ℤ) - (rho : ℤ)) < 0) :
    1 ≤ ((q : ℤ) - 2) * (m : ℤ) + (e : ℤ) + 1 - (rho : ℤ) - (L : ℤ) :=
  ce_integer_vacuity q m e rho L hq hm hrho he hW

/-- Sharpness of `q >= 4` in `thm:integer-vacuity`: `(q,m,e,rho,L) =
(3,200,5,198,80)` has `W = -2 < 0` and slack `-72`. -/
theorem thm_integer_vacuity_sharp_q3 :
    5 * 80 - (3 * 200 - 198) = -2 ∧ ceSlack 3 200 5 198 80 = -72 := by
  norm_num [ceSlack]

/-! ## Formal vacuity (`prop:formal-vacuity`) -/

/-- Lower bound `Delta_U >= (q - 3) m + 8 - L` of `prop:formal-vacuity`. -/
theorem ce_formal_vacuity_lower (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hm : 20 ≤ m) (hn : 5 ≤ n) (hrho : rho + 2 ≤ m) :
    ceSlack q m e rho L ≥ ((q : ℤ) - 3) * (m : ℤ) + 8 - (L : ℤ) := by
  have heZ : (e : ℤ) = (n : ℤ) + (pq : ℤ) := by rw [he]; push_cast; ring
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hrho' : (rho : ℤ) ≤ (m : ℤ) - 2 := by
    have : (rho : ℤ) + 2 ≤ (m : ℤ) := by exact_mod_cast hrho
    linarith
  have hpq : (0 : ℤ) ≤ pq := by positivity
  simp only [ceSlack]
  linarith

/-- `Delta_U >= 20q - 52 - L` under `3 <= q`. -/
theorem ce_formal_vacuity_20 (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hm : 20 ≤ m) (hn : 5 ≤ n) (hrho : rho + 2 ≤ m) (hq : 3 ≤ q) :
    ceSlack q m e rho L ≥ 20 * (q : ℤ) - 52 - (L : ℤ) := by
  have hlow := ce_formal_vacuity_lower q m e n pq rho L he hm hn hrho
  have hq' : (3 : ℤ) ≤ q := by exact_mod_cast hq
  have hm' : (20 : ℤ) ≤ m := by exact_mod_cast hm
  nlinarith [hlow]

/-- If `L <= 20q - 52`, the universal cut holds automatically. -/
theorem ce_formal_vacuity_cut (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hm : 20 ≤ m) (hn : 5 ≤ n) (hrho : rho + 2 ≤ m)
    (hL : (L : ℤ) ≤ 20 * (q : ℤ) - 52) :
    0 ≤ ceSlack q m e rho L := by
  by_cases hq : 3 ≤ q
  · have h20 := ce_formal_vacuity_20 q m e n pq rho L he hm hn hrho hq
    linarith
  · have hq' : (q : ℤ) ≤ 2 := by
      have : q ≤ 2 := by omega
      exact_mod_cast this
    have hL0 : (0 : ℤ) ≤ L := by positivity
    linarith

/-- `prop:formal-vacuity`.  Let a formal row satisfy the level and profile
identities with `m >= 20`, `n >= 5` and `rho <= m - 2` (written
`rho + 2 <= m`).  Then:
`Delta_U >= (q - 3) m + 8 - L`;
if `3 <= q` then also `Delta_U >= 20 q - 52 - L`;
and if `L <= 20 q - 52` then the universal cut `0 <= Delta_U` holds.

The condition `3 <= q` on the second inequality is needed (see
`prop_formal_vacuity_q2_counterexample`); it holds in every application in the
paper. -/
theorem prop_formal_vacuity (R : FormalRow) (hR : IsFormalRow R)
    (hm : 20 ≤ R.m) (hn : 5 ≤ R.n) (hrho : R.rho + 2 ≤ R.m) :
    ((R.q : ℤ) - 3) * (R.m : ℤ) + 8 - (R.L : ℤ) ≤ R.slack ∧
      (3 ≤ R.q → 20 * (R.q : ℤ) - 52 - (R.L : ℤ) ≤ R.slack) ∧
      ((R.L : ℤ) ≤ 20 * (R.q : ℤ) - 52 → 0 ≤ R.slack) := by
  have he : R.e = R.n + R.pQ := hR.e_eq
  refine ⟨?_, ?_, ?_⟩
  · have h := ce_formal_vacuity_lower R.q R.m R.e R.n R.pQ R.rho R.L he hm hn hrho
    simpa only [formalRow_slack_eq_ceSlack] using h
  · intro hq
    have h := ce_formal_vacuity_20 R.q R.m R.e R.n R.pQ R.rho R.L he hm hn hrho hq
    simpa only [formalRow_slack_eq_ceSlack] using h
  · intro hL
    have h := ce_formal_vacuity_cut R.q R.m R.e R.n R.pQ R.rho R.L he hm hn hrho hL
    simpa only [formalRow_slack_eq_ceSlack] using h

/-- In particular the cut holds automatically at the cells `(5,39)`, `(6,42)`
and `(7,43)` (as stated after the proof of `prop:formal-vacuity`). -/
theorem formal_vacuity_cells (R : FormalRow) (hR : IsFormalRow R)
    (hm : 20 ≤ R.m) (hn : 5 ≤ R.n) (hrho : R.rho + 2 ≤ R.m)
    (hcell : (R.q = 5 ∧ R.L = 39) ∨ (R.q = 6 ∧ R.L = 42) ∨ (R.q = 7 ∧ R.L = 43)) :
    0 ≤ R.slack := by
  have hcut := (prop_formal_vacuity R hR hm hn hrho).2.2
  apply hcut
  rcases hcell with ⟨hq, hL⟩ | ⟨hq, hL⟩ | ⟨hq, hL⟩ <;> (rw [hq, hL]; norm_num)

/-- Every completion frontier line with `q >= 26` and `L = 2q + C <= 112`
satisfies the cut automatically (stated after the proof of
`prop:formal-vacuity`). -/
theorem formal_vacuity_completion (R : FormalRow) (hR : IsFormalRow R)
    (hm : 20 ≤ R.m) (hn : 5 ≤ R.n) (hrho : R.rho + 2 ≤ R.m)
    (hq : 26 ≤ R.q) (hL : (R.L : ℤ) ≤ 112) :
    0 ≤ R.slack := by
  have hcut := (prop_formal_vacuity R hR hm hn hrho).2.2
  apply hcut
  have hq' : (26 : ℤ) ≤ R.q := by exact_mod_cast hq
  nlinarith

/-- A formal row with `q = 2`, `L = 2`, `m = 21`, `n = 5`, `rho = 19` that
satisfies the hypotheses of `prop:formal-vacuity` but violates the literal
bound `Delta_U >= 20 q - 52 - L`: it has slack `-15 < -14`.  This is why the
formalization states the second inequality with `3 <= q`. -/
def vacuityQ2Row : FormalRow :=
  { q := 2, L := 2
    alpha := fun _ => 0
    p := fun _ => 0
    n := 5, D := 0, delta := 0, alphaQ := 20, pQ := 0
    m := 21, e := 5, rho := 19 }

theorem prop_formal_vacuity_q2_counterexample :
    IsFormalRow vacuityQ2Row ∧ 20 ≤ vacuityQ2Row.m ∧ 5 ≤ vacuityQ2Row.n ∧
      vacuityQ2Row.rho + 2 ≤ vacuityQ2Row.m ∧
      ¬ (20 * (vacuityQ2Row.q : ℤ) - 52 - (vacuityQ2Row.L : ℤ) ≤ vacuityQ2Row.slack) := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · unfold IsFormalRow profileIdentity levelIdentity sumAlpha sumLevelAlpha
    decide
  · unfold FormalRow.slack vacuityQ2Row
    norm_num

/-! ## Negative locus redundancy (`thm:negative-locus-redundancy`) -/

/-- Arithmetic core of the first part of `thm:negative-locus-redundancy`:
`q >= 4`, `0 <= rho <= m - 2`, `n >= 3` and `W0 < 0` imply `Delta_U >= 6`. -/
theorem ce_negative_locus_first (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hq : 4 ≤ q) (hrho : rho + 2 ≤ m) (hn : 3 ≤ n)
    (hW0 : (n : ℤ) * (L : ℤ) - (q : ℤ) * ((m : ℤ) - (pq : ℤ)) + (rho : ℤ) < 0) :
    6 ≤ ceSlack q m e rho L := by
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have heZ : (e : ℤ) = (n : ℤ) + (pq : ℤ) := by rw [he]; push_cast; ring
  have hrho' : (rho : ℤ) ≤ (m : ℤ) - 2 := by
    have : (rho : ℤ) + 2 ≤ (m : ℤ) := by exact_mod_cast hrho
    linarith
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
  have hpq0 : (0 : ℤ) ≤ (pq : ℤ) := by positivity
  set c : ℤ := (q : ℤ) * (m : ℤ) - (rho : ℤ)
  set R : ℤ := ((q : ℤ) - 2) * (m : ℤ) + (e : ℤ) + 1 - (rho : ℤ)
  have hΔ : ceSlack q m e rho L = R - (L : ℤ) := by
    simp only [ceSlack, R]
  have hW0eq : (n : ℤ) * (L : ℤ) - (q : ℤ) * ((m : ℤ) - (pq : ℤ)) + (rho : ℤ)
      = (n : ℤ) * (L : ℤ) - c + (q : ℤ) * (pq : ℤ) := by
    simp only [c]; ring
  have hnLc : (n : ℤ) * (L : ℤ) - c < 0 := by
    have : (q : ℤ) * (pq : ℤ) ≥ 0 := mul_nonneg (by linarith) hpq0
    linarith
  have hid : (n : ℤ) * R - c =
      (m : ℤ) * ((n : ℤ) * ((q : ℤ) - 3) - (q : ℤ) + 1) + (n : ℤ) ^ 2 + (n : ℤ) * (pq : ℤ)
        + 3 * (n : ℤ) - 2 + ((n : ℤ) - 1) * ((m : ℤ) - (rho : ℤ) - 2) := by
    simp only [R, c, heZ]; ring
  have hcoef : 0 ≤ (n : ℤ) * ((q : ℤ) - 3) - (q : ℤ) + 1 := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (q : ℤ) - 4 by omega)
      (show (0 : ℤ) ≤ (n : ℤ) - 3 by omega)]
  have hlast : 0 ≤ ((n : ℤ) - 1) * ((m : ℤ) - (rho : ℤ) - 2) := by
    apply mul_nonneg (by linarith) (by linarith)
  have hRc : (n : ℤ) ^ 2 + 3 * (n : ℤ) - 2 ≤ (n : ℤ) * R - c := by
    rw [hid]
    nlinarith [hcoef, hm0, hpq0, hlast, hn']
  have hnΔ : (n : ℤ) ^ 2 + 3 * (n : ℤ) - 1 ≤ (n : ℤ) * ceSlack q m e rho L := by
    have hprod : (n : ℤ) * ceSlack q m e rho L = ((n : ℤ) * R - c) + (c - (n : ℤ) * (L : ℤ)) := by
      rw [hΔ]; ring
    rw [hprod]
    omega
  by_contra hlt
  have hΔle : ceSlack q m e rho L ≤ 5 := by omega
  have hle : (n : ℤ) * ceSlack q m e rho L ≤ 5 * (n : ℤ) := by
    have hnn : (0 : ℤ) ≤ n := by linarith
    have := mul_le_mul_of_nonneg_left hΔle hnn
    linarith
  nlinarith [hnΔ, hle, hn']

/-- Arithmetic core of the second part of `thm:negative-locus-redundancy`,
in cross-multiplied integer form `5 Delta_U > (4q - 15) m + 40`, equivalent
over the rationals to `Delta_U > ((4q - 15)/5) m + 8`. -/
theorem ce_negative_locus_second (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hq : 4 ≤ q) (hrho : rho + 2 ≤ m) (hn : 5 ≤ n)
    (hW0 : (n : ℤ) * (L : ℤ) - (q : ℤ) * ((m : ℤ) - (pq : ℤ)) + (rho : ℤ) < 0) :
    5 * ceSlack q m e rho L > (4 * (q : ℤ) - 15) * (m : ℤ) + 40 := by
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have heZ : (e : ℤ) = (n : ℤ) + (pq : ℤ) := by rw [he]; push_cast; ring
  have hrho' : (rho : ℤ) ≤ (m : ℤ) - 2 := by
    have : (rho : ℤ) + 2 ≤ (m : ℤ) := by exact_mod_cast hrho
    linarith
  have hpq0 : (0 : ℤ) ≤ (pq : ℤ) := by positivity
  have hL0 : (0 : ℤ) ≤ (L : ℤ) := by positivity
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
  set c : ℤ := (q : ℤ) * (m : ℤ) - (rho : ℤ)
  set R : ℤ := ((q : ℤ) - 2) * (m : ℤ) + (e : ℤ) + 1 - (rho : ℤ)
  have hΔ : ceSlack q m e rho L = R - (L : ℤ) := by
    simp only [ceSlack, R]
  have hR : R ≥ ((q : ℤ) - 3) * (m : ℤ) + 8 := by
    simp only [R, heZ]
    nlinarith [hn', hrho']
  have hW0eq : (n : ℤ) * (L : ℤ) - (q : ℤ) * ((m : ℤ) - (pq : ℤ)) + (rho : ℤ)
      = (n : ℤ) * (L : ℤ) - c + (q : ℤ) * (pq : ℤ) := by
    simp only [c]; ring
  have hc_le : c ≤ (q : ℤ) * (m : ℤ) := by
    simp only [c]; linarith
  have hnLc : (n : ℤ) * (L : ℤ) < c := by
    have : (q : ℤ) * (pq : ℤ) ≥ 0 := mul_nonneg (by linarith) hpq0
    linarith
  have h5L : 5 * (L : ℤ) ≤ (q : ℤ) * (m : ℤ) - 1 := by
    have h1 : 5 * (L : ℤ) ≤ (n : ℤ) * (L : ℤ) := by
      have := mul_le_mul_of_nonneg_right hn' hL0
      linarith
    have h2 : (n : ℤ) * (L : ℤ) ≤ c - 1 := by omega
    linarith
  rw [hΔ]
  nlinarith [hR, h5L, hq', hm0]

/-- With `m >= 20`, the second bound gives `Delta_U >= 13`. -/
theorem ce_negative_locus_13 (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hq : 4 ≤ q) (hrho : rho + 2 ≤ m) (hn : 5 ≤ n) (hm : 20 ≤ m)
    (hW0 : (n : ℤ) * (L : ℤ) - (q : ℤ) * ((m : ℤ) - (pq : ℤ)) + (rho : ℤ) < 0) :
    13 ≤ ceSlack q m e rho L := by
  have h := ce_negative_locus_second q m e n pq rho L he hq hrho hn hW0
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hm' : (20 : ℤ) ≤ m := by exact_mod_cast hm
  have : 5 * ceSlack q m e rho L > 60 := by nlinarith
  omega

/-- `thm:negative-locus-redundancy`.  Let a formal row satisfy the level and
profile identities with `q >= 4`, `0 <= rho <= m - 2` and `n >= 3`, and suppose
`W0 < 0`.  Then `Delta_U >= 6`.  If also `n >= 5`, then
`Delta_U > ((4q - 15)/5) m + 8` (stated in cross-multiplied integer form
`5 Delta_U > (4q - 15) m + 40`), so `m >= 20` gives `Delta_U >= 13`. -/
theorem thm_negative_locus_redundancy (R : FormalRow) (hR : IsFormalRow R)
    (hq : 4 ≤ R.q) (hrho : R.rho + 2 ≤ R.m) (hn : 3 ≤ R.n) (hW0 : R.W0 < 0) :
    6 ≤ R.slack ∧
      (5 ≤ R.n →
        5 * R.slack > (4 * (R.q : ℤ) - 15) * (R.m : ℤ) + 40 ∧
          (20 ≤ R.m → 13 ≤ R.slack)) := by
  have hpQm : R.pQ ≤ R.m := by
    have := hR.m_eq
    omega
  have hW0' : (R.n : ℤ) * (R.L : ℤ) - (R.q : ℤ) * ((R.m : ℤ) - (R.pQ : ℤ)) + (R.rho : ℤ) < 0 := by
    have hEq : (R.n : ℤ) * (R.L : ℤ) - (R.q : ℤ) * ((R.m : ℤ) - (R.pQ : ℤ)) + (R.rho : ℤ)
        = R.W0 := by
      unfold FormalRow.W0 FormalRow.dQ
      rw [Int.natCast_sub hpQm]
    simpa only using hEq ▸ hW0
  have he : R.e = R.n + R.pQ := hR.e_eq
  constructor
  · have h := ce_negative_locus_first R.q R.m R.e R.n R.pQ R.rho R.L he hq hrho hn hW0'
    simpa only [formalRow_slack_eq_ceSlack] using h
  · intro hn5
    constructor
    · have h := ce_negative_locus_second R.q R.m R.e R.n R.pQ R.rho R.L he hq hrho hn5 hW0'
      simpa only [formalRow_slack_eq_ceSlack] using h
    · intro hm20
      have h := ce_negative_locus_13 R.q R.m R.e R.n R.pQ R.rho R.L he hq hrho hn5 hm20 hW0'
      simpa only [formalRow_slack_eq_ceSlack] using h

/-- Sharpness of `n >= 3` in `thm:negative-locus-redundancy`: the formal row
with `(q,m,n,p_q,e,rho,L) = (4,20,2,0,2,18,30)` has `W0 = -2 < 0`,
`rho <= m - 2`, and slack `-5 < 6`. -/
def negLocusRow : FormalRow :=
  { q := 4, L := 30
    alpha := fun i => if i = 2 then 8 else if i = 3 then 10 else 0
    p := fun _ => 0
    n := 2, D := 0, delta := 0, alphaQ := 1, pQ := 0
    m := 20, e := 2, rho := 18 }

theorem negative_locus_sharp_n2 :
    IsFormalRow negLocusRow ∧ negLocusRow.q = 4 ∧ negLocusRow.rho + 2 ≤ negLocusRow.m ∧
      negLocusRow.n = 2 ∧ negLocusRow.W0 < 0 ∧ negLocusRow.slack < 6 := by
  have hrow : IsFormalRow negLocusRow := by
    unfold IsFormalRow profileIdentity levelIdentity sumAlpha sumLevelAlpha
    decide
  refine ⟨hrow, by decide, by decide, by decide, ?_, ?_⟩
  · unfold FormalRow.W0 FormalRow.dQ negLocusRow
    norm_num
  · unfold FormalRow.slack negLocusRow
    norm_num

/-! ## Search redundancy (`thm:search-redundancy`) -/

/-- Arithmetic core of `thm:search-redundancy`. -/
theorem ce_search_redundancy (q m e n pq rho L : ℕ)
    (he : e = n + pq) (hLq : q ≤ L) (hq : 4 ≤ q) (hn : 5 ≤ n)
    (hrho : rho + 1 ≤ m) (hm : 1 ≤ m)
    (hW : (e : ℤ) * (L : ℤ) - ((q : ℤ) * (m : ℤ) - (rho : ℤ)) < 0) :
    (L : ℤ) < ((q : ℤ) - 3) * (m : ℤ) + 2 ∧
      ((q : ℤ) - 3) * (m : ℤ) + 2 ≤ ((q : ℤ) - 2) * (m : ℤ) + (e : ℤ) + 1 - (rho : ℤ) ∧
      0 < ceSlack q m e rho L := by
  have hq' : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hn' : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have heZ : (e : ℤ) = (n : ℤ) + (pq : ℤ) := by rw [he]; push_cast; ring
  have hrho' : (rho : ℤ) ≤ (m : ℤ) - 1 := by
    have : (rho : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast hrho
    linarith
  have hpq0 : (0 : ℤ) ≤ (pq : ℤ) := by positivity
  have hL0 : (0 : ℤ) ≤ (L : ℤ) := by positivity
  have hLq' : (q : ℤ) ≤ (L : ℤ) := by exact_mod_cast hLq
  set c : ℤ := (q : ℤ) * (m : ℤ) - (rho : ℤ)
  have hA : 1 ≤ (q : ℤ) * (m : ℤ) - (e : ℤ) * (L : ℤ) := by
    have : (e : ℤ) * (L : ℤ) < (q : ℤ) * (m : ℤ) - (rho : ℤ) := by
      simp only [c] at hW
      linarith
    have : (q : ℤ) * (m : ℤ) - (rho : ℤ) ≤ (q : ℤ) * (m : ℤ) := by linarith
    omega
  have hA0 : 1 ≤ (q : ℤ) * ((m : ℤ) - (pq : ℤ)) - (n : ℤ) * (L : ℤ) := by
    have hid : (q : ℤ) * ((m : ℤ) - (pq : ℤ)) - (n : ℤ) * (L : ℤ)
        = ((q : ℤ) * (m : ℤ) - (e : ℤ) * (L : ℤ)) + (pq : ℤ) * ((L : ℤ) - (q : ℤ)) := by
      rw [heZ]; ring
    have hterm : 0 ≤ (pq : ℤ) * ((L : ℤ) - (q : ℤ)) :=
      mul_nonneg hpq0 (by linarith)
    linarith
  have hnL : (n : ℤ) * (L : ℤ) ≤ (q : ℤ) * (m : ℤ) - 1 := by
    have h1 : (n : ℤ) * (L : ℤ) ≤ (q : ℤ) * ((m : ℤ) - (pq : ℤ)) - 1 := by omega
    have h2 : (q : ℤ) * ((m : ℤ) - (pq : ℤ)) ≤ (q : ℤ) * (m : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show (m : ℤ) - (pq : ℤ) ≤ m by linarith)
        (by linarith : (0 : ℤ) ≤ q)
      linarith
    linarith
  have h5L : 5 * (L : ℤ) ≤ (q : ℤ) * (m : ℤ) - 1 := by
    have := mul_le_mul_of_nonneg_right hn' hL0
    linarith
  have hfirst : (L : ℤ) < ((q : ℤ) - 3) * (m : ℤ) + 2 := by
    have hdiff : (q : ℤ) * (m : ℤ) - 1 < 5 * (((q : ℤ) - 3) * (m : ℤ) + 2) := by
      nlinarith [hq', hm']
    linarith
  have hsecond : ((q : ℤ) - 3) * (m : ℤ) + 2 ≤
      ((q : ℤ) - 2) * (m : ℤ) + (e : ℤ) + 1 - (rho : ℤ) := by
    have he5 : (e : ℤ) ≥ 5 := by nlinarith
    nlinarith [he5, hrho', hm']
  have hthird : 0 < ceSlack q m e rho L := by
    simp only [ceSlack]
    linarith
  exact ⟨hfirst, hsecond, hthird⟩

/-- `thm:search-redundancy`.  Let a formal row satisfy the level and profile
identities with `q >= 4`, `n >= 5`, `0 <= rho <= m - 1` and negative formal
Wilf number `W = e L - (q m - rho) < 0`.  Then
`L < (q - 3) m + 2 <= (q - 2) m + e + 1 - rho`, and the universal slack is
positive. -/
theorem thm_search_redundancy (R : FormalRow) (hR : IsFormalRow R)
    (hq : 4 ≤ R.q) (hn : 5 ≤ R.n) (hW : R.W < 0) :
    (R.L : ℤ) < ((R.q : ℤ) - 3) * (R.m : ℤ) + 2 ∧
      ((R.q : ℤ) - 3) * (R.m : ℤ) + 2 ≤
        ((R.q : ℤ) - 2) * (R.m : ℤ) + (R.e : ℤ) + 1 - (R.rho : ℤ) ∧
      0 < R.slack := by
  have hm1 : 1 ≤ R.m := by
    have := hR.m_eq
    omega
  have hrho1 : R.rho + 1 ≤ R.m := by
    have := hR.rho_le
    omega
  have hW' : (R.e : ℤ) * (R.L : ℤ) - ((R.q : ℤ) * (R.m : ℤ) - (R.rho : ℤ)) < 0 := by
    simpa [FormalRow.W, FormalRow.c] using hW
  have h := ce_search_redundancy R.q R.m R.e R.n R.pQ R.rho R.L
    hR.e_eq hR.q_le_L hq hn hrho1 hm1 hW'
  have hslack : ceSlack R.q R.m R.e R.rho R.L = R.slack := by
    rw [formalRow_slack_eq_ceSlack]
  rw [hslack] at h
  exact h

/-- Sharpness of `W < 0` in `thm:search-redundancy`: the formal row with
`q = 4`, `L = 29`, `alpha = (2,4,11)`, `p_2 = p_3 = 1`, `alpha_q = 2`,
`p_q = 0`, `m = 20`, `e = 5`, `rho = 18` satisfies the identities, has
`W = 83 >= 0` and slack `-1`, and violates `L < (q - 3) m + 2`. -/
def sharpSearchRow : FormalRow :=
  { q := 4, L := 29
    alpha := fun i => if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 11 else 0
    p := fun i => if i = 2 then 1 else if i = 3 then 1 else 0
    n := 5, D := 0, delta := 0, alphaQ := 2, pQ := 0
    m := 20, e := 5, rho := 18 }

theorem search_redundancy_sharp_Wpos :
    IsFormalRow sharpSearchRow ∧ sharpSearchRow.q = 4 ∧ 5 ≤ sharpSearchRow.n ∧
      sharpSearchRow.W = 83 ∧ sharpSearchRow.slack = -1 ∧
      ¬ ((sharpSearchRow.L : ℤ) < ((sharpSearchRow.q : ℤ) - 3) * (sharpSearchRow.m : ℤ) + 2) := by
  have hrow : IsFormalRow sharpSearchRow := by
    unfold IsFormalRow profileIdentity levelIdentity sumAlpha sumLevelAlpha
    decide
  refine ⟨hrow, by decide, by decide, ?_, ?_, ?_⟩
  · unfold FormalRow.W FormalRow.c sharpSearchRow
    norm_num
  · unfold FormalRow.slack sharpSearchRow
    norm_num
  · unfold sharpSearchRow
    norm_num

/-- Sharpness of `q >= 4` in `thm:integer-vacuity`, formal-row witness
`q = 2` with `(L, alpha_1, n, alpha_2, p_2, m, e, rho) = (6,4,5,15,0,20,5,5)`:
`W = -5 < 0` and slack `-5`. -/
def sharpQ2Row : FormalRow :=
  { q := 2, L := 6
    alpha := fun i => if i = 1 then 4 else 0
    p := fun _ => 0
    n := 5, D := 0, delta := 0, alphaQ := 15, pQ := 0
    m := 20, e := 5, rho := 5 }

theorem thm_integer_vacuity_sharp_q2_row :
    IsFormalRow sharpQ2Row ∧ sharpQ2Row.W = -5 ∧ sharpQ2Row.slack = -5 := by
  have hrow : IsFormalRow sharpQ2Row := by
    unfold IsFormalRow profileIdentity levelIdentity sumAlpha sumLevelAlpha
    decide
  refine ⟨hrow, ?_, ?_⟩
  · unfold FormalRow.W FormalRow.c sharpQ2Row
    norm_num
  · unfold FormalRow.slack sharpQ2Row
    norm_num

/-! ## Numerical-semigroup consequences (`thm:counterexample-bound` and
`prop:counterexample-interval`) -/

/-- The conductor is `q m - rho` in integer form. -/
lemma ce_conductor_eq_q_mul_sub_rho_Z (S : NS) :
    (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
  have h := S.conductor_add_rho
  have : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast h
  linarith

/-- Series form of the universal bound (`cor:series-form`), in `ℕ`/`ℤ`
notation: `ell <= (q - 2) m + e + 1 - rho`. -/
lemma ce_series_form_Z (S : NS) :
    (S.L.card : ℤ) ≤ ((S.q : ℤ) - 2) * (S.mult : ℤ) + (S.embeddingDim : ℤ) + 1 - (S.rho : ℤ) :=
  (cor_series_form S).2.1

/-- The conductor is at least the multiplicity. -/
lemma ce_conductor_ge_mult (S : NS) : S.mult ≤ S.conductor := by
  have hm2 := two_le_mult S
  have hgap : S.mult - 1 ∉ S := by
    intro hmem
    have hpos : 0 < S.mult - 1 := by omega
    have hle := S.mult_le hmem hpos
    omega
  have hle : S.mult - 1 ≤ S.frob := S.le_frob hgap
  unfold NS.conductor
  omega

lemma ce_L_card_pos (S : NS) : 0 < S.L.card := by
  apply Finset.card_pos.mpr
  refine ⟨0, ?_⟩
  rw [NS.mem_L]
  exact ⟨S.zero_mem, S.conductor_pos⟩

/-- Core of `thm:counterexample-bound`: under `W < 0` and `3e < m`,
`3 (ell - 1) < (3q - 5) m`. -/
theorem ce_counterexample_bound_core (S : NS) (hW : S.W < 0)
    (he3 : 3 * S.embeddingDim < S.mult) :
    3 * (S.L.card - 1) < (3 * S.q - 5) * S.mult := by
  have hq2 : 2 ≤ S.q := two_le_q_of_W_neg S hW
  have hbound := ce_series_form_Z S
  have he3Z : 3 * (S.embeddingDim : ℤ) < (S.mult : ℤ) := by exact_mod_cast he3
  have hrho0 : (0 : ℤ) ≤ S.rho := by positivity
  have hLpos : 1 ≤ S.L.card := ce_L_card_pos S
  have hq' : (2 : ℤ) ≤ S.q := by exact_mod_cast hq2
  have h3ell : 3 * (S.L.card : ℤ) ≤ (3 * (S.q : ℤ) - 5) * (S.mult : ℤ) + 2 := by
    nlinarith [hbound, he3Z, hrho0]
  have hstrictZ : 3 * ((S.L.card : ℤ) - 1) < (3 * (S.q : ℤ) - 5) * (S.mult : ℤ) := by
    linarith
  have hLsub : ((S.L.card - 1 : ℕ) : ℤ) = (S.L.card : ℤ) - 1 := by
    rw [Nat.cast_sub hLpos]; norm_num
  have hqsub : ((3 * S.q - 5 : ℕ) : ℤ) = 3 * (S.q : ℤ) - 5 := by
    have : 5 ≤ 3 * S.q := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [← hLsub, ← hqsub] at hstrictZ
  exact_mod_cast hstrictZ

lemma ce_counterexample_bound_floor (S : NS) (hW : S.W < 0)
    (he3 : 3 * S.embeddingDim < S.mult) :
    3 * (S.L.card - 1) / (3 * S.q - 5) + 1 ≤ S.mult := by
  have h := ce_counterexample_bound_core S hW he3
  have hq2 : 2 ≤ S.q := two_le_q_of_W_neg S hW
  have hd : 0 < 3 * S.q - 5 := by omega
  have hdivlt : 3 * (S.L.card - 1) / (3 * S.q - 5) < S.mult := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm S.mult (3 * S.q - 5)]
    exact h
  omega

lemma ce_counterexample_bound_length (S : NS) (hW : S.W < 0)
    (he3 : 3 * S.embeddingDim < S.mult) :
    S.L.card ≤ ((3 * S.q - 5) * S.mult + 2) / 3 := by
  have h := ce_counterexample_bound_core S hW he3
  have hq2 : 2 ≤ S.q := two_le_q_of_W_neg S hW
  have ha : 3 * (S.L.card - 1) + 3 ≤ (3 * S.q - 5) * S.mult + 2 := by omega
  have hLpos := ce_L_card_pos S
  have h3 : 3 * S.L.card ≤ (3 * S.q - 5) * S.mult + 2 := by omega
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
  omega

/-- The two integer floor restatements of `3 (ell - 1) < (3q - 5) m` are
equivalent to the strict inequality (with `q >= 2`, so `3q - 5 >= 1`). -/
theorem counterexample_bound_forms_iff (S : NS) (hq2 : 2 ≤ S.q) :
    (3 * (S.L.card - 1) < (3 * S.q - 5) * S.mult) ↔
      ((3 * (S.L.card - 1)) / (3 * S.q - 5) + 1 ≤ S.mult ∧
        S.L.card ≤ ((3 * S.q - 5) * S.mult + 2) / 3) := by
  have hd : 0 < 3 * S.q - 5 := by omega
  have hLpos := ce_L_card_pos S
  have h3L : 3 * S.L.card = 3 * (S.L.card - 1) + 3 := by omega
  constructor
  · intro h
    constructor
    · have h1 : 3 * (S.L.card - 1) / (3 * S.q - 5) < S.mult := by
        rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm S.mult (3 * S.q - 5)]
        exact h
      omega
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
      omega
  · rintro ⟨hfl, -⟩
    have hlt : 3 * (S.L.card - 1) / (3 * S.q - 5) < S.mult := by omega
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm S.mult (3 * S.q - 5)] at hlt
    exact hlt

/-- `thm:counterexample-bound`.  Under `rec:eliahou`, a counterexample
(`W(S) < 0`) satisfies `3 (ell - 1) < (3q - 5) m`, equivalently
`m >= floor(3 (ell - 1)/(3q - 5)) + 1` and
`ell <= floor(((3q - 5) m + 2)/3)`. -/
theorem thm_counterexample_bound (hE : RecEliahou) (S : NS) (hW : S.W < 0) :
    3 * (S.L.card - 1) < (3 * S.q - 5) * S.mult ∧
      (3 * (S.L.card - 1)) / (3 * S.q - 5) + 1 ≤ S.mult ∧
      S.L.card ≤ ((3 * S.q - 5) * S.mult + 2) / 3 := by
  have he3 := hE.three_mul_lt hW
  exact ⟨ce_counterexample_bound_core S hW he3,
    ce_counterexample_bound_floor S hW he3,
    ce_counterexample_bound_length S hW he3⟩

/-- Combined counterexample package with all three recalled inputs: `m >= 20`
(rec:kliem), `3e < m` (rec:eliahou), `n >= 5` (rec:svoray), `q >= 2`,
`rho <= m - 2`, and the universal-bound inequality. -/
theorem counterexample_invariants_and_bound (hK : RecKliem) (hE : RecEliahou)
    (hS : RecSvoray) (S : NS) (hW : S.W < 0) :
    20 ≤ S.mult ∧ 3 * S.embeddingDim < S.mult ∧ 5 ≤ S.Pleft.card ∧
      2 ≤ S.q ∧ S.rho + 2 ≤ S.mult ∧
      3 * (S.L.card - 1) < (3 * S.q - 5) * S.mult := by
  have hinv := counterexample_invariants hK hE hS hW
  have hrho2 : S.rho + 2 ≤ S.mult := by
    have := rho_le_mult_sub_two S
    omega
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hrho2, ?_⟩
  exact (thm_counterexample_bound hE S hW).1

/-- For a counterexample, the number of elements below the conductor lies
between the depth and the smaller of the two upper bounds. -/
lemma ce_counterexample_upper_one (S : NS) (hq2 : 2 ≤ S.q) :
    S.L.card ≤ (S.q - 2) * S.mult + S.embeddingDim + 1 - S.rho := by
  have hZ := ce_series_form_Z S
  have hLpos := ce_L_card_pos S
  have hqcast : ((S.q - 2 : ℕ) : ℤ) = (S.q : ℤ) - 2 := by
    rw [Nat.cast_sub hq2]; norm_num
  have hposZ : (1 : ℤ) ≤ ((S.q : ℤ) - 2) * (S.mult : ℤ) + (S.embeddingDim : ℤ) + 1 - (S.rho : ℤ) := by
    have : (1 : ℤ) ≤ (S.L.card : ℤ) := by exact_mod_cast hLpos
    linarith
  have hrhsZ : (S.rho : ℤ) ≤ (((S.q - 2) * S.mult + S.embeddingDim + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hqcast]
    linarith
  have hrho_le : S.rho ≤ (S.q - 2) * S.mult + S.embeddingDim + 1 := by
    exact_mod_cast hrhsZ
  have hcast : (((S.q - 2) * S.mult + S.embeddingDim + 1 - S.rho : ℕ) : ℤ) =
      ((S.q : ℤ) - 2) * (S.mult : ℤ) + (S.embeddingDim : ℤ) + 1 - (S.rho : ℤ) := by
    rw [Nat.cast_sub hrho_le]
    push_cast
    rw [hqcast]
  have : (S.L.card : ℤ) ≤ (((S.q - 2) * S.mult + S.embeddingDim + 1 - S.rho : ℕ) : ℤ) := by
    rw [hcast]; exact hZ
  exact_mod_cast this

lemma ce_counterexample_upper_two (S : NS) (hW : S.W < 0) :
    S.L.card ≤ (S.q * S.mult - S.rho - 1) / S.embeddingDim := by
  have hepos := one_le_embeddingDim S
  unfold NS.W at hW
  have hcZ := ce_conductor_eq_q_mul_sub_rho_Z S
  have hleZ : (S.embeddingDim : ℤ) * (S.L.card : ℤ) ≤
      (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) - 1 := by
    linarith
  have hm2 := two_le_mult S
  have hcge := ce_conductor_ge_mult S
  have hqmr : S.rho + 1 ≤ S.q * S.mult := by
    have h := S.conductor_add_rho
    omega
  have hcastR : ((S.q * S.mult - S.rho - 1 : ℕ) : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) - 1 := by
    have hEq : S.q * S.mult - S.rho - 1 = S.q * S.mult - (S.rho + 1) := by omega
    rw [hEq, Nat.cast_sub hqmr]
    push_cast
    ring
  have hleNat : S.embeddingDim * S.L.card ≤ S.q * S.mult - S.rho - 1 := by
    have : ((S.embeddingDim * S.L.card : ℕ) : ℤ) ≤ ((S.q * S.mult - S.rho - 1 : ℕ) : ℤ) := by
      rw [hcastR]
      push_cast
      linarith
    exact_mod_cast this
  rw [Nat.le_div_iff_mul_le hepos]
  rw [Nat.mul_comm]
  exact hleNat

/-- `prop:counterexample-interval`.  For a counterexample to Wilf's
conjecture,
`q <= ell <= min((q - 2) m + e + 1 - rho, floor((q m - rho - 1)/e))`. -/
theorem prop_counterexample_interval (S : NS) (hW : S.W < 0) :
    S.q ≤ S.L.card ∧
      S.L.card ≤ (S.q - 2) * S.mult + S.embeddingDim + 1 - S.rho ∧
      S.L.card ≤ (S.q * S.mult - S.rho - 1) / S.embeddingDim ∧
      S.L.card ≤ min ((S.q - 2) * S.mult + S.embeddingDim + 1 - S.rho)
        ((S.q * S.mult - S.rho - 1) / S.embeddingDim) := by
  have hq2 : 2 ≤ S.q := two_le_q_of_W_neg S hW
  have h1 := q_le_L_card S
  have h2 := ce_counterexample_upper_one S hq2
  have h3 := ce_counterexample_upper_two S hW
  exact ⟨h1, h2, h3, le_min h2 h3⟩

/-! ## First values (`prop:counterexample-first-values`) -/

/-- The inequality `3 (ell - 1) < (3q - 5) m`, restricted to `m >= 20`,
forces `m >= 21`. -/
def Forces21 (q ell : ℕ) : Prop :=
  ∀ m : ℕ, 20 ≤ m → 3 * (ell - 1) < (3 * q - 5) * m → 21 ≤ m

theorem forces21_iff (q ell : ℕ) (hq : 4 ≤ q) :
    Forces21 q ell ↔ 20 * (3 * q - 5) ≤ 3 * (ell - 1) := by
  constructor
  · intro h
    by_contra hlt
    have hlt' : 3 * (ell - 1) < (3 * q - 5) * 20 := by omega
    have h20 := h 20 (le_refl 20) hlt'
    omega
  · intro h m hm hineq
    by_contra hm21
    have hm20 : m = 20 := by omega
    subst hm20
    omega

theorem forces21_q4 (ell : ℕ) : Forces21 4 ell ↔ 48 ≤ ell := by
  rw [forces21_iff 4 ell (by norm_num)]; omega

theorem forces21_q5 (ell : ℕ) : Forces21 5 ell ↔ 68 ≤ ell := by
  rw [forces21_iff 5 ell (by norm_num)]; omega

theorem forces21_q6 (ell : ℕ) : Forces21 6 ell ↔ 88 ≤ ell := by
  rw [forces21_iff 6 ell (by norm_num)]; omega

theorem forces21_q7 (ell : ℕ) : Forces21 7 ell ↔ 108 ≤ ell := by
  rw [forces21_iff 7 ell (by norm_num)]; omega

theorem forces21_q8 (ell : ℕ) : Forces21 8 ell ↔ 128 ≤ ell := by
  rw [forces21_iff 8 ell (by norm_num)]; omega

/-- `prop:counterexample-first-values`.  With only `m >= 20`, the inequality
`3 (ell - 1) < (3q - 5) m` forces `m >= 21` first at
`ell = 48, 68, 88, 108, 128` for `q = 4, 5, 6, 7, 8` (each equivalence below
also gives the sharpness at the previous value); at the cells
`(q, ell) = (4,40), (5,39), (6,42), (7,43)` the bound only gives
`m >= 17, 12, 10, 8`. -/
theorem prop_counterexample_first_values :
    (∀ ell, Forces21 4 ell ↔ 48 ≤ ell) ∧
    (∀ ell, Forces21 5 ell ↔ 68 ≤ ell) ∧
    (∀ ell, Forces21 6 ell ↔ 88 ≤ ell) ∧
    (∀ ell, Forces21 7 ell ↔ 108 ≤ ell) ∧
    (∀ ell, Forces21 8 ell ↔ 128 ≤ ell) ∧
    (¬ Forces21 4 47 ∧ ¬ Forces21 5 67 ∧ ¬ Forces21 6 87 ∧
      ¬ Forces21 7 107 ∧ ¬ Forces21 8 127) ∧
    (3 * (40 - 1) / (3 * 4 - 5) + 1 = 17 ∧
      3 * (39 - 1) / (3 * 5 - 5) + 1 = 12 ∧
      3 * (42 - 1) / (3 * 6 - 5) + 1 = 10 ∧
      3 * (43 - 1) / (3 * 7 - 5) + 1 = 8) := by
  refine ⟨forces21_q4, forces21_q5, forces21_q6, forces21_q7, forces21_q8, ?_, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [forces21_iff _ _ (by norm_num)] <;> norm_num

end Paper31
end NumericalSemigroup
