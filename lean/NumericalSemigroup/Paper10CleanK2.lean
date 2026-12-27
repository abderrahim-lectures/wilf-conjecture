import NumericalSemigroup.Paper10CleanInv

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper10

/-!
# Paper 10, `prop:cleanK2`

This file isolates the complete `K = 2` calculation.  The sumset cardinality is
proved for every multiplicity `s`, and the closed forms for `T` and `A` are
proved as exact integer identities.  The only recalled external input in the
last theorem is `RecFGH`, used precisely in the branch `p_q = 0`.
-/

/-- A multiset supported on the two distinct naturals `a` and `b` is determined
by its two multiplicities. -/
lemma multiset_pair_decomposition (u : Multiset ℕ) {a b : ℕ} (hab : a ≠ b)
    (hu : ∀ x ∈ u, x = a ∨ x = b) :
    u = Multiset.replicate (u.count a) a + Multiset.replicate (u.count b) b := by
  classical
  -- It suffices to compare the multiplicity of every natural `x`.
  apply Multiset.ext.mpr
  intro x
  by_cases hxa : x = a
  · -- At `a`, only the first replicate contributes.
    subst x
    simp [Multiset.count_replicate, Ne.symm hab]
  · by_cases hxb : x = b
    · -- At `b`, only the second replicate contributes.
      subst x
      simp [Multiset.count_replicate, hab]
    · -- Away from `a` and `b`, both sides have multiplicity zero.
      have hx : x ∉ u := by
        intro hxu
        rcases hu x hxu with h | h
        · exact hxa h
        · exact hxb h
      rw [Multiset.count_eq_zero.mpr hx]
      simp [Multiset.count_replicate, Ne.symm hxa, Ne.symm hxb]

/-- The cardinality of a two-value multiset is the sum of its two
multiplicities. -/
lemma multiset_pair_card (u : Multiset ℕ) {a b : ℕ} (hab : a ≠ b)
    (hu : ∀ x ∈ u, x = a ∨ x = b) :
    u.card = u.count a + u.count b := by
  -- Replace only the left-hand occurrence by the multiplicity decomposition.
  conv_lhs => rw [multiset_pair_decomposition u hab hu]
  simp

/-- The sum of a two-value multiset, written using its cardinality and the
multiplicity of the larger value. -/
lemma multiset_pair_sum (u : Multiset ℕ) {a b : ℕ} (hab : a ≠ b)
    (hu : ∀ x ∈ u, x = a ∨ x = b) :
    (u.sum : ℤ) = (u.card : ℤ) * (a : ℤ) +
      (u.count b : ℤ) * ((b : ℤ) - (a : ℤ)) := by
  -- Expand the two replicates and arrange the sum over `ℤ`.
  conv_lhs => rw [multiset_pair_decomposition u hab hu]
  simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
  rw [multiset_pair_card u hab hu]
  push_cast
  ring

/-- Two multisets on `a < b` with the same cardinality and sum are equal.
This is the elementary injectivity fact behind `a_s = s + 1`. -/
lemma multiset_pair_eq_of_card_eq_of_sum_eq {u v : Multiset ℕ} {a b : ℕ}
    (hab : a < b)
    (hu : ∀ x ∈ u, x = a ∨ x = b) (hv : ∀ x ∈ v, x = a ∨ x = b)
    (hcard : u.card = v.card) (hsum : u.sum = v.sum) : u = v := by
  have habne : a ≠ b := Nat.ne_of_lt hab
  -- Write both sums in terms of the multiplicities of `b`.
  have husum := multiset_pair_sum u habne hu
  have hvsum := multiset_pair_sum v habne hv
  have hcardZ : (u.card : ℤ) = (v.card : ℤ) := by exact_mod_cast hcard
  have hsumZ : (u.sum : ℤ) = (v.sum : ℤ) := by exact_mod_cast hsum
  -- The positive coefficient `b - a` lets us cancel and compare these
  -- multiplicities.
  have habZ : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
  have hdpos : (0 : ℤ) < (b : ℤ) - (a : ℤ) := by omega
  have hdne : (b : ℤ) - (a : ℤ) ≠ 0 := ne_of_gt hdpos
  have hmul : (u.count b : ℤ) * ((b : ℤ) - (a : ℤ)) =
      (v.count b : ℤ) * ((b : ℤ) - (a : ℤ)) := by
    nlinarith
  have hcountbZ : (u.count b : ℤ) = (v.count b : ℤ) :=
    mul_right_cancel₀ hdne hmul
  have hcountb : u.count b = v.count b := by exact_mod_cast hcountbZ
  -- Equal total cardinality now forces the multiplicities of `a` to agree.
  have huca := multiset_pair_card u habne hu
  have hvca := multiset_pair_card v habne hv
  have hcounta : u.count a = v.count a := by omega
  -- The two multiplicity decompositions therefore coincide.
  calc
    u = Multiset.replicate (u.count a) a + Multiset.replicate (u.count b) b :=
      multiset_pair_decomposition u habne hu
    _ = Multiset.replicate (v.count a) a + Multiset.replicate (v.count b) b := by
      rw [hcounta, hcountb]
    _ = v := (multiset_pair_decomposition v habne hv).symm

/-- On a two-element set `{a,b}` with `a < b`, the unordered `n`-multiset sum
map is injective. -/
lemma sumSetN_pair_injective {a b : ℕ} (hab : a < b) (n : ℕ) :
    Function.Injective
      (fun s : Sym {x // x ∈ ({a, b} : Finset ℕ)} n =>
        (s.toMultiset.map Subtype.val).sum) := by
  intro u v huv
  -- Equality of `Sym` values reduces to equality of the underlying value
  -- multisets, after mapping the subtype back to `ℕ`.
  apply Sym.coe_injective
  apply Multiset.map_injective Subtype.val_injective
  apply multiset_pair_eq_of_card_eq_of_sum_eq hab
  · intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' := y.property
    rw [Finset.mem_insert, Finset.mem_singleton] at hy'
    exact hy'
  · intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' := y.property
    rw [Finset.mem_insert, Finset.mem_singleton] at hy'
    exact hy'
  · simp only [Multiset.card_map]
    exact u.2.trans v.2.symm
  · exact huv

/-- For `Δ = {α,β}` and `α < β`, every level sumset has the cardinality stated
in `prop:cleanK2`: `|sΔ| = s + 1`. -/
lemma card_sumSetN_pair {a b : ℕ} (hab : a < b) (s : ℕ) :
    (Paper9.sumSetN ({a, b} : Finset ℕ) s).card = s + 1 := by
  -- The general symmetric-multiset formula gives `(2+s-1).choose s`.
  rw [Paper9.card_sumSetN_of_injective (sumSetN_pair_injective hab s)]
  rw [Finset.card_pair (Nat.ne_of_lt hab)]
  -- This binomial coefficient is `(s+1).choose s = s+1`.
  have h : 2 + s - 1 = s + 1 := by omega
  rw [h, Nat.choose_succ_self_right]

/-- The integer-valued clean-allocation weight
`T = ∑_{s=1}^r (2r-2s+1) a_s`.  Using `ℤ` avoids truncated subtraction. -/
def allocationT (r : ℕ) (a : ℕ → ℕ) : ℤ :=
  ∑ s ∈ Finset.Icc 1 r,
    (2 * (r : ℤ) - 2 * (s : ℤ) + 1) * (a s : ℤ)

/-- The integer-valued clean-allocation weight
`A = ∑_{s=2}^{r+1} a_s`. -/
def allocationA (r : ℕ) (a : ℕ → ℕ) : ℤ :=
  ∑ s ∈ Finset.Icc 2 (r + 1), (a s : ℤ)

/-- Reindex `allocationT` as a sum over `i ∈ [0,r)`, where `s = i+1`. -/
lemma allocationT_eq_range (r : ℕ) (a : ℕ → ℕ) :
    allocationT r a = ∑ i ∈ Finset.range r,
      (2 * (r : ℤ) - 2 * ((i : ℤ) + 1) + 1) * (a (i + 1) : ℤ) := by
  unfold allocationT
  rw [show Finset.Icc 1 r = Finset.Ico 1 (r + 1) by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show 1 + i = i + 1 by omega]
  push_cast
  ring

/-- Reindex `allocationA` as a sum over `i ∈ [0,r)`, where `s = i+2`. -/
lemma allocationA_eq_range (r : ℕ) (a : ℕ → ℕ) :
    allocationA r a = ∑ i ∈ Finset.range r, (a (i + 2) : ℤ) := by
  unfold allocationA
  rw [show Finset.Icc 2 (r + 1) = Finset.Ico 2 (r + 2) by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show 2 + i = i + 2 by omega]

/-- The specialization of `T` to `a_s = s+1`. -/
def twoPointT (r : ℕ) : ℤ := allocationT r (fun s => s + 1)

/-- The specialization of `A` to `a_s = s+1`. -/
def twoPointA (r : ℕ) : ℤ := allocationA r (fun s => s + 1)

/-- Expand the `K=2` weight `T` as a quadratic-polynomial sum in the range
index `i`. -/
lemma twoPointT_eq_poly_sum (r : ℕ) :
    twoPointT r = ∑ i ∈ Finset.range r,
      (-2 * (i : ℤ) ^ 2 + (2 * (r : ℤ) - 5) * (i : ℤ) +
        (4 * (r : ℤ) - 2)) := by
  rw [twoPointT, allocationT_eq_range]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

/-- Expand the `K=2` weight `A` as an arithmetic sum. -/
lemma twoPointA_eq_poly_sum (r : ℕ) :
    twoPointA r = ∑ i ∈ Finset.range r, ((i : ℤ) + 3) := by
  rw [twoPointA, allocationA_eq_range]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

/-- Twice the sum of the first `n` range indices, over `ℤ`. -/
lemma two_mul_sum_range_int (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i : ℤ)) =
      (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- Six times the sum of the squares of the first `n` range indices. -/
lemma six_mul_sum_range_sq_int (n : ℕ) :
    6 * (∑ i ∈ Finset.range n, (i : ℤ) ^ 2) =
      (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- Exact closed form for `T`, without integer division:
`6T = r(2r^2+9r+1)`. -/
lemma six_mul_twoPointT (r : ℕ) :
    6 * twoPointT r = (r : ℤ) * (2 * (r : ℤ) ^ 2 + 9 * (r : ℤ) + 1) := by
  rw [twoPointT_eq_poly_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have h1 := two_mul_sum_range_int r
  have h2 := six_mul_sum_range_sq_int r
  linear_combination (-2) * h2 + (3 * (2 * (r : ℤ) - 5)) * h1

/-- Exact closed form for `A`, without integer division:
`2A = r(r+5)`. -/
lemma two_mul_twoPointA (r : ℕ) :
    2 * twoPointA r = (r : ℤ) * ((r : ℤ) + 5) := by
  rw [twoPointA_eq_poly_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h1 := two_mul_sum_range_int r
  linear_combination h1

/-- The paper's displayed closed form for `T`, written in `ℚ` so the division
by six is literal. -/
lemma twoPointT_closed (r : ℕ) :
    (twoPointT r : ℚ) =
      (r : ℚ) * (2 * (r : ℚ) ^ 2 + 9 * (r : ℚ) + 1) / 6 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (six_mul_twoPointT r)
  push_cast at h
  linarith

/-- The paper's displayed closed form for `A`, written in `ℚ`. -/
lemma twoPointA_closed (r : ℕ) :
    (twoPointA r : ℚ) = (r : ℚ) * ((r : ℚ) + 5) / 2 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (two_mul_twoPointA r)
  push_cast at h
  linarith

/-- Cast of `2 * Nat.choose r 2 = r * (r-1)` to the integer formula used in
the clean-`K=2` calculation. -/
lemma two_mul_choose_two_cast {r : ℕ} (hr : 1 ≤ r) :
    2 * (r.choose 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.two_mul_choose_two r)
  have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub hr]
    simp
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [hsub] at h
  exact h

/-- The direct computation `2rA-(K+1)T = choose r 2` at `K=2`. -/
lemma twoPointTA_identity {r : ℕ} (hr : 1 ≤ r) :
    2 * (r : ℤ) * twoPointA r - 3 * twoPointT r = (r.choose 2 : ℤ) := by
  have hT := six_mul_twoPointT r
  have hA := two_mul_twoPointA r
  have hC := two_mul_choose_two_cast hr
  apply mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0)
  linear_combination (6 * (r : ℤ)) * hA - 3 * hT - 3 * hC

/-- The Wilf formula at `K=2`, reduced to
`W = p_q T + rho - choose r 2`. -/
lemma cleanK2_W_eq {r : ℕ} (hr : 1 ≤ r) (pq rho : ℤ) :
    (3 + pq) * twoPointT r - 2 * (r : ℤ) * twoPointA r + rho =
      pq * twoPointT r + rho - (r.choose 2 : ℤ) := by
  have h := twoPointTA_identity hr
  linear_combination -h

/-- Six times the positive branch remainder `T - choose r 2`. -/
lemma six_mul_twoPointT_sub_choose {r : ℕ} (hr : 1 ≤ r) :
    6 * (twoPointT r - (r.choose 2 : ℤ)) =
      (r : ℤ) * (2 * (r : ℤ) ^ 2 + 6 * (r : ℤ) + 4) := by
  have hT := six_mul_twoPointT r
  have hC := two_mul_choose_two_cast hr
  linear_combination hT - 3 * hC

/-- For `r ≥ 1`, `T - choose r 2` is strictly positive. -/
lemma twoPointT_sub_choose_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < twoPointT r - (r.choose 2 : ℤ) := by
  have h := six_mul_twoPointT_sub_choose hr
  have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hpoly : (0 : ℤ) < 2 * (r : ℤ) ^ 2 + 6 * (r : ℤ) + 4 := by
    nlinarith [sq_nonneg (r : ℤ)]
  have hright : (0 : ℤ) <
      (r : ℤ) * (2 * (r : ℤ) ^ 2 + 6 * (r : ℤ) + 4) :=
    mul_pos hrZ hpoly
  nlinarith

/-- The integer-valued `allocationT` is exactly the cast of B4's
natural-valued `cleanT`. -/
lemma allocationT_eq_cleanT (r : ℕ) (a : ℕ → ℕ) :
    allocationT r a = (cleanT r a : ℤ) := by
  rw [allocationT_eq_range]
  unfold cleanT
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hir : i < r := Finset.mem_range.mp hi
  have hsub : 2 * (i + 1) ≤ 2 * r := by omega
  have hw : ((2 * r - 2 * (i + 1) + 1 : ℕ) : ℤ) =
      2 * (r : ℤ) - 2 * ((i : ℤ) + 1) + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hsub,
      Nat.cast_ofNat]
  rw [Nat.cast_mul, hw]

/-- The integer-valued `allocationA` is exactly the cast of B4's
natural-valued `cleanA`. -/
lemma allocationA_eq_cleanA (r : ℕ) (a : ℕ → ℕ) :
    allocationA r a = (cleanA r a : ℤ) := by
  rw [allocationA_eq_range]
  unfold cleanA
  rw [Nat.cast_sum]

/-- On `Δ = {α,β}`, the general clean `T` specializes to `twoPointT`. -/
lemma allocationT_eq_twoPointT_of_pair {r : ℕ} {Δ : Finset ℕ} {a : ℕ → ℕ}
    {α β : ℕ} (hΔ : Δ = ({α, β} : Finset ℕ)) (hαβ : α < β)
    (ha : ∀ s : ℕ, a s = (Paper9.sumSetN Δ s).card) :
    allocationT r a = twoPointT r := by
  unfold allocationT twoPointT
  apply Finset.sum_congr rfl
  intro s hs
  have hcard : a s = s + 1 := by
    rw [ha s, hΔ, card_sumSetN_pair hαβ]
  rw [hcard]

/-- On `Δ = {α,β}`, the general clean `A` specializes to `twoPointA`. -/
lemma allocationA_eq_twoPointA_of_pair {r : ℕ} {Δ : Finset ℕ} {a : ℕ → ℕ}
    {α β : ℕ} (hΔ : Δ = ({α, β} : Finset ℕ)) (hαβ : α < β)
    (ha : ∀ s : ℕ, a s = (Paper9.sumSetN Δ s).card) :
    allocationA r a = twoPointA r := by
  unfold allocationA twoPointA
  apply Finset.sum_congr rfl
  intro s hs
  have hcard : a s = s + 1 := by
    rw [ha s, hΔ, card_sumSetN_pair hαβ]
  rw [hcard]

/-- **Paper 10, `prop:cleanK2`.**  For clean invariant data with
`Δ = {α,β}`, `α < β`, and `K = 2`, the Wilf number has the reduced formula
`W = p_q*T + rho - choose r 2` and is nonnegative.  In the `p_q = 0` branch,
`prop_cleaninv` gives `e = 3`, and the explicit recalled FGH input is used. -/
theorem prop_cleanK2_of_pair (hFGH : RecFGH) (S : NS) (D : CleanInvariantData S)
    (Δ : Finset ℕ) (α β : ℕ) (hΔ : Δ = ({α, β} : Finset ℕ)) (hαβ : α < β)
    (hK : D.K = 2)
    (ha : ∀ s : ℕ, D.a s = (Paper9.sumSetN Δ s).card) :
    S.W = (S.p S.q : ℤ) * twoPointT D.r + (S.rho : ℤ) -
        (D.r.choose 2 : ℤ) ∧ 0 ≤ S.W := by
  -- Bridge the natural-valued invariant sums to the exact integer formulas.
  have hT : (cleanT D.r D.a : ℤ) = twoPointT D.r := by
    rw [← allocationT_eq_cleanT]
    exact allocationT_eq_twoPointT_of_pair hΔ hαβ ha
  have hA : (cleanA D.r D.a : ℤ) = twoPointA D.r := by
    rw [← allocationA_eq_cleanA]
    exact allocationA_eq_twoPointA_of_pair hΔ hαβ ha
  -- Substitute `K = 2` in B4's general clean Wilf formula.
  have hInv := prop_cleaninv_of_data S D
  have hW0 := hInv.2.2.2.2
  rw [hK, hT, hA] at hW0
  have hW : S.W = (3 + (S.p S.q : ℤ)) * twoPointT D.r -
      2 * (D.r : ℤ) * twoPointA D.r + (S.rho : ℤ) := by
    rw [hW0]
    ring
  have hWreduced : S.W = (S.p S.q : ℤ) * twoPointT D.r + (S.rho : ℤ) -
      (D.r.choose 2 : ℤ) :=
    hW.trans (cleanK2_W_eq D.hr (S.p S.q : ℤ) (S.rho : ℤ))
  refine ⟨hWreduced, ?_⟩
  -- The embedding-dimension formula is also supplied by `prop_cleaninv`.
  have he : S.embeddingDim = 3 + S.p S.q := by
    have he0 := hInv.2.2.1
    omega
  by_cases hp : S.p S.q = 0
  · -- At `p_q = 0`, `e = 3`; this is precisely the FGH branch.
    apply prop_fgh hFGH S
    rw [he, hp]
  · -- At `p_q ≥ 1`, compare `p_q*T` with `T` and use `T > choose r 2`.
    rw [hWreduced]
    have hp1 : (1 : ℤ) ≤ (S.p S.q : ℤ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp)
    have hpos := twoPointT_sub_choose_pos D.hr
    have hC : (0 : ℤ) ≤ (D.r.choose 2 : ℤ) := by positivity
    have hTnonneg : (0 : ℤ) ≤ twoPointT D.r := by omega
    have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hTnonneg]

/-- The one-fold unordered sumset is the original finset. -/
lemma sumSetN_one (Δ : Finset ℕ) : Paper9.sumSetN Δ 1 = Δ := by
  classical
  ext x
  rw [Paper9.mem_sumSetN_iff]
  constructor
  · rintro ⟨u, hu, hcard, rfl⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    have ha := hu a (by simp)
    simpa using ha
  · intro hx
    refine ⟨{x}, ?_, by simp, by simp⟩
    simpa using hx

/-- **Paper 10, `prop:cleanK2`.**  Every clean invariant package with `K = 2`
and the sumset cardinalities `a_s = |sΔ|` satisfies Wilf's inequality.  The
ordered-pair representation of `Δ` is derived, not assumed separately. -/
theorem prop_cleanK2_of_data (hFGH : RecFGH) (S : NS) (D : CleanInvariantData S)
    (Δ : Finset ℕ) (hK : D.K = 2)
    (ha : ∀ s : ℕ, D.a s = (Paper9.sumSetN Δ s).card) :
    S.W = (S.p S.q : ℤ) * twoPointT D.r + (S.rho : ℤ) -
        (D.r.choose 2 : ℤ) ∧ 0 ≤ S.W := by
  -- Identify `|Δ|` with `K` using the one-fold sumset.
  have hΔcard : Δ.card = 2 := by
    calc
      Δ.card = (Paper9.sumSetN Δ 1).card := by rw [sumSetN_one]
      _ = D.a 1 := (ha 1).symm
      _ = D.K := D.ha_one
      _ = 2 := hK
  -- Apply the pair form after ordering the two elements of `Δ`.
  obtain ⟨α, β, hαβ, hΔ⟩ := Paper9.exists_ordered_pair_of_card_eq_two hΔcard
  exact prop_cleanK2_of_pair hFGH S D Δ α β hΔ hαβ hK ha

end Paper10
end NumericalSemigroup

