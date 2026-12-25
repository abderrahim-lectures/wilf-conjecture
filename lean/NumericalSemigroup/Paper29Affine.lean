import NumericalSemigroup.Paper29Core
import NumericalSemigroup.Paper29Finite

/-!
# Paper 29 (`wilf-positioned-semigroups.tex`): affine bounds for the defect

This file formalizes Section 5 (`sec:affine`) of Paper 29 on the project's
`NumericalSemigroup.NS` base.  The paper's assumption `S ≠ ℕ` is built into
the `NS` structure (`NS.exists_gap`).

Main paper labels and their Lean declarations (all in namespace
`NumericalSemigroup.NS`):

* `lem:left-equals-m` — `NS.left_equals_m`
* `prop:affine-threshold` — `NS.affine_threshold`
* `cor:affine-windows` (i) — `NS.affine_windows_i`
* `cor:affine-windows` (ii) — `NS.affine_windows_ii`
* `cor:affine-windows` (iii) — analytic reduction
  `NS.affine_windows_iii_reduce`, conditional exclusion `NS.affine_windows_iii`
* `cor:affine-windows` (iv) — analytic reduction
  `NS.affine_windows_iv_reduce`, conditional exclusion `NS.affine_windows_iv`,
  and the `c₁ = 6` candidate analysis
  `NS.affine_windows_c1eq6_reduce`, `NS.affine_windows_c1eq6_admissible`

Finite exclusions (exact checks of genus 13 and genus ≤ 17) are explicit
hypotheses of the conditional theorems `affine_windows_iii` and
`affine_windows_iv`; see `Genus13TupleExcluded` and `Genus17PairsExcluded`.
-/

open Classical

namespace NumericalSemigroup
namespace NS

/-! ## Multiples of the multiplicity below the conductor -/

lemma mul_mult_lt_conductor_of_lt_q (S : NS) {j : ℕ} (hj : j < S.q) :
    j * S.mult < S.conductor := by
  have hqpos := S.q_pos
  have hqm : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
    have hq1 : S.q = (S.q - 1) + 1 := by omega
    calc (S.q - 1) * S.mult + S.mult = ((S.q - 1) + 1) * S.mult := by
          rw [add_mul, one_mul]
      _ = S.q * S.mult := by rw [← hq1]
  have hjle : j * S.mult ≤ (S.q - 1) * S.mult :=
    Nat.mul_le_mul_right _ (by omega)
  have hcr := S.conductor_add_rho
  have hr := S.rho_lt_mult
  omega

lemma mem_L_of_lt_q (S : NS) {j : ℕ} (hj : j < S.q) :
    j * S.mult ∈ S.L := by
  rw [S.mem_L]
  exact ⟨S.mul_mult_mem j, mul_mult_lt_conductor_of_lt_q S hj⟩

lemma range_mul_subset_L (S : NS) :
    (Finset.range S.q).image (fun j => j * S.mult) ⊆ S.L := by
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact mem_L_of_lt_q S (Finset.mem_range.mp hj)

lemma card_image_mul_range (S : NS) :
    ((Finset.range S.q).image (fun j => j * S.mult)).card = S.q := by
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_range]
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_right S.mult_pos hab

lemma q_le_ell (S : NS) : S.q ≤ S.ell := by
  have hsub := range_mul_subset_L S
  have hcard := card_image_mul_range S
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

/-! ## The `q = 1` case: `S = O_m` has `e = m` -/

lemma q1_conductor_eq_mult {S : NS} (hq : S.q = 1) : S.conductor = S.mult := by
  have h := S.conductor_eq_q_mul_sub_rho
  rw [hq, one_mul] at h
  have hcS : S.conductor ∈ S := S.conductor_mem
  have hcp : 0 < S.conductor := S.conductor_pos
  have hmle : S.mult ≤ S.conductor := S.mult_le hcS hcp
  omega

lemma mem_iff_eq_zero_or_mult_le_of_q_eq_one {S : NS} (hq : S.q = 1) (x : ℕ) :
    x ∈ S ↔ x = 0 ∨ S.mult ≤ x := by
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (S.mult_le hx (Nat.pos_of_ne_zero hx0))
  · rintro (rfl | hle)
    · exact S.zero_mem
    · have hc := q1_conductor_eq_mult hq
      exact S.mem_of_conductor_le (by omega)

lemma primitives_eq_Ico_of_q_eq_one {S : NS} (hq : S.q = 1) :
    S.primitives = Finset.Ico S.mult (2 * S.mult) := by
  ext x
  rw [S.mem_primitives, Finset.mem_Ico]
  constructor
  · intro hx
    obtain ⟨hxS, hxpos, hxnot⟩ := hx
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hmem := (mem_iff_eq_zero_or_mult_le_of_q_eq_one hq x).1 hxS
      omega
    · by_contra hge
      have hge' : 2 * S.mult ≤ x := by omega
      have hy : S.mult ∈ S := S.mult_mem
      have hz : x - S.mult ∈ S := by
        have hge_m : S.mult ≤ x - S.mult := by omega
        have hc := q1_conductor_eq_mult hq
        exact S.mem_of_conductor_le (by omega)
      have hyp : 0 < S.mult := S.mult_pos
      have hzp : 0 < x - S.mult := by omega
      have hsum : x = S.mult + (x - S.mult) := by omega
      exact hxnot S.mult (x - S.mult) hy hz hyp hzp hsum
  · intro hx
    obtain ⟨hge, hlt⟩ := hx
    have hxS : x ∈ S := by
      have hc := q1_conductor_eq_mult hq
      exact S.mem_of_conductor_le (by omega)
    have hxpos : 0 < x := by omega
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hyp hzp heq
    have hym := S.mult_le hy hyp
    have hzm := S.mult_le hz hzp
    omega

lemma embeddingDim_eq_mult_of_q_eq_one {S : NS} (hq : S.q = 1) :
    S.embeddingDim = S.mult := by
  unfold NS.embeddingDim
  rw [primitives_eq_Ico_of_q_eq_one hq, Nat.card_Ico]
  omega

/-! ## Threshold consequences of `e < m` -/

lemma q_ge_two_of_embeddingDim_lt_mult (S : NS) (hem : S.embeddingDim < S.mult) :
    2 ≤ S.q := by
  have hqpos := S.q_pos
  have hne : S.q ≠ 1 := by
    intro hq
    have he := embeddingDim_eq_mult_of_q_eq_one hq
    omega
  omega

lemma q_lt_ell_of_embeddingDim_lt_mult (S : NS) (hem : S.embeddingDim < S.mult) :
    S.q < S.ell := by
  have hq2 := q_ge_two_of_embeddingDim_lt_mult S hem
  have hle := q_le_ell S
  by_contra hge
  have heq : S.ell = S.q := by omega
  have h := S.left_equals_m hq2 heq
  omega

/-- **`prop:affine-threshold`**. For `e ≥ 5`, `e < m`, and any integers
`c₀, c₁ ≥ 0` with `d ≤ c₀ ℓ + c₁`, we have `ℓ ≥ 3` and
`W(S) ≥ (e - 2 - c₀) ℓ - c₁`. -/
theorem affine_threshold (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hbd : (S.d : ℤ) ≤ c0 * (S.ell : ℤ) + c1) :
    3 ≤ S.ell ∧
      ((S.embeddingDim : ℤ) - 2 - c0) * (S.ell : ℤ) - c1 ≤ S.W := by
  have _he5 := he5
  have _hc0 := hc0
  have _hc1 := hc1
  have hq2 := q_ge_two_of_embeddingDim_lt_mult S hem
  have hqlt := q_lt_ell_of_embeddingDim_lt_mult S hem
  have hell3 : 3 ≤ S.ell := by omega
  refine ⟨hell3, ?_⟩
  have hexpand : ((S.embeddingDim : ℤ) - 2 - c0) * (S.ell : ℤ) - c1
      = ((S.embeddingDim : ℤ) - 2) * (S.ell : ℤ)
        - (c0 * (S.ell : ℤ) + c1) := by ring
  rw [S.W_eq_ell_d, hexpand]
  linarith

/-! ## `cor:affine-windows` (i) and (ii): unconditional Wilf consequences -/

/-- **`cor:affine-windows` (i)**: `c₀ = 3`, `c₁ = 0`, `d ≤ 3ℓ` gives `W ≥ 0`. -/
theorem affine_windows_i (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hbd : (S.d : ℤ) ≤ 3 * (S.ell : ℤ)) :
    0 ≤ S.W := by
  have h := affine_threshold S he5 hem 3 0 (by norm_num) (by norm_num) (by linarith)
  obtain ⟨hell3, hW⟩ := h
  have hcoef : (0 : ℤ) ≤ (S.embeddingDim : ℤ) - 2 - 3 := by
    have he := (show (5 : ℤ) ≤ (S.embeddingDim : ℤ) from by exact_mod_cast he5)
    linarith
  have hell0 : (0 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast Nat.zero_le S.ell
  have hprod : (0 : ℤ) ≤ ((S.embeddingDim : ℤ) - 2 - 3) * (S.ell : ℤ) :=
    mul_nonneg hcoef hell0
  have hW' : ((S.embeddingDim : ℤ) - 2 - 3) * (S.ell : ℤ) - 0 ≤ S.W := by
    simpa using hW
  linarith

/-- **`cor:affine-windows` (ii)**: `c₀ ≤ 2` and `c₁ ≤ 3(3 - c₀)` give `W ≥ 0`. -/
theorem affine_windows_ii (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hc0le : c0 ≤ 2) (hc1le : c1 ≤ 3 * (3 - c0))
    (hbd : (S.d : ℤ) ≤ c0 * (S.ell : ℤ) + c1) :
    0 ≤ S.W := by
  have h := affine_threshold S he5 hem c0 c1 hc0 hc1 hbd
  obtain ⟨hell3, hW⟩ := h
  have hcoef : (3 - c0) ≤ (S.embeddingDim : ℤ) - 2 - c0 := by
    have he := (show (5 : ℤ) ≤ (S.embeddingDim : ℤ) from by exact_mod_cast he5)
    linarith
  have hell3Z : (3 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast hell3
  have hell0 : (0 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast Nat.zero_le S.ell
  have h3c0 : 0 ≤ 3 - c0 := by linarith
  have hstep1 : (3 - c0) * 3 ≤ (3 - c0) * (S.ell : ℤ) :=
    mul_le_mul_of_nonneg_left hell3Z h3c0
  have hstep2 : (3 - c0) * (S.ell : ℤ) ≤
      ((S.embeddingDim : ℤ) - 2 - c0) * (S.ell : ℤ) :=
    mul_le_mul_of_nonneg_right hcoef hell0
  have hcomm : (3 : ℤ) * (3 - c0) = (3 - c0) * 3 := by ring
  linarith

/-! ## `cor:affine-windows` (iii): the `(5,3,10,2,13,16)` window -/

/-- The exact genus-13 exclusion needed in `cor:affine-windows` (iii): there is
no numerical semigroup with invariant tuple `(e,ℓ,d,q,g,c) = (5,3,10,2,13,16)`. -/
def Genus13TupleExcluded : Prop :=
  ¬ ∃ T : NS, T.embeddingDim = 5 ∧ T.ell = 3 ∧ T.d = 10 ∧ T.q = 2 ∧
      T.genus = 13 ∧ T.conductor = 16

/-- **`cor:affine-windows` (iii), analytic reduction**: if `c₀ = 2`, `c₁ = 4`,
`d ≤ 2ℓ + 4` and `W(S) < 0`, then `(e,ℓ,d,q,g,c) = (5,3,10,2,13,16)`. -/
theorem affine_windows_iii_reduce (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4) (hWneg : S.W < 0) :
    S.embeddingDim = 5 ∧ S.ell = 3 ∧ S.d = 10 ∧ S.q = 2 ∧
      S.genus = 13 ∧ S.conductor = 16 := by
  have h := affine_threshold S he5 hem 2 4 (by norm_num) (by norm_num) (by linarith)
  obtain ⟨hell3, hW⟩ := h
  have he5eq : S.embeddingDim = 5 := by
    by_contra hne
    have he6 : 6 ≤ S.embeddingDim := by omega
    have he6Z : (6 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he6
    have hell3Z : (3 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast hell3
    have hell0 : (0 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast Nat.zero_le S.ell
    have hcoef : (2 : ℤ) ≤ (S.embeddingDim : ℤ) - 4 := by linarith
    have hprod : (2 : ℤ) * 3 ≤ ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) := by
      have h1 : (2 : ℤ) * 3 ≤ (2 : ℤ) * (S.ell : ℤ) :=
        mul_le_mul_of_nonneg_left hell3Z (by norm_num)
      have h2 : (2 : ℤ) * (S.ell : ℤ) ≤
          ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) :=
        mul_le_mul_of_nonneg_right hcoef hell0
      linarith
    have hW4 : ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) - 4 ≤ S.W := by
      have hrew : ((S.embeddingDim : ℤ) - 2 - 2) * (S.ell : ℤ)
          = ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) := by ring
      rw [hrew] at hW
      exact hW
    linarith
  have hWform : S.W = 3 * (S.ell : ℤ) - (S.d : ℤ) := by
    rw [S.W_eq_ell_d, he5eq]
    ring
  have hdge : 3 * (S.ell : ℤ) + 1 ≤ (S.d : ℤ) := by linarith
  have hell_le3 : S.ell ≤ 3 := by
    have hdle : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4 := hbd
    linarith
  have hell_eq3 : S.ell = 3 := by omega
  have hdgeZ : (10 : ℤ) ≤ (S.d : ℤ) := by
    have h := hdge
    rw [hell_eq3] at h
    norm_num at h
    exact_mod_cast h
  have hdleZ : (S.d : ℤ) ≤ 10 := by
    have h := hbd
    rw [hell_eq3] at h
    norm_num at h
    exact_mod_cast h
  have hd_eq10 : S.d = 10 := by
    omega
  have hq2 := q_ge_two_of_embeddingDim_lt_mult S hem
  have hqlt := q_lt_ell_of_embeddingDim_lt_mult S hem
  have hq_eq2 : S.q = 2 := by omega
  have hgenus : S.genus = 13 := by
    rw [S.genus_eq_ell_add_d, hell_eq3, hd_eq10]
  have hconductor : S.conductor = 16 := by
    rw [S.conductor_eq_two_ell_add_d, hell_eq3, hd_eq10]
  exact ⟨he5eq, hell_eq3, hd_eq10, hq_eq2, hgenus, hconductor⟩

/-- **`cor:affine-windows` (iii)**, conditional on the exact genus-13
exclusion `Genus13TupleExcluded`. -/
theorem affine_windows_iii (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4)
    (hno : Genus13TupleExcluded) : 0 ≤ S.W := by
  by_contra hneg
  have hneg' : S.W < 0 := lt_of_not_ge hneg
  obtain ⟨he, hell, hd, hq, hg, hc⟩ :=
    affine_windows_iii_reduce S he5 hem hbd hneg'
  exact hno ⟨S, he, hell, hd, hq, hg, hc⟩

/-- Bridge: any check that all genus-13 semigroups satisfy Wilf excludes the
genus-13 tuple. -/
lemma genus13TupleExcluded_of_genus13_wilf
    (h : ∀ T : NS, T.genus = 13 → 0 ≤ T.W) : Genus13TupleExcluded := by
  rintro ⟨T, he, hell, hd, hq, hg, hc⟩
  have hW := T.W_eq_ell_d
  rw [he, hell, hd] at hW
  have hneg : T.W < 0 := by rw [hW]; norm_num
  exact not_lt_of_ge (h T hg) hneg

/-- Variant of `cor:affine-windows` (iii) taking the genus-13 Wilf check as
a hypothesis instead of `Genus13TupleExcluded`. -/
theorem affine_windows_iii_of_genus13_wilf (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4)
    (hwilf : ∀ T : NS, T.genus = 13 → 0 ≤ T.W) : 0 ≤ S.W :=
  affine_windows_iii S he5 hem hbd (genus13TupleExcluded_of_genus13_wilf hwilf)

/-- Weaker form of `Genus13TupleExcluded` that only mentions `e = 5`
(the form proved by the structural window arguments). -/
def Genus13TupleExcludedE5 : Prop :=
  ∀ T : NS, T.embeddingDim = 5 → T.ell = 3 → T.d = 10 → T.q = 2 →
    T.genus = 13 → T.conductor = 16 → False

lemma genus13TupleExcludedE5_of_tuple (h : Genus13TupleExcluded) :
    Genus13TupleExcludedE5 := by
  intro T he hell hd hq hg hc
  exact h ⟨T, he, hell, hd, hq, hg, hc⟩

/-- Variant of `cor:affine-windows` (iii) with the `e = 5`-form exclusion
hypothesis. -/
theorem affine_windows_iii_e5 (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4)
    (hno : Genus13TupleExcludedE5) : 0 ≤ S.W := by
  by_contra hneg
  have hneg' : S.W < 0 := lt_of_not_ge hneg
  obtain ⟨he, hell, hd, hq, hg, hc⟩ :=
    affine_windows_iii_reduce S he5 hem hbd hneg'
  exact hno S he hell hd hq hg hc

/-! ## `cor:affine-windows` (iv): the genus ≤ 17 window -/

/-- The exact exclusion needed in `cor:affine-windows` (iv): no semigroup with
`W < 0` has `(g,c)` in `{(13,16),(14,17),(17,21)}`. -/
def Genus17PairsExcluded : Prop :=
  ¬ ∃ T : NS, T.W < 0 ∧
    ((T.genus = 13 ∧ T.conductor = 16) ∨
     (T.genus = 14 ∧ T.conductor = 17) ∨
     (T.genus = 17 ∧ T.conductor = 21))

/-- The genus ≤ 17 pair exclusion implies the genus-13 tuple exclusion. -/
lemma genus13TupleExcluded_of_pairs (h : Genus17PairsExcluded) :
    Genus13TupleExcluded := by
  rintro ⟨T, he, hell, hd, hq, hg, hc⟩
  have hW := T.W_eq_ell_d
  rw [he, hell, hd] at hW
  refine h ⟨T, ?_, Or.inl ⟨hg, hc⟩⟩
  rw [hW]
  norm_num

/-- **`cor:affine-windows` (iv), analytic reduction**: if `c₀ = 2`, `c₁ = 5`,
`d ≤ 2ℓ + 5` and `W(S) < 0`, then `e = 5` and `(g,c)` is one of
`(13,16)`, `(14,17)`, `(17,21)`. -/
theorem affine_windows_iv_reduce (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5) (hWneg : S.W < 0) :
    S.embeddingDim = 5 ∧
      ((S.genus = 13 ∧ S.conductor = 16) ∨
       (S.genus = 14 ∧ S.conductor = 17) ∨
       (S.genus = 17 ∧ S.conductor = 21)) := by
  have h := affine_threshold S he5 hem 2 5 (by norm_num) (by norm_num) (by linarith)
  obtain ⟨hell3, hW⟩ := h
  have he5eq : S.embeddingDim = 5 := by
    by_contra hne
    have he6 : 6 ≤ S.embeddingDim := by omega
    have he6Z : (6 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he6
    have hell3Z : (3 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast hell3
    have hell0 : (0 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast Nat.zero_le S.ell
    have hcoef : (2 : ℤ) ≤ (S.embeddingDim : ℤ) - 4 := by linarith
    have hprod : (2 : ℤ) * 3 ≤ ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) := by
      have h1 : (2 : ℤ) * 3 ≤ (2 : ℤ) * (S.ell : ℤ) :=
        mul_le_mul_of_nonneg_left hell3Z (by norm_num)
      have h2 : (2 : ℤ) * (S.ell : ℤ) ≤
          ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) :=
        mul_le_mul_of_nonneg_right hcoef hell0
      linarith
    have hW5 : ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) - 5 ≤ S.W := by
      have hrew : ((S.embeddingDim : ℤ) - 2 - 2) * (S.ell : ℤ)
          = ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) := by ring
      rw [hrew] at hW
      exact hW
    linarith
  have hWform : S.W = 3 * (S.ell : ℤ) - (S.d : ℤ) := by
    rw [S.W_eq_ell_d, he5eq]
    ring
  have hdge : 3 * (S.ell : ℤ) + 1 ≤ (S.d : ℤ) := by linarith
  have hell_le4 : S.ell ≤ 4 := by
    have hdle : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5 := hbd
    linarith
  have hell_cases : S.ell = 3 ∨ S.ell = 4 := by omega
  refine ⟨he5eq, ?_⟩
  rcases hell_cases with h3 | h4
  · have hdgeZ : (10 : ℤ) ≤ (S.d : ℤ) := by
      have h := hdge
      rw [h3] at h
      norm_num at h
      exact_mod_cast h
    have hdleZ : (S.d : ℤ) ≤ 11 := by
      have h := hbd
      rw [h3] at h
      norm_num at h
      exact_mod_cast h
    have hd_cases : S.d = 10 ∨ S.d = 11 := by
      omega
    rcases hd_cases with hd10 | hd11
    · left
      constructor
      · rw [S.genus_eq_ell_add_d, h3, hd10]
      · rw [S.conductor_eq_two_ell_add_d, h3, hd10]
    · right; left
      constructor
      · rw [S.genus_eq_ell_add_d, h3, hd11]
      · rw [S.conductor_eq_two_ell_add_d, h3, hd11]
  · have hdgeZ : (13 : ℤ) ≤ (S.d : ℤ) := by
      have h := hdge
      rw [h4] at h
      norm_num at h
      exact_mod_cast h
    have hdleZ : (S.d : ℤ) ≤ 13 := by
      have h := hbd
      rw [h4] at h
      norm_num at h
      exact_mod_cast h
    have hd13 : S.d = 13 := by
      omega
    right; right
    constructor
    · rw [S.genus_eq_ell_add_d, h4, hd13]
    · rw [S.conductor_eq_two_ell_add_d, h4, hd13]

/-- **`cor:affine-windows` (iv)**, conditional on `Genus17PairsExcluded`. -/
theorem affine_windows_iv (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5)
    (hno : Genus17PairsExcluded) : 0 ≤ S.W := by
  by_contra hneg
  have hneg' : S.W < 0 := lt_of_not_ge hneg
  obtain ⟨_, hpairs⟩ := affine_windows_iv_reduce S he5 hem hbd hneg'
  exact hno ⟨S, hneg', hpairs⟩

/-- Bridge: a check that every semigroup of genus ≤ 17 satisfies Wilf excludes
the three genus ≤ 17 pairs. -/
lemma genus17PairsExcluded_of_wilf_le_17
    (h : ∀ T : NS, T.genus ≤ 17 → 0 ≤ T.W) : Genus17PairsExcluded := by
  rintro ⟨T, hWneg, hpairs⟩
  rcases hpairs with ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
  · exact (not_lt_of_ge (h T (by omega))) hWneg
  · exact (not_lt_of_ge (h T (by omega))) hWneg
  · exact (not_lt_of_ge (h T (by omega))) hWneg

/-- Variant of `cor:affine-windows` (iv) taking the genus ≤ 17 Wilf check as
a hypothesis instead of `Genus17PairsExcluded`. -/
theorem affine_windows_iv_of_wilf_le_17 (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5)
    (hwilf : ∀ T : NS, T.genus ≤ 17 → 0 ≤ T.W) : 0 ≤ S.W :=
  affine_windows_iv S he5 hem hbd (genus17PairsExcluded_of_wilf_le_17 hwilf)

/-- Weaker form of `Genus17PairsExcluded` that only mentions `e = 5`
(the form proved by the structural window arguments). -/
def Genus17PairsExcludedE5 : Prop :=
  ∀ T : NS, T.embeddingDim = 5 →
    ((T.genus = 13 ∧ T.conductor = 16) ∨
     (T.genus = 14 ∧ T.conductor = 17) ∨
     (T.genus = 17 ∧ T.conductor = 21)) → False

lemma genus17PairsExcludedE5_of_pairs (h : Genus17PairsExcluded) :
    Genus17PairsExcludedE5 := by
  intro T he hpairs
  have hell : T.ell = T.conductor - T.genus := by
    have hL := T.L_card_add_genus_eq_conductor
    omega
  have hW : T.W = 5 * (T.ell : ℤ) - (T.conductor : ℤ) := by
    unfold NS.W
    rw [he]
    unfold NS.ell
    ring
  rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
  · have h3 : T.ell = 3 := by omega
    have hcZ : (T.conductor : ℤ) = 16 := by exact_mod_cast hc
    refine h ⟨T, ?_, Or.inl ⟨hg, hc⟩⟩
    rw [hW, h3, hcZ]
    norm_num
  · have h3 : T.ell = 3 := by omega
    have hcZ : (T.conductor : ℤ) = 17 := by exact_mod_cast hc
    refine h ⟨T, ?_, Or.inr (Or.inl ⟨hg, hc⟩)⟩
    rw [hW, h3, hcZ]
    norm_num
  · have h4 : T.ell = 4 := by omega
    have hcZ : (T.conductor : ℤ) = 21 := by exact_mod_cast hc
    refine h ⟨T, ?_, Or.inr (Or.inr ⟨hg, hc⟩)⟩
    rw [hW, h4, hcZ]
    norm_num

/-- Variant of `cor:affine-windows` (iv) with the `e = 5`-form exclusion
hypothesis. -/
theorem affine_windows_iv_e5 (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5)
    (hno : Genus17PairsExcludedE5) : 0 ≤ S.W := by
  by_contra hneg
  have hneg' : S.W < 0 := lt_of_not_ge hneg
  obtain ⟨he, hpairs⟩ := affine_windows_iv_reduce S he5 hem hbd hneg'
  exact hno S he hpairs

/-! ## The next case `c₀ = 2`, `c₁ = 6` -/

/-- **`cor:affine-windows` (iv), `c₁ = 6` reduction**: if `c₀ = 2`, `c₁ = 6`,
`d ≤ 2ℓ + 6` and `W(S) < 0`, then `e = 5`, `ℓ ≤ 5`, and `ℓ = 5` forces
`d = 16`, `c = 26`, `g = 21`. -/
theorem affine_windows_c1eq6_reduce (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 6) (hWneg : S.W < 0) :
    S.embeddingDim = 5 ∧ S.ell ≤ 5 ∧
      (S.ell = 5 → S.d = 16 ∧ S.conductor = 26 ∧ S.genus = 21) := by
  have h := affine_threshold S he5 hem 2 6 (by norm_num) (by norm_num) (by linarith)
  obtain ⟨hell3, hW⟩ := h
  have he5eq : S.embeddingDim = 5 := by
    by_contra hne
    have he6 : 6 ≤ S.embeddingDim := by omega
    have he6Z : (6 : ℤ) ≤ (S.embeddingDim : ℤ) := by exact_mod_cast he6
    have hell3Z : (3 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast hell3
    have hell0 : (0 : ℤ) ≤ (S.ell : ℤ) := by exact_mod_cast Nat.zero_le S.ell
    have hcoef : (2 : ℤ) ≤ (S.embeddingDim : ℤ) - 4 := by linarith
    have hprod : (2 : ℤ) * 3 ≤ ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) := by
      have h1 : (2 : ℤ) * 3 ≤ (2 : ℤ) * (S.ell : ℤ) :=
        mul_le_mul_of_nonneg_left hell3Z (by norm_num)
      have h2 : (2 : ℤ) * (S.ell : ℤ) ≤
          ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) :=
        mul_le_mul_of_nonneg_right hcoef hell0
      linarith
    have hW6 : ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) - 6 ≤ S.W := by
      have hrew : ((S.embeddingDim : ℤ) - 2 - 2) * (S.ell : ℤ)
          = ((S.embeddingDim : ℤ) - 4) * (S.ell : ℤ) := by ring
      rw [hrew] at hW
      exact hW
    linarith
  have hWform : S.W = 3 * (S.ell : ℤ) - (S.d : ℤ) := by
    rw [S.W_eq_ell_d, he5eq]
    ring
  have hdge : 3 * (S.ell : ℤ) + 1 ≤ (S.d : ℤ) := by linarith
  have hell_le5 : S.ell ≤ 5 := by
    have hdle : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 6 := hbd
    linarith
  refine ⟨he5eq, hell_le5, ?_⟩
  intro hell5
  have hdgeZ : (16 : ℤ) ≤ (S.d : ℤ) := by
    have h := hdge
    rw [hell5] at h
    norm_num at h
    exact_mod_cast h
  have hdleZ : (S.d : ℤ) ≤ 16 := by
    have h := hbd
    rw [hell5] at h
    norm_num at h
    exact_mod_cast h
  have hd16 : S.d = 16 := by
    omega
  refine ⟨hd16, ?_, ?_⟩
  · rw [S.conductor_eq_two_ell_add_d, hell5, hd16]
  · rw [S.genus_eq_ell_add_d, hell5, hd16]

/-- Arithmetic admissibility of the scalar tuple `(e,ℓ,d,q,g,c) = (5,5,16,3,21,26)`
for `c₀ = 2`, `c₁ = 6`: with candidate multiplicity `m = 10` we have
`q = ⌈26/10⌉ = 3`, the dictionary identities hold, `d ≤ 2ℓ + 6`, and
`W = eℓ - c = -1 < 0`. -/
theorem affine_windows_c1eq6_admissible :
    (5 : ℕ) ≤ 5 ∧ (5 : ℕ) < 10 ∧ (26 + 10 - 1) / 10 = 3 ∧
      (2 * 5 + 16 = 26) ∧ (5 + 16 = 21) ∧
      ((16 : ℤ) ≤ 2 * (5 : ℤ) + 6) ∧
      ((5 : ℤ) * (5 : ℤ) - (26 : ℤ) = -1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- If a semigroup has `(e,ℓ,d,q) = (5,5,16,3)`, its remaining invariants are
`g = 21`, `c = 26`, i.e. the scalar tuple `(5,5,16,3,21,26)` of the `c₁ = 6`
remark. -/
theorem affine_windows_c1eq6_tuple_of_invariants (S : NS)
    (he : S.embeddingDim = 5) (hell : S.ell = 5) (hd : S.d = 16)
    (hq : S.q = 3) :
    S.embeddingDim = 5 ∧ S.ell = 5 ∧ S.d = 16 ∧ S.q = 3 ∧
      S.genus = 21 ∧ S.conductor = 26 := by
  have hg : S.genus = 21 := by
    rw [S.genus_eq_ell_add_d, hell, hd]
  have hc : S.conductor = 26 := by
    rw [S.conductor_eq_two_ell_add_d, hell, hd]
  exact ⟨he, hell, hd, hq, hg, hc⟩


/-! ## Unconditional windows via the structural exclusions of `Paper29Finite` -/

lemma W_eq_embeddingDim_mul_ell_sub_conductor (S : NS) :
    S.W = (S.embeddingDim : ℤ) * (S.ell : ℤ) - (S.conductor : ℤ) := by
  unfold NS.W
  unfold NS.ell
  ring

/-- The genus-13 tuple exclusion, proved from the structural bound
`Paper29Finite.ell3_c16_edim_ge_six`. -/
theorem genus13TupleExcluded_proof : Genus13TupleExcluded := by
  rintro ⟨T, he, hell, hd, hq, hg, hc⟩
  have hL : T.L.card = 3 := by rw [← T.ell_card_eq]; exact hell
  have h6 := NumericalSemigroup.Paper29Finite.ell3_c16_edim_ge_six T hL hc
  omega

/-- The genus ≤ 17 pair exclusion, proved from the structural bounds
`Paper29Finite.ell3_c16_edim_ge_six`, `ell3_c17_edim_ge_six`,
`ell4_c21_edim_ge_six`. -/
theorem genus17PairsExcluded_proof : Genus17PairsExcluded := by
  rintro ⟨T, hWneg, hpairs⟩
  have hell_of : ∀ (g c : ℕ), T.genus = g → T.conductor = c → T.ell = c - g := by
    intro g c hg hc
    have h := T.L_card_add_genus_eq_conductor
    omega
  rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
  · have hell : T.ell = 3 := by
      have := hell_of 13 16 hg hc
      norm_num at this
      omega
    have hL : T.L.card = 3 := by rw [← T.ell_card_eq]; exact hell
    have h6 := NumericalSemigroup.Paper29Finite.ell3_c16_edim_ge_six T hL hc
    have hW := T.W_eq_embeddingDim_mul_ell_sub_conductor
    have hcZ : (T.conductor : ℤ) = 16 := by exact_mod_cast hc
    rw [hell, hcZ] at hW
    have hW' : T.W = 3 * (T.embeddingDim : ℤ) - 16 := by rw [hW]; ring
    have hlt : (T.embeddingDim : ℤ) < 6 := by linarith [hW', hWneg]
    omega
  · have hell : T.ell = 3 := by
      have := hell_of 14 17 hg hc
      norm_num at this
      omega
    have hL : T.L.card = 3 := by rw [← T.ell_card_eq]; exact hell
    have h6 := NumericalSemigroup.Paper29Finite.ell3_c17_edim_ge_six T hL hc
    have hW := T.W_eq_embeddingDim_mul_ell_sub_conductor
    have hcZ : (T.conductor : ℤ) = 17 := by exact_mod_cast hc
    rw [hell, hcZ] at hW
    have hW' : T.W = 3 * (T.embeddingDim : ℤ) - 17 := by rw [hW]; ring
    have hlt : (T.embeddingDim : ℤ) < 6 := by linarith [hW', hWneg]
    omega
  · have hell : T.ell = 4 := by
      have := hell_of 17 21 hg hc
      norm_num at this
      omega
    have hL : T.L.card = 4 := by rw [← T.ell_card_eq]; exact hell
    have h6 := NumericalSemigroup.Paper29Finite.ell4_c21_edim_ge_six T hL hc
    have hW := T.W_eq_embeddingDim_mul_ell_sub_conductor
    have hcZ : (T.conductor : ℤ) = 21 := by exact_mod_cast hc
    rw [hell, hcZ] at hW
    have hW' : T.W = 4 * (T.embeddingDim : ℤ) - 21 := by rw [hW]; ring
    have hlt : (T.embeddingDim : ℤ) < 6 := by linarith [hW', hWneg]
    omega

/-- Unconditional form of `cor:affine-windows` (iii). -/
theorem affine_windows_iii_unconditional (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4) : 0 ≤ S.W :=
  affine_windows_iii S he5 hem hbd genus13TupleExcluded_proof

/-- Unconditional form of `cor:affine-windows` (iv). -/
theorem affine_windows_iv_unconditional (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5) : 0 ≤ S.W :=
  affine_windows_iv S he5 hem hbd genus17PairsExcluded_proof

end NS
end NumericalSemigroup
