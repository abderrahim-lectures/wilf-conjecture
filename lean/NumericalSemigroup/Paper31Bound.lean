import NumericalSemigroup.Paper31Core

/-!
# Paper 31 Section 3: the universal counting bound

This module proves the four Section 3 statements of
`papers/wilf-universal-genus.tex`:

* `thm:universal-counting`  -> `thm_universal_counting`
* `cor:series-form`         -> `cor_series_form`
* `lem:source-middle-comparison` -> `lem_source_middle_comparison`
* `prop:boundary-cases`     -> `prop_boundary_cases`

All arguments are proved from `NumericalSemigroup.NS` (`Basic.lean`) with no
recalled source input as an axiom.
-/

namespace NumericalSemigroup
namespace Paper31

/-! ## Auxiliary finite-set argument for `thm:universal-counting` -/

lemma mem_union_gaps_primitives_of_Icc {S : NS} {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * S.mult - 1) :
    x ∈ S.gapsFinset ∪ S.primitives := by
  rw [Finset.mem_union]
  by_cases hmem : x ∈ S
  · right
    rw [S.mem_primitives]
    refine ⟨hmem, by omega, ?_⟩
    intro y z hy hz hypos hzpos hxyz
    have h1 : S.mult ≤ y := S.mult_le hy hypos
    have h2 : S.mult ≤ z := S.mult_le hz hzpos
    omega
  · left
    exact (S.mem_gapsFinset).2 hmem

lemma Icc_subset_union_gaps_primitives (S : NS) :
    Finset.Icc 1 (2 * S.mult - 1) ⊆ S.gapsFinset ∪ S.primitives := by
  intro x hx
  rw [Finset.mem_Icc] at hx
  exact mem_union_gaps_primitives_of_Icc hx.1 hx.2

lemma disjoint_gaps_primitives (S : NS) : Disjoint S.gapsFinset S.primitives := by
  rw [Finset.disjoint_left]
  intro x hxg hxp
  exact (S.mem_gapsFinset).1 hxg ((S.mem_primitives).1 hxp).1

lemma card_union_gaps_primitives (S : NS) :
    (S.gapsFinset ∪ S.primitives).card = S.genus + S.embeddingDim := by
  rw [Finset.card_union_of_disjoint (disjoint_gaps_primitives S)]
  rfl

lemma card_Icc_two_mul_sub_one (S : NS) (hm : 2 ≤ S.mult) :
    (Finset.Icc 1 (2 * S.mult - 1)).card = 2 * S.mult - 1 := by
  rw [Nat.card_Icc]
  omega

/-- The counting inequality `e + g ≥ 2m - 1`. -/
theorem universal_counting_ineq (S : NS) :
    S.embeddingDim + S.genus ≥ 2 * S.mult - 1 := by
  have hm2 := two_le_mult S
  have hsub := Finset.card_le_card (Icc_subset_union_gaps_primitives S)
  rw [card_Icc_two_mul_sub_one S hm2, card_union_gaps_primitives S] at hsub
  omega

/-- Equality criterion: `e + g = 2m - 1` iff `F ≤ 2m - 1` and every primitive
element is at most `2m - 1`. -/
theorem universal_counting_equality_iff (S : NS) :
    S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
      S.frob ≤ 2 * S.mult - 1 ∧
        ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1 := by
  have hm2 := two_le_mult S
  let I : Finset ℕ := Finset.Icc 1 (2 * S.mult - 1)
  let U : Finset ℕ := S.gapsFinset ∪ S.primitives
  have hIU : I ⊆ U := Icc_subset_union_gaps_primitives S
  have hcardI : I.card = 2 * S.mult - 1 := card_Icc_two_mul_sub_one S hm2
  have hcardU : U.card = S.genus + S.embeddingDim := card_union_gaps_primitives S
  constructor
  · intro heq
    have hcard_eq : U.card ≤ I.card := by omega
    have hUI : U ⊆ I := by
      have hEq : I = U := Finset.eq_of_subset_of_card_le hIU hcard_eq
      rw [hEq]
    constructor
    · have hFmem : S.frob ∈ U := by
        change S.frob ∈ S.gapsFinset ∪ S.primitives
        rw [Finset.mem_union]
        left
        exact (S.mem_gapsFinset).2 S.frob_not_mem
      have hFI : S.frob ∈ I := hUI hFmem
      rw [Finset.mem_Icc] at hFI
      exact hFI.2
    · intro x hx
      have hxU : x ∈ U := by
        change x ∈ S.gapsFinset ∪ S.primitives
        rw [Finset.mem_union]
        right; exact hx
      have hxI : x ∈ I := hUI hxU
      rw [Finset.mem_Icc] at hxI
      exact hxI.2
  · rintro ⟨hF, hprim⟩
    have hUI : U ⊆ I := by
      intro x hxU
      rw [Finset.mem_Icc]
      rw [Finset.mem_union] at hxU
      rcases hxU with hxg | hxp
      · constructor
        · have hxne : x ≠ 0 := by
            intro h0
            have : x ∈ S := by rw [h0]; exact S.zero_mem
            exact (S.mem_gapsFinset).1 hxg this
          omega
        · have hxle : x ≤ S.frob := S.le_frob ((S.mem_gapsFinset).1 hxg)
          omega
      · have hpx := (S.mem_primitives).1 hxp
        have hxpos : 0 < x := hpx.2.1
        constructor
        · omega
        · have := hprim x hxp
          omega
    have hEq : U = I := Finset.Subset.antisymm hUI hIU
    have hcard : U.card = I.card := by rw [hEq]
    omega

/-- `thm:universal-counting`: the universal counting bound and its equality
criterion. -/
theorem thm_universal_counting (S : NS) (hm : 2 ≤ S.mult) :
    S.embeddingDim + S.genus ≥ 2 * S.mult - 1 ∧
    S.genus ≥ 2 * S.mult - S.embeddingDim - 1 ∧
    (S.embeddingDim + S.genus = 2 * S.mult - 1 ↔
      S.frob ≤ 2 * S.mult - 1 ∧
        ∀ x ∈ S.primitives, x ≤ 2 * S.mult - 1) := by
  refine ⟨universal_counting_ineq S, ?_, universal_counting_equality_iff S⟩
  have he := embeddingDim_le_mult S
  have hineq := universal_counting_ineq S
  omega

/-! ## `cor:series-form` -/

/-- `cor:series-form`: series form of the slack and the integer upper bound on
`ℓ`; for `q ≥ 3` the integer slack is at least `1`. -/
theorem cor_series_form (S : NS) :
    (S.genus : ℤ) - ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) =
        ((S.q : ℤ) - 2) * (S.mult : ℤ) + (S.embeddingDim : ℤ) + 1 -
          (S.rho : ℤ) - (S.L.card : ℤ) ∧
    (S.L.card : ℤ) ≤
        ((S.q : ℤ) - 2) * (S.mult : ℤ) + (S.embeddingDim : ℤ) + 1 -
          (S.rho : ℤ) ∧
    (3 ≤ S.q →
      (1 : ℤ) ≤ (S.genus : ℤ) -
        ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ)) := by
  have hm2 := two_le_mult S
  have he := embeddingDim_le_mult S
  have hgl := genus_add_ell S
  have hc := S.conductor_add_rho
  have hglZ : (S.genus : ℤ) + (S.L.card : ℤ) = (S.conductor : ℤ) := by
    exact_mod_cast hgl
  have hcZ : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast hc
  have hgen : (S.genus : ℤ) = (S.conductor : ℤ) - (S.L.card : ℤ) := by omega
  have hcZ' : (S.conductor : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by omega
  have hXnat : ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) =
      2 * (S.mult : ℤ) - (S.embeddingDim : ℤ) - 1 := by
    have he2m : S.embeddingDim ≤ 2 * S.mult := by omega
    have hpos : 1 ≤ 2 * S.mult - S.embeddingDim := by omega
    have h1 : ((2 * S.mult - S.embeddingDim : ℕ) : ℤ) =
        2 * (S.mult : ℤ) - (S.embeddingDim : ℤ) :=
      Int.natCast_sub he2m
    have h2 : ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) =
        ((2 * S.mult - S.embeddingDim : ℕ) : ℤ) - 1 :=
      Int.natCast_sub hpos
    rw [h2, h1]
  have hident : (S.genus : ℤ) -
        ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) =
      ((S.q : ℤ) - 2) * (S.mult : ℤ) + (S.embeddingDim : ℤ) + 1 -
        (S.rho : ℤ) - (S.L.card : ℤ) := by
    rw [hgen, hcZ', hXnat]
    ring
  have hineq : ((2 * S.mult - 1 : ℕ) : ℤ) ≤
      (S.embeddingDim : ℤ) + (S.genus : ℤ) := by
    exact_mod_cast universal_counting_ineq S
  have h2m1 : ((2 * S.mult - 1 : ℕ) : ℤ) =
      2 * (S.mult : ℤ) - 1 :=
    Int.natCast_sub (by omega : 1 ≤ 2 * S.mult)
  have hnonneg : (0 : ℤ) ≤ (S.genus : ℤ) -
      ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) := by
    rw [hXnat]
    omega
  refine ⟨hident, ?_, ?_⟩
  · omega
  · intro hq3
    by_contra hlt
    have hg_eqZ : (S.genus : ℤ) =
        ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℤ) := by omega
    have hg_eq : S.genus = 2 * S.mult - S.embeddingDim - 1 := by
      exact_mod_cast hg_eqZ
    have heq : S.embeddingDim + S.genus = 2 * S.mult - 1 := by omega
    have hcrit := (universal_counting_equality_iff S).1 heq
    have hFbig : 2 * S.mult - 1 < S.frob := by
      have hrho := rho_le_mult_sub_two S
      have hc := S.conductor_add_rho
      have hqm : 3 * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult hq3
      have hcge : 2 * S.mult + 2 ≤ S.conductor := by omega
      have hfc : S.conductor = S.frob + 1 := rfl
      omega
    omega

/-! ## `lem:source-middle-comparison` -/

private lemma sign_analysis_q (ee mm : ℕ) (he2 : 2 ≤ ee) (hem : ee ≤ mm) :
    (0 ≤ ((ee : ℚ) - 2) * ((mm : ℚ) - ee - 1) ↔ ee = 2 ∨ mm > ee) ∧
    (((ee : ℚ) - 2) * ((mm : ℚ) - ee - 1) = 0 ↔ ee = 2 ∨ mm = ee + 1) ∧
    (((ee : ℚ) - 2) * ((mm : ℚ) - ee - 1) < 0 ↔ mm = ee ∧ 3 ≤ ee) := by
  have hA : (0 : ℚ) ≤ (ee : ℚ) - 2 := by
    have : (2 : ℚ) ≤ (ee : ℚ) := by exact_mod_cast he2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hprod
      by_cases h2 : ee = 2
      · exact Or.inl h2
      · right
        have hApos : (0 : ℚ) < (ee : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (ee : ℚ) := by
            exact_mod_cast (show 3 ≤ ee by omega)
          linarith
        have hB : 0 ≤ (mm : ℚ) - (ee : ℚ) - 1 := by
          by_contra hnot
          have hneg : (mm : ℚ) - (ee : ℚ) - 1 < 0 := lt_of_not_ge hnot
          have := mul_neg_of_pos_of_neg hApos hneg
          linarith
        have hcast : (ee : ℚ) < (mm : ℚ) := by linarith
        exact_mod_cast hcast
    · rintro (h | h)
      · subst h
        norm_num
      · have hB : 0 ≤ (mm : ℚ) - (ee : ℚ) - 1 := by
          have : (ee : ℚ) + 1 ≤ (mm : ℚ) := by exact_mod_cast h
          linarith
        exact mul_nonneg hA hB
  · constructor
    · intro hprod
      by_cases h2 : ee = 2
      · exact Or.inl h2
      · right
        have hApos : (0 : ℚ) < (ee : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (ee : ℚ) := by
            exact_mod_cast (show 3 ≤ ee by omega)
          linarith
        have hB0 : (mm : ℚ) - (ee : ℚ) - 1 = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · have := mul_neg_of_pos_of_neg hApos hneg
            linarith
          · have := mul_pos hApos hpos
            linarith
        have hcast : (mm : ℚ) = (ee : ℚ) + 1 := by linarith
        have hcast' : (mm : ℚ) = ((ee + 1 : ℕ) : ℚ) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact hcast
        exact_mod_cast hcast'
    · rintro (h | h)
      · subst h
        norm_num
      · have hB0 : (mm : ℚ) - (ee : ℚ) - 1 = 0 := by
          have : (mm : ℚ) = (ee : ℚ) + 1 := by exact_mod_cast h
          linarith
        rw [hB0, mul_zero]
  · constructor
    · intro hprod
      have hApos : (0 : ℚ) < (ee : ℚ) - 2 := by
        by_contra hnot
        have hAle : (ee : ℚ) - 2 ≤ 0 := le_of_not_gt hnot
        have hA0 : (ee : ℚ) - 2 = 0 := le_antisymm hAle hA
        rw [hA0, zero_mul] at hprod
        linarith
      have hBneg : (mm : ℚ) - (ee : ℚ) - 1 < 0 := by
        by_contra hnot
        have hBnn : 0 ≤ (mm : ℚ) - (ee : ℚ) - 1 := le_of_not_gt hnot
        have := mul_nonneg (le_of_lt hApos) hBnn
        linarith
      have hltq : (mm : ℚ) < ((ee + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hltn : mm < ee + 1 := by exact_mod_cast hltq
      have hme : mm = ee := by omega
      have hgtq : (2 : ℚ) < (ee : ℚ) := by linarith
      have hgtn : 2 < ee := by exact_mod_cast hgtq
      exact ⟨hme, by omega⟩
    · rintro ⟨hme, h3⟩
      have hApos : (0 : ℚ) < (ee : ℚ) - 2 := by
        have : (3 : ℚ) ≤ (ee : ℚ) := by exact_mod_cast h3
        linarith
      have hBneg : (mm : ℚ) - (ee : ℚ) - 1 < 0 := by
        have hmq : (mm : ℚ) = (ee : ℚ) := by exact_mod_cast hme
        linarith
      exact mul_neg_of_pos_of_neg hApos hBneg

private lemma nonneg_mul_iff_pos {a b : ℚ} (hb : 0 < b) :
    0 ≤ a * b ↔ 0 ≤ a := by
  constructor
  · intro h
    by_contra hnot
    have ha : a < 0 := lt_of_not_ge hnot
    have := mul_neg_of_neg_of_pos ha hb
    linarith
  · intro h
    exact mul_nonneg h (le_of_lt hb)

private lemma eq_zero_mul_iff_pos {a b : ℚ} (hb : 0 < b) :
    a * b = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hb)
  · intro h
    rw [h, zero_mul]

private lemma neg_mul_iff_pos {a b : ℚ} (hb : 0 < b) :
    a * b < 0 ↔ a < 0 := by
  constructor
  · intro h
    by_contra hnot
    have ha : 0 ≤ a := le_of_not_gt hnot
    have := mul_nonneg ha (le_of_lt hb)
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos h hb

/-- `lem:source-middle-comparison`: for `F > m ≥ 2`, the embedding dimension is
at most `m`, the source difference equals `(e-2)(m-e-1)/(e-1)`, and the
comparison/equality/failure trichotomy holds. -/
theorem lem_source_middle_comparison (S : NS) (_hF : S.frob > S.mult)
    (hm : 2 ≤ S.mult) :
    S.embeddingDim ≤ S.mult ∧
    (((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) -
        (1 + ((S.mult : ℚ) - 2) * (S.embeddingDim : ℚ) /
          ((S.embeddingDim : ℚ) - 1))) =
      (((S.embeddingDim : ℚ) - 2) *
          ((S.mult : ℚ) - (S.embeddingDim : ℚ) - 1)) /
        ((S.embeddingDim : ℚ) - 1) ∧
    ((1 + ((S.mult : ℚ) - 2) * (S.embeddingDim : ℚ) /
          ((S.embeddingDim : ℚ) - 1)) ≤
        ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) ↔
      S.embeddingDim = 2 ∨ S.mult > S.embeddingDim) ∧
    ((1 + ((S.mult : ℚ) - 2) * (S.embeddingDim : ℚ) /
          ((S.embeddingDim : ℚ) - 1)) =
        ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) ↔
      S.embeddingDim = 2 ∨ S.mult = S.embeddingDim + 1) ∧
    (((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) <
        1 + ((S.mult : ℚ) - 2) * (S.embeddingDim : ℚ) /
          ((S.embeddingDim : ℚ) - 1) ↔
      S.mult = S.embeddingDim ∧ 3 ≤ S.embeddingDim) := by
  have he2 := two_le_embeddingDim S
  have hem := embeddingDim_le_mult S
  have hden_pos : (0 : ℚ) < (S.embeddingDim : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (S.embeddingDim : ℚ) := by exact_mod_cast he2
    linarith
  have hden_ne : (S.embeddingDim : ℚ) - 1 ≠ 0 := ne_of_gt hden_pos
  have hXcast : ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) =
      2 * (S.mult : ℚ) - (S.embeddingDim : ℚ) - 1 := by
    have h1n : S.embeddingDim ≤ 2 * S.mult := by
      have hm2 := two_le_mult S
      omega
    have hpos : 1 ≤ 2 * S.mult - S.embeddingDim := by omega
    have h1 : ((2 * S.mult - S.embeddingDim : ℕ) : ℚ) =
        2 * (S.mult : ℚ) - (S.embeddingDim : ℚ) := by
      rw [Nat.cast_sub h1n]
      push_cast
      ring
    have h2 : ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) =
        ((2 * S.mult - S.embeddingDim : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub hpos]
      norm_num
    rw [h2, h1]
  let RHS : ℚ := 1 + ((S.mult : ℚ) - 2) * (S.embeddingDim : ℚ) /
      ((S.embeddingDim : ℚ) - 1)
  let N : ℚ := ((S.embeddingDim : ℚ) - 2) *
      ((S.mult : ℚ) - (S.embeddingDim : ℚ) - 1)
  have hident : ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) - RHS =
      N / ((S.embeddingDim : ℚ) - 1) := by
    dsimp [RHS, N]
    rw [hXcast]
    field_simp [hden_ne]
    ring
  have hcross : (((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) - RHS) *
      ((S.embeddingDim : ℚ) - 1) = N := by
    rw [hident]
    field_simp [hden_ne]
  have hs := sign_analysis_q S.embeddingDim S.mult he2 hem
  refine ⟨hem, hident, ?_, ?_, ?_⟩
  · change RHS ≤ ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) ↔ _
    rw [← sub_nonneg (a := ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ))]
    rw [← nonneg_mul_iff_pos hden_pos]
    rw [hcross]
    exact hs.1
  · change RHS = ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) ↔ _
    have hsub : (RHS = ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ)) ↔
        (((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) - RHS = 0) := by
      constructor <;> intro h <;> linarith
    rw [hsub]
    rw [← eq_zero_mul_iff_pos hden_pos]
    rw [hcross]
    exact hs.2.1
  · change ((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) < RHS ↔ _
    have hsub : (((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) < RHS) ↔
        (((2 * S.mult - S.embeddingDim - 1 : ℕ) : ℚ) - RHS < 0) := by
      constructor <;> intro h <;> linarith
    rw [hsub]
    rw [← neg_mul_iff_pos hden_pos]
    rw [hcross]
    exact hs.2.2

/-! ## `prop:boundary-cases` -/

/-- `prop:boundary-cases`: if `F < m`, `S` attains equality in
`thm:universal-counting`; no numerical semigroup has `F = m`. -/
theorem prop_boundary_cases (S : NS) :
    (S.frob < S.mult → S.embeddingDim + S.genus = 2 * S.mult - 1) ∧
    S.frob ≠ S.mult := by
  refine ⟨?_, no_frob_eq_mult S⟩
  intro hF
  exact (equality_of_frob_lt_mult S hF).1

/-- The fractional-bound part of the proof of `prop:boundary-cases`: in the
ordinary case `F < m` the source fractional inequality holds with equality
only at `m = 2` and fails for `m ≥ 3`. -/
theorem prop_boundary_cases_fractional (S : NS) (hF : S.frob < S.mult) :
    (S.mult = 2 ∧
      ((S.genus : ℤ) - 1) * ((S.embeddingDim : ℤ) - 1) =
        ((S.mult : ℤ) - 2) * (S.embeddingDim : ℤ)) ∨
    (3 ≤ S.mult ∧
      ¬ (((S.genus : ℤ) - 1) * ((S.embeddingDim : ℤ) - 1) ≥
        ((S.mult : ℤ) - 2) * (S.embeddingDim : ℤ))) :=
  fractional_bound_boundary_case S hF

end Paper31
end NumericalSemigroup
