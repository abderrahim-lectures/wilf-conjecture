import NumericalSemigroup.GeneralQ4Assembly
import NumericalSemigroup.Paper6Corrected
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.ConcentratedAudit

/-!
# Paper 14 (`wilf-general-q4`, v2): core statements, recalled labels, corollary

This module formalizes the core statements of Paper 14,
*The depth-four bound for every profile: a proof of Eliahou--Fromentin
Conjecture 4.2* (`papers/wilf-general-q4.tex`):

* `thm:q4all` (`thm_q4all`, `thm_q4all_n`, `thm_q4all_tauCeti`): the
  all-profile depth-four bound `W₀(S) ≥ -C(|P ∩ L|, 3)`, wrapped from the
  unconditional project theorem `GeneralQ4Assembly.generalQ4_W0_NS` and its
  TauCeti-base companion `GeneralQ4Assembly.generalQ4_tauCeti`.
* recalled `prop:45` (`prop_45`, with its depth-four specialization
  `prop_45_q4`, equations (eq:prop45q4)).
* recalled `thm:correctedconc` (`thm_correctedconc`), wrapped from
  `Paper6Corrected.thm_corrected` (Paper 6, Theorem 3.1).
* `cor:concq4` (`cor_concq4`, `cor_concq4_profile`): the concentrated
  depth-four corollary, proved from `thm_correctedconc` and the exact
  identity `B₄(k) = -C(k,3)` (`Bq_four`).
* recalled `conj:42` stated as a `Prop` definition (`conj42`, with its
  `Pleft` variant and their equivalence; it is a conjecture statement, not
  introduced as a theorem of its own).
* `rem:cases` stated as `rem_cases_exhaustive`.

All declarations are proved from the existing project theorems with standard
axioms only; no `sorry`, `admit`, `native_decide`, or new axiom appears.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper14

noncomputable section

/-! ## The left primitive set `P ∩ L` -/

/-- `Pleft` is exactly the set `P ∩ L` of primitive elements below the
conductor: an element below the conductor is automatically in `L = S ∩ [0,c)`
when it belongs to `S`. -/
lemma Pleft_eq_primitives_inter_L (S : NS) :
    S.Pleft = S.primitives ∩ S.L := by
  classical
  ext x
  rw [NS.mem_Pleft, Finset.mem_inter, NS.mem_L]
  constructor
  · rintro ⟨hxP, hxlt⟩
    have hxS := ((S.mem_primitives).1 hxP).1
    exact ⟨hxP, hxS, hxlt⟩
  · rintro ⟨hxP, -, hxlt⟩
    exact ⟨hxP, hxlt⟩

/-- The paper's `n = |P ∩ L|`, expressed as the cardinality of the
intersection of the primitive set with `L`. -/
noncomputable def nLeft (S : NS) : ℕ := (S.primitives ∩ S.L).card

lemma nLeft_eq_Pleft_card (S : NS) : nLeft S = S.Pleft.card := by
  unfold nLeft
  rw [Pleft_eq_primitives_inter_L S]

/-! ## `thm:q4all` (all-profile depth-four theorem) -/

/-- **Paper 14, `thm:q4all`** (all profiles, `q = 4`): for every numerical
semigroup `S` of depth four, `W₀(S) ≥ -C(n,3)` with `n = |P ∩ L|`.
Wrapped from the unconditional project theorem
`GeneralQ4Assembly.generalQ4_W0_NS`. -/
theorem thm_q4all (S : NS) (hq : S.q = 4) :
    -((Nat.choose (nLeft S) 3 : ℕ) : ℤ) ≤ S.W0 := by
  rw [nLeft_eq_Pleft_card S]
  exact GeneralQ4Assembly.generalQ4_W0_NS S hq

/-- `thm:q4all` in the paper's intersection-cardinality form, with
`n = |P ∩ L|`. -/
theorem thm_q4all_inter (S : NS) (hq : S.q = 4) :
    -((Nat.choose (S.primitives ∩ S.L).card 3 : ℕ) : ℤ) ≤ S.W0 := by
  simpa [nLeft] using thm_q4all S hq

/-- `thm:q4all` in the equivalent non-strict form `W₀(S) + C(n,3) ≥ 0`. -/
theorem thm_q4all_add (S : NS) (hq : S.q = 4) :
    (0 : ℤ) ≤ S.W0 + ((Nat.choose (nLeft S) 3 : ℕ) : ℤ) := by
  linarith [thm_q4all S hq]

/-- `thm:q4all` on the axioms-first TauCeti base (`AddSubmonoid ℕ`),
wrapped from `GeneralQ4Assembly.generalQ4_tauCeti`. -/
theorem thm_q4all_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 4) :
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S :=
  GeneralQ4Assembly.generalQ4_tauCeti S hS hq

/-- `thm:q4all` on the TauCeti base with the paper's `n = |P ∩ L|` notation
(`TauCetiPath.nLeft`). -/
theorem thm_q4all_tauCeti_nLeft (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : TauCetiPath.q S = 4) :
    -(((TauCetiPath.nLeft S).choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S := by
  simpa [TauCetiPath.nLeft] using thm_q4all_tauCeti S hS hq

/-- TauCeti-base presentation of recalled `conj:42`, stated as a `Prop`
definition on Mathlib's `AddSubmonoid ℕ` with TauCeti's numerical-semigroup
API. -/
def conj42_tauCeti : Prop :=
  ∀ (S : AddSubmonoid ℕ), S.IsNumericalSemigroup → TauCetiPath.q S = 4 →
    -(((TauCetiPath.Pleft S).card.choose 3 : ℕ) : ℤ) ≤ TauCetiPath.W0 S

/-! ## Recalled `prop:45` (Eliahou 2018, Proposition 4.5) -/

/-- **Recalled `prop:45`** (Eliahou 2018, Proposition 4.5): for depth `q ≥ 2`,
`d_q = ∑_{i=0}^q α_i` and `|L(S)| = ∑_{i=0}^{q-1} (q - i) α_i`.
Wrapped from `Paper7.prop_45` (which itself follows the existing
`N2Assembly` identities); it is recalled, not own work. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i :=
  Paper7.prop_45 S hq

/-- Depth-four specialization `(eq:prop45q4)` of `prop:45`:
`d₄ = 1 + α₁ + α₂ + α₃ + α₄` and `|L| = 4 + 3α₁ + 2α₂ + α₃`. -/
theorem prop_45_q4 (S : NS) (hq : S.q = 4) :
    S.dq = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 ∧
    S.L.card = 4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
  have h := prop_45 S (by omega)
  have ha0 : S.alpha 0 = 1 := GeneralQ4Reductions.alpha_zero_ns S (by omega)
  constructor
  · have h1 := h.1
    rw [hq] at h1
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add] at h1
    rw [ha0] at h1
    omega
  · have h2 := h.2
    rw [hq] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
    norm_num at h2
    rw [ha0] at h2
    omega

/-! ## Recalled `thm:correctedconc` (Paper 6, Theorem 3.1) -/

/-- **Recalled `thm:correctedconc`** (Paper 6, `wilf-corrected-concentrated-bound`,
Theorem 3.1): for every concentrated numerical semigroup `S` of depth
`q ≥ 4` with `n = |P ∩ L| ≥ 1`,
`W₀(S) - ρ(S) ≥ B_q(n) ≥ C_q(n) = n² - C(n+q-1, q-1)`.
Wrapped from `Paper6Corrected.thm_corrected`; recalled, not own work. -/
theorem thm_correctedconc (S : NS) (hq : 4 ≤ S.q)
    (hconc : Paper6Corrected.IsConcentrated S) (hn : 1 ≤ S.Pleft.card) :
    S.W0 - (S.rho : ℤ) ≥ Paper6Corrected.Bq S.q S.Pleft.card ∧
      Paper6Corrected.Bq S.q S.Pleft.card ≥
        Paper6Corrected.Cq S.q S.Pleft.card :=
  Paper6Corrected.thm_corrected S hq hconc hn

/-! ## Exact values of the four summands of `B₄` and `Bq_four` -/

/-- The four summands `(4-k)(n² - C(n+k-1,k))` of `B₄(n)` at `k = 1`:
`3(n² - n)`. -/
lemma bTerm_four_one (n : ℕ) :
    Paper6Corrected.bTerm 4 n 1 = 3 * ((n : ℤ)^2 - (n : ℤ)) := by
  -- Check the exact identity after casting to `ℚ`.
  apply Int.cast_injective (α := ℚ)
  unfold Paper6Corrected.bTerm
  rw [show 4 - 1 = 3 by norm_num]
  push_cast
  rw [Nat.choose_one_right]

/-- The summand of `B₄(n)` at `k = 2`: `n(n-1)`. -/
lemma bTerm_four_two (n : ℕ) :
    Paper6Corrected.bTerm 4 n 2 = (n : ℤ) * ((n : ℤ) - 1) := by
  apply Int.cast_injective (α := ℚ)
  unfold Paper6Corrected.bTerm
  rw [show 4 - 2 = 2 by norm_num]
  push_cast
  rw [ConcentratedAudit.cast_choose_two]
  push_cast
  ring

/-- The summand of `B₄(n)` at `k = 3`: `n² - C(n+2,3) = -C(n,3)`. -/
lemma bTerm_four_three (n : ℕ) :
    Paper6Corrected.bTerm 4 n 3 = -((Nat.choose n 3 : ℕ) : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  unfold Paper6Corrected.bTerm
  rw [show 4 - 3 = 1 by norm_num]
  push_cast
  rw [ConcentratedAudit.cast_choose_three,
    ConcentratedAudit.cast_choose_three]
  push_cast
  ring

/-- The summand of `B₄(n)` at `k = 4`: `0`. -/
lemma bTerm_four_four (n : ℕ) : Paper6Corrected.bTerm 4 n 4 = 0 := by
  unfold Paper6Corrected.bTerm
  simp

/-- `n² - n ≥ 0` over the integers. -/
lemma nat_sq_sub_self_nonneg (m : ℕ) : (0 : ℤ) ≤ (m : ℤ)^2 - (m : ℤ) := by
  by_cases hm : m = 0
  · subst m
    simp
  · have hm1 : (1 : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    nlinarith [sq_nonneg ((m : ℤ) - 1)]

/-- **Theorem B4 evaluation** (`B₄(k) = -C(k,3)` for all `k ≥ 0`): the
minimum over the four summands is attained at `j = 3`. -/
theorem Bq_four (n : ℕ) :
    Paper6Corrected.Bq 4 n = -((Nat.choose n 3 : ℕ) : ℤ) := by
  apply le_antisymm
  · -- Upper bound: the summand at `j = 3` is `-C(n,3)`.
    have h := Paper6Corrected.Bq_le_bTerm (q := 4) (n := n) (k := 3)
      (by norm_num) (by norm_num) (by norm_num)
    rw [bTerm_four_three] at h
    exact h
  · -- Lower bound: every summand is at least `-C(n,3)`.
    obtain ⟨k, hk, hval⟩ :=
      Paper6Corrected.exists_bTerm_eq_Bq (q := 4) (n := n) (by norm_num)
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk4⟩ := hk
    rw [← hval]
    interval_cases k
    · rw [bTerm_four_one]
      have hc : (0 : ℤ) ≤ (Nat.choose n 3 : ℤ) := by positivity
      have hq : (0 : ℤ) ≤ 3 * ((n : ℤ)^2 - (n : ℤ)) := by
        have := nat_sq_sub_self_nonneg n
        positivity
      linarith
    · rw [bTerm_four_two]
      have hc : (0 : ℤ) ≤ (Nat.choose n 3 : ℤ) := by positivity
      have hq : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
        have := nat_sq_sub_self_nonneg n
        nlinarith
      linarith
    · rw [bTerm_four_three]
    · rw [bTerm_four_four]
      have hc : (0 : ℤ) ≤ (Nat.choose n 3 : ℤ) := by positivity
      linarith

/-! ## `cor:concq4` (concentrated depth-four corollary) -/

/-- At depth four, the multiplicity element belongs to `Pleft`, so the left
primitive set is nonempty. -/
lemma one_le_Pleft_card_q4 (S : NS) (hq : S.q = 4) : 1 ≤ S.Pleft.card := by
  have hmprim : S.IsPrimitive S.mult := by
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos hsum
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  have hmlt : S.mult < S.conductor := by
    have hc := S.conductor_eq_q_mul_sub_rho
    rw [hq] at hc
    have hr := S.rho_lt_mult
    omega
  have hmem : S.mult ∈ S.Pleft :=
    (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hmprim, hmlt⟩
  exact Finset.card_pos.mpr ⟨S.mult, hmem⟩

/-- **Paper 14, `cor:concq4`** in concentrated-profile form: for every
depth-four numerical semigroup with concentrated profile, `W₀(S) ≥ -C(k,3)`
with `k = |P ∩ L|`. Proved from the recalled `thm:correctedconc` (`q = 4`)
and `Bq_four`, exactly as in the paper: `ρ ≥ 0` and `B₄(k) = -C(k,3)`. -/
theorem cor_concq4 (S : NS) (hq : S.q = 4)
    (hconc : Paper6Corrected.IsConcentrated S) :
    -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) ≤ S.W0 := by
  have hn : 1 ≤ S.Pleft.card := one_le_Pleft_card_q4 S hq
  have h := thm_correctedconc S (by omega) hconc hn
  rw [hq] at h
  have hB := Bq_four S.Pleft.card
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  -- `W₀ = (W₀ - ρ) + ρ ≥ B₄(k) + 0 = -C(k,3)`.
  linarith [h.1, hB]

/-- **Paper 14, `cor:concq4`** in the paper's profile formulation: a
depth-four numerical semigroup with profile `(k, 0, 0)` satisfies
`W₀(S) ≥ -C(k,3)`. -/
theorem cor_concq4_profile (S : NS) (hq : S.q = 4) (k : ℕ)
    (hp1 : S.p 1 = k) (hp2 : S.p 2 = 0) (hp3 : S.p 3 = 0) :
    -((Nat.choose k 3 : ℕ) : ℤ) ≤ S.W0 := by
  have hprof : ∀ j, 2 ≤ j → j < S.q → S.p j = 0 := by
    intro j hj2 hj4
    have hj : j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl
    · exact hp2
    · exact hp3
  have hconc : Paper6Corrected.IsConcentrated S :=
    (Paper6Corrected.isConcentrated_iff_profile S (by omega)).mpr hprof
  have hcard : S.Pleft.card = S.p 1 := by
    have hunion := GeneralQ4Reductions.Pleft_eq_union_Plevel_123 S hq
    have hcard := congrArg Finset.card hunion
    -- `Pleft = P₁ ∪ P₂ ∪ P₃`
    have hcard' : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 := by
      have h12 : (S.Plevel 1 ∪ S.Plevel 2).card =
          (S.Plevel 1).card + (S.Plevel 2).card :=
        Finset.card_union_of_disjoint
          (GeneralQ4Reductions.Plevel_disjoint_levels S (by norm_num))
      have hdisj3 : Disjoint (S.Plevel 1 ∪ S.Plevel 2) (S.Plevel 3) := by
        rw [Finset.disjoint_left]
        intro x hx hx3
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact (Finset.disjoint_left.mp
            (GeneralQ4Reductions.Plevel_disjoint_levels S (by norm_num))) h1 hx3
        · exact (Finset.disjoint_left.mp
            (GeneralQ4Reductions.Plevel_disjoint_levels S (by norm_num))) h2 hx3
      rw [hunion, Finset.card_union_of_disjoint hdisj3, h12]
      simp [NS.p, add_assoc]
    rw [hcard', hp2, hp3]
    omega
  simpa [hcard, hp1] using cor_concq4 S hq hconc

/-! ## Recalled `conj:42` (Eliahou--Fromentin Conjecture 4.2) -/

/-- **Recalled `conj:42`** (Eliahou--Fromentin 2019, Conjecture 4.2), stated
as a `Prop` (a conjecture statement, not introduced as a proved theorem of
its own): every depth-four numerical semigroup satisfies
`W₀(S) ≥ -C(|P ∩ L|, 3)`. -/
def conj42 : Prop :=
  ∀ S : NS, S.q = 4 →
    -((Nat.choose (S.primitives ∩ S.L).card 3 : ℕ) : ℤ) ≤ S.W0

/-- The `Pleft`-cardinality presentation of `conj:42`; equivalent to
`conj42` by `Pleft_eq_primitives_inter_L`. -/
def conj42_Pleft : Prop :=
  ∀ S : NS, S.q = 4 →
    -((Nat.choose S.Pleft.card 3 : ℕ) : ℤ) ≤ S.W0

/-- The two presentations of `conj:42` are equivalent. -/
theorem conj42_iff_conj42_Pleft : conj42 ↔ conj42_Pleft := by
  constructor
  · intro h S hq
    have := h S hq
    simpa [Pleft_eq_primitives_inter_L S] using this
  · intro h S hq
    have := h S hq
    simpa [Pleft_eq_primitives_inter_L S] using this

/-! ## `rem:cases` (exhaustive five-case split) -/

/-- **Paper 14, `rem:cases`** (exhaustive case split): at depth four every
numerical semigroup falls into one of the five branches of the proof:
concentrated (`p₂ = p₃ = 0`); `p₂ = 0`, `p₃ > 0`; `p₁ = 1`; `p₃ > 0` with
`p₁ ≥ 2`, `p₂ ≥ 1`; or the central case `p₁ ≥ 2`, `p₂ ≥ 1`, `p₃ = 0`. -/
theorem rem_cases_exhaustive (S : NS) (_hq : S.q = 4) :
    (S.Plevel 2 = ∅ ∧ S.Plevel 3 = ∅) ∨
    (S.Plevel 2 = ∅ ∧ S.Plevel 3 ≠ ∅) ∨
    (S.p 1 = 1) ∨
    (2 ≤ S.p 1 ∧ 1 ≤ S.p 2 ∧ S.Plevel 3 ≠ ∅) ∨
    (2 ≤ S.p 1 ∧ 1 ≤ S.p 2 ∧ S.Plevel 3 = ∅) := by
  by_cases h2 : S.Plevel 2 = ∅
  · by_cases h3 : S.Plevel 3 = ∅
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h3⟩)
  · have h2pos : 1 ≤ S.p 2 := by
      unfold NS.p
      exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h2)
    by_cases h1 : S.p 1 = 1
    · exact Or.inr (Or.inr (Or.inl h1))
    · have h1ge : 2 ≤ S.p 1 := by
        have hpos : 0 < S.p 1 := by
          unfold NS.p
          exact Finset.card_pos.mpr
            ⟨S.mult, GeneralQ4Reductions.mult_mem_Plevel_one S S.q_pos⟩
        omega
      by_cases h3 : S.Plevel 3 = ∅
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1ge, h2pos, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1ge, h2pos, h3⟩)))

end

end Paper14
end NumericalSemigroup
