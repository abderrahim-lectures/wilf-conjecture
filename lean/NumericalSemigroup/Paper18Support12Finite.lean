import NumericalSemigroup.Paper12SupportCore
import NumericalSemigroup.Paper12TypeWindow
import NumericalSemigroup.Paper12Depth1012
import NumericalSemigroup.Paper15Wneg
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.AperyCertificate

/-!
# Paper 18, Workstream 6: support-`{1,2}` finiteness and attainment

This module proves `prop:support12finiteness` and `cor:support12minimum` of
`papers/wilf-apery-realisability.tex` (v7), building on the project `NS` API
and the Paper 12 support-profile API.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup.Paper18

noncomputable section

open NumericalSemigroup.Paper12.Support

/-- The set `B = P ∩ L \ {m}` of non-multiplicity left primitives. -/
def supportB (S : NS) : Finset ℕ := S.Pleft.erase S.mult

set_option maxHeartbeats 1000000

/-! ## Elementary sums over `range` and `Icc` -/

/-- Split a sum over `range q` at indices `0`, `1` and `Icc 2 (q-1)`. -/
lemma sum_range_split_01_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) {q : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.range q, f i =
      f 0 + f 1 + ∑ i ∈ Finset.Icc 2 (q - 1), f i := by
  have hsplit : Finset.range q = Finset.range 2 ∪ Finset.Icc 2 (q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 (q - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [Finset.mem_range, Finset.mem_Icc] at hi hi2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp only [zero_add]

/-- Split a sum over `range (q+1)` at `0`, `1`, `Icc 2 (q-1)` and `q`. -/
lemma sum_range_split_01_Icc_top {M : Type*} [AddCommMonoid M] (f : ℕ → M) {q : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.range (q + 1), f i =
      f 0 + f 1 + ∑ i ∈ Finset.Icc 2 (q - 1), f i + f q := by
  rw [Finset.sum_range_succ, sum_range_split_01_Icc f hq]

/-- Split `Icc 2 (q-1)` into `{2}` and `Icc 3 (q-1)`. -/
lemma sum_Icc_two_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {q : ℕ} (hq : 3 ≤ q) :
    ∑ i ∈ Finset.Icc 2 (q - 1), f i = f 2 + ∑ i ∈ Finset.Icc 3 (q - 1), f i := by
  have hsplit : Finset.Icc 2 (q - 1) = insert 2 (Finset.Icc 3 (q - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert]
  simp only [Finset.mem_Icc]
  omega

/-- Split `Icc 2 q` into `Icc 2 (q-1)` and `{q}`. -/
lemma sum_Icc_top_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {q : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.Icc 2 q, f i = (∑ i ∈ Finset.Icc 2 (q - 1), f i) + f q := by
  have hsplit : Finset.Icc 2 q = insert q (Finset.Icc 2 (q - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert]
  · rw [add_comm]
  · simp only [Finset.mem_Icc]
    omega

/-! ## The exact support-`{1,2}` length and top-count expansions -/

/-- For a support-`{1,2}` semigroup with profile `(p₁,p₂,0,...)` and
`n = p₁+p₂`, the exact expansions of `|L|` and `d_q` in terms of the
nonprimitive Apéry counts `η_j`. -/
theorem support12_L_dq_expansion (S : NS) (p₁ p₂ : ℕ)
    (hq4 : 4 ≤ S.q)
    (hp₁ : S.p 1 = p₁) (hp₂ : S.p 2 = p₂)
    (hpzero : ∀ j, 3 ≤ j → j < S.q → S.p j = 0) :
    (S.L.card : ℤ) =
        (S.q : ℤ) + ((S.q : ℤ) - 1) * ((p₁ : ℤ) - 1) +
          ((S.q : ℤ) - 2) * (p₂ : ℤ) +
          ∑ j ∈ Finset.Icc 2 (S.q - 1), ((S.q : ℤ) - (j : ℤ)) * (eta S j : ℤ)
    ∧ (S.dq : ℤ) =
        ((p₁ + p₂ : ℕ) : ℤ) + ∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ) := by
  classical
  have hq2 : 2 ≤ S.q := by omega
  have hq3 : 3 ≤ S.q := by omega
  have hα0 : S.alpha 0 = 1 := N2Assembly.alpha_zero_NS S (by omega)
  have hp1ge : 1 ≤ p₁ := by
    have h := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq2
    rw [hp₁] at h
    omega
  have hα1 : S.alpha 1 = p₁ - 1 := by
    have h := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq2
    rw [hp₁] at h
    omega
  have hα1Z : (S.alpha 1 : ℤ) = (p₁ : ℤ) - 1 := by
    rw [hα1, Nat.cast_sub hp1ge]
    norm_num
  have hαj : ∀ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j = S.p j + eta S j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj2, hjq⟩
    exact (p_add_eta_eq_alpha S hj2 (by omega)).symm
  have hαq : S.alpha S.q = eta S S.q := alpha_q_eq_eta S
  -- `|L|` identity.
  have hL := N2Assembly.L_card_eq_sum_alpha S hq2
  have hLZ : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q, (((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) := by
    rw [hL]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_sub hiq]
  have hLsplit := sum_range_split_01_Icc
    (fun i => (((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))) (q := S.q) hq2
  have hLrhs : (S.L.card : ℤ) =
      (S.q : ℤ) + ((S.q : ℤ) - 1) * ((p₁ : ℤ) - 1) +
        ∑ i ∈ Finset.Icc 2 (S.q - 1), ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hLZ, hLsplit, hα0, hα1Z]
    norm_num
  have hsum_p : (∑ i ∈ Finset.Icc 2 (S.q - 1), ((S.q : ℤ) - (i : ℤ)) * (S.p i : ℤ))
      = ((S.q : ℤ) - 2) * (p₂ : ℤ) := by
    rw [sum_Icc_two_split (q := S.q) (hq := hq3)]
    have hrest : (∑ i ∈ Finset.Icc 3 (S.q - 1), ((S.q : ℤ) - (i : ℤ)) * (S.p i : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi3, hiq⟩
      rw [hpzero i hi3 (by omega)]
      simp
    rw [hrest, add_zero, hp₂]
    have h2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
    rw [show ((S.q : ℤ) - (2 : ℕ) : ℤ) = (S.q : ℤ) - 2 by push_cast; ring]
  have hsumIcc : (∑ i ∈ Finset.Icc 2 (S.q - 1), ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
      = ((S.q : ℤ) - 2) * (p₂ : ℤ) +
          ∑ j ∈ Finset.Icc 2 (S.q - 1), ((S.q : ℤ) - (j : ℤ)) * (eta S j : ℤ) := by
    have hterm : ∀ i ∈ Finset.Icc 2 (S.q - 1),
        ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)
          = ((S.q : ℤ) - (i : ℤ)) * (S.p i : ℤ) +
            ((S.q : ℤ) - (i : ℤ)) * (eta S i : ℤ) := by
      intro i hi
      rw [hαj i hi]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_p]
  constructor
  · rw [hLrhs, hsumIcc]
    ring
  · have hdq := N2Assembly.dq_eq_sum_alpha S hq2
    have hdqZ : (S.dq : ℤ) = ∑ i ∈ Finset.range (S.q + 1), (S.alpha i : ℤ) := by
      rw [hdq]
      push_cast
      rfl
    rw [hdqZ]
    rw [sum_range_split_01_Icc_top (fun i => (S.alpha i : ℤ)) (q := S.q) hq2]
    have hIcc : (∑ i ∈ Finset.Icc 2 (S.q - 1), (S.alpha i : ℤ)) =
        (∑ i ∈ Finset.Icc 2 (S.q - 1), (S.p i : ℤ)) +
          ∑ i ∈ Finset.Icc 2 (S.q - 1), (eta S i : ℤ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hαj i hi]
      push_cast
      rfl
    have hpm : (∑ i ∈ Finset.Icc 2 (S.q - 1), (S.p i : ℤ)) = (p₂ : ℤ) := by
      rw [sum_Icc_two_split (q := S.q) (hq := hq3)]
      have hrest : (∑ i ∈ Finset.Icc 3 (S.q - 1), (S.p i : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi3, hiq⟩
        rw [hpzero i hi3 (by omega)]
        simp
      rw [hrest, add_zero, hp₂]
    have heta_q := sum_Icc_top_split (fun i => (eta S i : ℤ)) (q := S.q) hq2
    rw [hIcc, hα0, hα1Z, hαq, hpm, heta_q]
    push_cast
    ring

end

end NumericalSemigroup.Paper18

namespace NumericalSemigroup.Paper18

noncomputable section

open NumericalSemigroup.Paper12.Support

/-- Convert a sum of `(n(q-j)-q) η_j` into `n` times a weighted sum minus
`q` times the unweighted sum. -/
lemma sum_coeff_eta_eq (S : NS) (n : ℕ) :
    (∑ j ∈ Finset.Icc 2 (S.q - 1),
        (((n : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (eta S j : ℤ)))
      = (n : ℤ) *
          (∑ j ∈ Finset.Icc 2 (S.q - 1),
            ((S.q : ℤ) - (j : ℤ)) * (eta S j : ℤ)) -
        (S.q : ℤ) * (∑ j ∈ Finset.Icc 2 (S.q - 1), (eta S j : ℤ)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Exact expansion of `W₀` for a support-`{1,2}` profile. -/
theorem support12_W0_expansion (S : NS) (p₁ p₂ : ℕ)
    (hq4 : 4 ≤ S.q)
    (hp₁ : S.p 1 = p₁) (hp₂ : S.p 2 = p₂)
    (hpzero : ∀ j, 3 ≤ j → j < S.q → S.p j = 0)
    (hn : S.Pleft.card = p₁ + p₂) :
    S.W0 =
      ((p₁ + p₂ : ℕ) : ℤ) *
          (((S.q : ℤ) - 1) * ((p₁ : ℤ) - 1) + ((S.q : ℤ) - 2) * (p₂ : ℤ)) +
        (∑ j ∈ Finset.Icc 2 (S.q - 1),
          (((p₁ + p₂ : ℕ) : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (eta S j : ℤ)) -
        (S.q : ℤ) * (eta S S.q : ℤ) + (S.rho : ℤ) := by
  rcases support12_L_dq_expansion S p₁ p₂ hq4 hp₁ hp₂ hpzero with ⟨hL, hdq⟩
  unfold NS.W0
  rw [hn, hL, hdq]
  have hsum : (∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ)) =
      (∑ j ∈ Finset.Icc 2 (S.q - 1), (eta S j : ℤ)) + (eta S S.q : ℤ) :=
    sum_Icc_top_split (fun j => (eta S j : ℤ)) (q := S.q) (by omega)
  rw [hsum]
  have hcoeff := sum_coeff_eta_eq S (p₁ + p₂)
  rw [hcoeff]
  push_cast
  ring

/-- Paper inequality `prop:support12finiteness`, step 1: the linear
inversion bound in terms of `∑ η_j`. -/
theorem support12_W0_ge_eta (S : NS) (p₁ p₂ : ℕ)
    (hq4 : 4 ≤ S.q)
    (hp₁ : S.p 1 = p₁) (hp₂ : S.p 2 = p₂)
    (hpzero : ∀ j, 3 ≤ j → j < S.q → S.p j = 0)
    (hn : S.Pleft.card = p₁ + p₂) :
    S.W0 ≥
      ((p₁ + p₂ : ℕ) : ℤ) *
          (((S.q : ℤ) - 1) * ((p₁ : ℤ) - 1) + ((S.q : ℤ) - 2) * (p₂ : ℤ)) -
        (S.q : ℤ) * (∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ)) := by
  rw [support12_W0_expansion S p₁ p₂ hq4 hp₁ hp₂ hpzero hn]
  have hsum : (∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ)) =
      (∑ j ∈ Finset.Icc 2 (S.q - 1), (eta S j : ℤ)) + (eta S S.q : ℤ) :=
    sum_Icc_top_split (fun j => (eta S j : ℤ)) (q := S.q) (by omega)
  rw [hsum]
  have hnonneg : 0 ≤
      (∑ j ∈ Finset.Icc 2 (S.q - 1),
        (((p₁ + p₂ : ℕ) : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (eta S j : ℤ)) +
      (S.q : ℤ) * (∑ j ∈ Finset.Icc 2 (S.q - 1), (eta S j : ℤ)) +
      (S.rho : ℤ) := by
    have h1 : 0 ≤
        (∑ j ∈ Finset.Icc 2 (S.q - 1),
          ((((p₁ + p₂ : ℕ) : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (eta S j : ℤ) +
            (S.q : ℤ) * (eta S j : ℤ))) := by
      apply Finset.sum_nonneg
      intro j hj
      have hqr : (j : ℤ) ≤ (S.q : ℤ) := by
        have := (Finset.mem_Icc.mp hj).2
        omega
      have hnonneg1 : 0 ≤ ((p₁ + p₂ : ℕ) : ℤ) * ((S.q : ℤ) - (j : ℤ)) := by
        apply mul_nonneg (by positivity)
        linarith
      have hnonneg2 : 0 ≤ (eta S j : ℤ) := by positivity
      nlinarith
    have h2 : (∑ j ∈ Finset.Icc 2 (S.q - 1),
          ((((p₁ + p₂ : ℕ) : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (eta S j : ℤ) +
            (S.q : ℤ) * (eta S j : ℤ)))
        = (∑ j ∈ Finset.Icc 2 (S.q - 1),
            (((p₁ + p₂ : ℕ) : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
              (eta S j : ℤ)) +
          (S.q : ℤ) * (∑ j ∈ Finset.Icc 2 (S.q - 1), (eta S j : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [h2] at h1
    have hρ : 0 ≤ (S.rho : ℤ) := by positivity
    linarith
  linarith

end

end NumericalSemigroup.Paper18

namespace NumericalSemigroup.Paper18

noncomputable section

open NumericalSemigroup.Paper12.Support

/-- Split a list at an occurrence of an element. -/
lemma list_split_of_mem {α : Type*} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ l₁ l₂ : List α, l = l₁ ++ a :: l₂ := by
  intro l h
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[], t, rfl⟩
    · rcases ih ht with ⟨l₁, l₂, h⟩
      exact ⟨b :: l₁, l₂, by simp [h]⟩

lemma list_sum_mem_of_mem {S : NS} :
    ∀ r : List ℕ, (∀ t ∈ r, t ∈ S) → r.sum ∈ S := by
  intro r hr
  induction r with
  | nil => exact S.zero_mem
  | cons a t ih =>
    rw [List.sum_cons]
    exact S.add_mem (hr a (by simp)) (ih (fun u hu => hr u (by simp [hu])))

lemma list_sum_pos_of_pos :
    ∀ r : List ℕ, 0 < r.length → (∀ t ∈ r, 0 < t) → 0 < r.sum := by
  intro r hrlen hrpos
  induction r with
  | nil => simp at hrlen
  | cons a t ih =>
    rw [List.sum_cons]
    have ha : 0 < a := hrpos a (by simp)
    have htpos : 0 < t.sum ∨ t = [] := by
      by_cases h : t = []
      · exact Or.inr h
      · left
        apply ih
        · have := hrlen
          simp only [List.length_cons] at this
          have : 0 < t.length := by
            have hne : t ≠ [] := h
            exact List.length_pos_iff_ne_nil.mpr hne
          exact this
        · intro u hu
          exact hrpos u (by simp [hu])
    rcases htpos with hpos | rfl
    · omega
    · simp; omega

lemma list_length_mul_le_sum (S : NS) :
    ∀ r : List ℕ, (∀ t ∈ r, S.mult ≤ t) → r.length * S.mult ≤ r.sum := by
  intro r hr
  induction r with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Nat.succ_mul, List.sum_cons]
    have ha : S.mult ≤ a := hr a (by simp)
    have ht : t.length * S.mult ≤ t.sum :=
      ih (fun u hu => hr u (by simp [hu]))
    omega

/-- Any positive element of `S` is a finite sum of primitive elements of `S`. -/
lemma exists_primitive_list_sum (S : NS) :
    ∀ y : ℕ, y ∈ S → 0 < y →
      ∃ l : List ℕ, (∀ t ∈ l, S.IsPrimitive t) ∧ l.sum = y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hyS hypos
    by_cases hprim : S.IsPrimitive y
    · exact ⟨[y], by simp [hprim], by simp⟩
    · have hdecomp : ∃ a b : ℕ,
          a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ a + b = y := by
        by_contra h
        apply hprim
        refine ⟨hyS, hypos, ?_⟩
        intro a b ha hb ha0 hb0 hsum
        exact h ⟨a, b, ha, hb, ha0, hb0, hsum.symm⟩
      rcases hdecomp with ⟨a, b, haS, hbS, ha0, hb0, hsum⟩
      have hay : a < y := by omega
      have hby : b < y := by omega
      rcases ih a hay haS ha0 with ⟨la, hla, hlasum⟩
      rcases ih b hby hbS hb0 with ⟨lb, hlb, hlbsum⟩
      refine ⟨la ++ lb, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hla t h
        · exact hlb t h
      · rw [List.sum_append, hlasum, hlbsum, hsum]

/-- A nonprimitive Apéry element is a sum of at least two elements of
`B = P ∩ L \ {m}`. -/
lemma apery_nonprim_exists_list_B (S : NS) {x : ℕ}
    (hxap : x ∈ S.apery) (hxpos : 0 < x) (hnon : ¬ S.IsPrimitive x) :
    ∃ l : List ℕ,
      (∀ t ∈ l, t ∈ supportB S) ∧
      2 ≤ l.length ∧ l.length ≤ S.q ∧ l.sum = x := by
  classical
  have hxS : x ∈ S := ((S.mem_apery).1 hxap).1
  rcases exists_primitive_list_sum S x hxS hxpos with ⟨l, hprim, hsum⟩
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hle1 : l.length ≤ 1 := by omega
    have hcases : l.length = 0 ∨ l.length = 1 := by omega
    rcases hcases with h0 | h1
    · have hl : l = [] := List.length_eq_zero_iff.mp h0
      subst hl
      simp at hsum
      omega
    · cases l with
      | nil => simp at h1
      | cons t ts =>
        cases ts with
        | nil =>
          have ht : S.IsPrimitive t := hprim t (by simp)
          have htx : t = x := by simpa using hsum
          exact hnon (htx ▸ ht)
        | cons _ _ => simp at h1
  have hentry : ∀ t ∈ l, t ∈ supportB S := by
    intro t ht
    have htprim : S.IsPrimitive t := hprim t ht
    have htpos : 0 < t := htprim.2.1
    rcases list_split_of_mem ht with ⟨l₁, l₂, hl⟩
    have hrest_len : 0 < (l₁ ++ l₂).length := by
      have hlen' : l.length = l₁.length + 1 + l₂.length := by
        rw [hl]
        simp [List.length_append]
        omega
      have : l₁.length + l₂.length > 0 := by omega
      simp only [List.length_append]
      omega
    have hrest_mem : ∀ u ∈ l₁ ++ l₂, u ∈ S := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact (hprim u (by rw [hl]; simp [h])).1
      · exact (hprim u (by rw [hl]; simp [h])).1
    have hrest_pos : ∀ u ∈ l₁ ++ l₂, 0 < u := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact (hprim u (by rw [hl]; simp [h])).2.1
      · exact (hprim u (by rw [hl]; simp [h])).2.1
    have hrestS : (l₁ ++ l₂).sum ∈ S := list_sum_mem_of_mem (l₁ ++ l₂) hrest_mem
    have hrestpos : 0 < (l₁ ++ l₂).sum :=
      list_sum_pos_of_pos (l₁ ++ l₂) hrest_len hrest_pos
    have hlsum : l.sum = t + (l₁ ++ l₂).sum := by
      rw [hl]
      simp only [List.sum_append, List.sum_cons]
      ring
    have htne : t ≠ S.mult := by
      intro htm
      subst htm
      have hxm : x - S.mult = (l₁ ++ l₂).sum := by omega
      have hxmS : x - S.mult ∈ S := by rwa [hxm]
      have hge : S.mult ≤ x := by omega
      rcases ((S.mem_apery).1 hxap).2 with hlt | hnot
      · omega
      · exact hnot hxmS
    have htltc : t < S.conductor := by
      have hrm : S.mult ≤ (l₁ ++ l₂).sum := S.mult_le hrestS hrestpos
      have hxlt : x < S.conductor + S.mult := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hxap)
      omega
    exact Finset.mem_erase.mpr
      ⟨htne, (S.mem_Pleft).2 ⟨(S.mem_primitives).2 htprim, htltc⟩⟩
  have hm_le : ∀ t ∈ l, S.mult ≤ t := by
    intro t ht
    have htprim : S.IsPrimitive t := hprim t ht
    exact S.mult_le htprim.1 htprim.2.1
  have hlen_mul : l.length * S.mult ≤ l.sum :=
    list_length_mul_le_sum S l hm_le
  have hlen_le_q : l.length ≤ S.q := by
    have hmpos : 0 < S.mult := S.mult_pos
    have hc_le : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
    have hcm : S.conductor + S.mult ≤ (S.q + 1) * S.mult := by
      rw [Nat.succ_mul]
      omega
    have hxlt : x < S.conductor + S.mult := S.apery_lt_conductor_add_mult ((S.mem_apery).1 hxap)
    have hlt : l.length * S.mult < (S.q + 1) * S.mult := by omega
    by_contra hgt
    have hge : S.q + 1 ≤ l.length := by omega
    have hle : (S.q + 1) * S.mult ≤ l.length * S.mult := Nat.mul_le_mul_right S.mult hge
    omega
  exact ⟨l, hentry, hlen2, hlen_le_q, hsum⟩

end

end NumericalSemigroup.Paper18

namespace NumericalSemigroup.Paper18

noncomputable section

open NumericalSemigroup.Paper12.Support

/-- Sum over `range (q+1)` split into `{0}`, `{1}` and `Icc 2 q`. -/
lemma sum_range_split_01_Icc_top2 {M : Type*} [AddCommMonoid M] (f : ℕ → M) {q : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.range (q + 1), f i =
      f 0 + f 1 + ∑ i ∈ Finset.Icc 2 q, f i := by
  rw [Finset.sum_range_succ, sum_range_split_01_Icc f (by omega)]
  rw [sum_Icc_top_split f (q := q) (by omega)]
  rw [add_assoc]

/-- Stars-and-bars sum: `∑_{r=2}^q C(n+r-2, r) = C(n+q-1, q) - n`. -/
lemma sum_choose_Icc_eq (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    (∑ r ∈ Finset.Icc 2 q, Nat.choose (n + r - 2) r)
      = Nat.choose (n + q - 1) q - n := by
  cases n with
  | zero => omega
  | succ n' =>
    have hterm : ∀ r : ℕ, Nat.choose ((n' + 1) + r - 2) r =
        n'.multichoose r := by
      intro r
      rw [Nat.multichoose_eq]
      have hidx : (n' + 1) + r - 2 = n' + r - 1 := by omega
      rw [hidx]
    have hsum_mc : (∑ r ∈ Finset.Icc 2 q, Nat.choose ((n' + 1) + r - 2) r)
        = ∑ r ∈ Finset.Icc 2 q, n'.multichoose r := by
      apply Finset.sum_congr rfl
      intro r _
      exact hterm r
    rw [hsum_mc]
    have hrange := Nat.sum_range_multichoose q n'
    have hsplit := sum_range_split_01_Icc_top2 (fun r => n'.multichoose r) hq
    have hm0 : n'.multichoose 0 = 1 := by simp [Nat.multichoose_eq]
    have hm1 : n'.multichoose 1 = n' := by simp [Nat.multichoose_eq]
    have hsumIcc : (∑ r ∈ Finset.Icc 2 q, n'.multichoose r) =
        (q + n').choose n' - (n' + 1) := by
      have h := hrange
      rw [hsplit, hm0, hm1] at h
      omega
    rw [hsumIcc]
    have hchoose : (q + n').choose n' = ((n' + 1) + q - 1).choose q := by
      have hN : (n' + 1) + q - 1 = q + n' := by omega
      rw [hN]
      have hqle : q ≤ q + n' := by omega
      have hsub : q + n' - q = n' := by omega
      simpa [hsub] using (Nat.choose_symm hqle)
    rw [hchoose]

/-- The sum of `η_j` over levels `2,…,q` is at most the number of multisets
of size `2,…,q` from `B = P ∩ L \ {m}`. -/
lemma etaTotal_le_multiset_count (S : NS) (hq4 : 4 ≤ S.q)
    {n : ℕ} (hn : S.Pleft.card = n) :
    (∑ j ∈ Finset.Icc 2 S.q, eta S j) ≤
      Nat.choose (n + S.q - 1) S.q - n := by
  classical
  letI : Fintype {y // y ∈ supportB S} := Finset.Subtype.fintype (supportB S)
  letI : DecidableEq {y // y ∈ supportB S} := Classical.decEq _
  letI : Fintype {r : ℕ // r ∈ Finset.Icc 2 S.q} := Finset.Subtype.fintype _
  let family : ℕ → Finset ℕ :=
    fun j => (S.Xlevel j).filter (fun x => x ∉ S.primitives)
  let A : Finset ℕ := (Finset.Icc 2 S.q).biUnion family
  have hpair : (Finset.Icc 2 S.q : Set ℕ).PairwiseDisjoint family := by
    intro i hi j hj hij
    change Disjoint (family i) (family j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' := Finset.mem_filter.mp hxi
    have hxj' := Finset.mem_filter.mp hxj
    have hlevi := ((S.mem_Xlevel).1 hxi'.1).2
    have hlevj := ((S.mem_Xlevel).1 hxj'.1).2
    exact hij (Section5.inLevel_unique hlevi hlevj)
  have hAcard : A.card = ∑ j ∈ Finset.Icc 2 S.q, eta S j := by
    rw [Finset.card_biUnion hpair]
    rfl
  -- Every element of `A` gives a multiset of size `r ∈ [2,q]` from `B`.
  have hxdata : ∀ x : {x // x ∈ A},
      ∃ r : {r : ℕ // r ∈ Finset.Icc 2 S.q},
        ∃ s : Sym {y // y ∈ supportB S} r.1,
          ((s : Multiset {y // y ∈ supportB S}).map Subtype.val).sum = x.1 := by
    intro x
    have hxmem : x.1 ∈ A := x.2
    rw [Finset.mem_biUnion] at hxmem
    rcases hxmem with ⟨j, hj, hxj⟩
    have hxj' := Finset.mem_filter.mp hxj
    have hxX : x.1 ∈ S.Xlevel j := hxj'.1
    have hnon : x.1 ∉ S.primitives := hxj'.2
    have hxap : x.1 ∈ S.apery := ((S.mem_Xlevel).1 hxX).1
    have hlev : S.inLevel j x.1 := ((S.mem_Xlevel).1 hxX).2
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hxpos : 0 < x.1 := by
      unfold NS.inLevel at hlev
      have hrho := S.rho_lt_mult
      have hm := S.mult_pos
      have hmul : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj2
      omega
    have hnonprim : ¬ S.IsPrimitive x.1 := by
      intro hp
      exact hnon ((S.mem_primitives).2 hp)
    rcases apery_nonprim_exists_list_B S hxap hxpos hnonprim with
      ⟨l, hB, hlen2, hlenq, hsum⟩
    let lsub : List {y // y ∈ supportB S} :=
      List.pmap (fun y (hy : y ∈ l) => (⟨y, hB y hy⟩ : {y // y ∈ supportB S}))
        l (fun y (hy : y ∈ l) => hy)
    have hlsub_len : lsub.length = l.length := by
      simp [lsub]
    have hlsub_map : lsub.map Subtype.val = l := by
      unfold lsub
      induction l with
      | nil => simp
      | cons a t ih =>
        simp
    let s : Sym {y // y ∈ supportB S} l.length :=
      Sym.mk (lsub : Multiset {y // y ∈ supportB S}) (by simp [hlsub_len])
    refine ⟨⟨l.length, Finset.mem_Icc.mpr ⟨hlen2, hlenq⟩⟩, s, ?_⟩
    -- The sum of the multiset equals `l.sum = x`.
    have hscoew : (s : Multiset {y // y ∈ supportB S}) =
        (lsub : Multiset {y // y ∈ supportB S}) := rfl
    rw [hscoew]
    have hmap : (lsub : Multiset {y // y ∈ supportB S}).map Subtype.val =
        (l.map id : List ℕ) := by
      -- compare underlying lists
      have := congrArg (fun z : List ℕ => (z : Multiset ℕ)) hlsub_map
      simpa [lsub, Multiset.map_coe] using this
    -- `Multiset.sum` of the mapped multiset is `l.sum`
    have hsum_map : ((lsub : Multiset {y // y ∈ supportB S}).map Subtype.val).sum =
        l.sum := by
      rw [show (lsub : Multiset {y // y ∈ supportB S}).map Subtype.val =
          ((lsub.map Subtype.val : List ℕ) : Multiset ℕ) by simp]
      simp [hlsub_map]
    rw [hsum_map, hsum]
  -- Choose one multiset for each `x ∈ A` and compare cardinalities.
  let f : {x // x ∈ A} → (Σ r : {r : ℕ // r ∈ Finset.Icc 2 S.q},
      Sym {y // y ∈ supportB S} r.1) :=
    fun x =>
      let r := Classical.choose (hxdata x)
      let s := Classical.choose (Classical.choose_spec (hxdata x))
      ⟨r, s⟩
  have hf_sum : ∀ x : {x // x ∈ A},
      (((f x).2 : Multiset {y // y ∈ supportB S}).map Subtype.val).sum = x.1 := by
    intro x
    dsimp [f]
    exact Classical.choose_spec (Classical.choose_spec (hxdata x))
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hx := hf_sum x
    have hy := hf_sum y
    rw [hxy] at hx
    omega
  have hcard_le : Fintype.card {x // x ∈ A} ≤
      Fintype.card (Σ r : {r : ℕ // r ∈ Finset.Icc 2 S.q},
        Sym {y // y ∈ supportB S} r.1) :=
    Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe] at hcard_le
  -- Evaluate the cardinality of the sigma type.
  have hsigma : Fintype.card (Σ r : {r : ℕ // r ∈ Finset.Icc 2 S.q},
        Sym {y // y ∈ supportB S} r.1)
      = ∑ r ∈ Finset.Icc 2 S.q, Nat.choose ((n - 1) + r - 1) r := by
    rw [Fintype.card_sigma]
    have hsub := Finset.sum_subtype (p := fun r : ℕ => r ∈ Finset.Icc 2 S.q)
      (F := Finset.Subtype.fintype (Finset.Icc 2 S.q))
      (Finset.Icc 2 S.q) (fun r => Iff.rfl)
      (fun r => Fintype.card (Sym {y // y ∈ supportB S} r))
    rw [← hsub]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Sym.card_sym_eq_choose]
    have hBcard : Fintype.card {y // y ∈ supportB S} = n - 1 := by
      rw [Fintype.card_coe]
      unfold supportB
      have hmP : S.mult ∈ S.Pleft :=
        Paper15.mult_mem_Pleft_of_q_ge_four S hq4
      have hcard_erase := Finset.card_erase_of_mem hmP
      have hnZ : 0 < n := by
        rw [← hn]
        exact Finset.card_pos.mpr ⟨S.mult, hmP⟩
      rw [hcard_erase, hn]
    rw [hBcard]
  rw [hsigma] at hcard_le
  -- Convert the `n-1` binomial sum to the stated form.
  have hchoose_eq : ∀ r : ℕ, Nat.choose ((n - 1) + r - 1) r =
      Nat.choose (n + r - 2) r := by
    intro r
    have hZ : 0 < n := by
      rw [← hn]
      unfold supportB at *
      have hmP : S.mult ∈ S.Pleft :=
        Paper15.mult_mem_Pleft_of_q_ge_four S hq4
      exact Finset.card_pos.mpr ⟨S.mult, hmP⟩
    have hidx : (n - 1) + r - 1 = n + r - 2 := by omega
    rw [hidx]
  have hsum_eq : (∑ r ∈ Finset.Icc 2 S.q, Nat.choose ((n - 1) + r - 1) r)
      = ∑ r ∈ Finset.Icc 2 S.q, Nat.choose (n + r - 2) r := by
    apply Finset.sum_congr rfl
    intro r _
    exact hchoose_eq r
  rw [hsum_eq] at hcard_le
  rw [← hAcard]
  exact le_trans hcard_le (le_of_eq (sum_choose_Icc_eq n S.q (by
    rw [← hn]
    have hmP : S.mult ∈ S.Pleft :=
      Paper15.mult_mem_Pleft_of_q_ge_four S hq4
    exact Finset.card_pos.mpr ⟨S.mult, hmP⟩) (by omega)))

end

end NumericalSemigroup.Paper18

namespace NumericalSemigroup.Paper18

noncomputable section

open NumericalSemigroup.Paper12.Support

/-- `n ≤ C(n + q - 1, q)` for `q ≥ 1`. -/
lemma self_le_choose_add (n q : ℕ) (hq : 1 ≤ q) :
    n ≤ Nat.choose (n + q - 1) q := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hq1 : 1 ≤ q := hq
    have hidx : (n + 1) + q - 1 = (n + q - 1) + 1 := by omega
    have hidx2 : n + q - 1 = n + (q - 1) := by omega
    -- Pascal at the top index
    by_cases hqeq : q = 1
    · subst q
      simp
    · have hq2 : 2 ≤ q := by omega
      have hstep : (n + q - 1 + 1).choose q =
          (n + q - 1).choose (q - 1) + (n + q - 1).choose q := by
        have hq' : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega : 1 ≤ q)
        simpa [hq'] using Nat.choose_succ_succ' (n + q - 1) (q - 1)
      rw [hidx, hstep]
      have h1 : n ≤ Nat.choose (n + q - 1) q := ih
      have h2 : 1 ≤ Nat.choose (n + q - 1) (q - 1) := by
        apply Nat.choose_pos
        omega
      omega

/-- The left-primitive count for a support-`{1,2}` profile. -/
lemma support12_Pleft_card_eq (S : NS) (p₁ p₂ : ℕ)
    (hq4 : 4 ≤ S.q)
    (hp₁ : S.p 1 = p₁) (hp₂ : S.p 2 = p₂)
    (hpzero : ∀ j, 3 ≤ j → j < S.q → S.p j = 0) :
    S.Pleft.card = p₁ + p₂ := by
  have hq2 : 2 ≤ S.q := by omega
  have hq3 : 3 ≤ S.q := by omega
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S hq2]
  have hsplit : Finset.Icc 1 (S.q - 1) =
      insert 1 (insert 2 (Finset.Icc 3 (S.q - 1))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert, Finset.sum_insert]
  · have hrest : (∑ j ∈ Finset.Icc 3 (S.q - 1), S.p j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj3, hjq⟩
      exact hpzero j hj3 (by omega)
    rw [hrest, add_zero, hp₁, hp₂]
  · intro h
    rcases Finset.mem_Icc.mp h with ⟨h1, h2⟩
    omega
  · intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · omega
    · rcases Finset.mem_Icc.mp h2 with ⟨h2a, h2b⟩
      omega

/-- **Paper 18, Proposition `prop:support12finiteness`.**
For a support-`{1,2}` semigroup with profile `(p₁,p₂,0,…,0)` and `q ≥ 4`,
with `n = p₁ + p₂`,
`W₀(S) ≥ n((q-1)(p₁-1) + (q-2)p₂) - q(C(n+q-1,q) - n)`. -/
theorem prop_support12finiteness (S : NS) (q p₁ p₂ : ℕ)
    (hq : S.q = q) (hq4 : 4 ≤ q)
    (hp₁ : S.p 1 = p₁) (hp₂ : S.p 2 = p₂)
    (hpzero : ∀ j, 3 ≤ j → j < q → S.p j = 0) :
    S.W0 ≥
      ((p₁ + p₂ : ℕ) : ℤ) *
          (((q : ℤ) - 1) * ((p₁ : ℤ) - 1) + ((q : ℤ) - 2) * ((p₂ : ℤ))) -
        (q : ℤ) * (((Nat.choose (p₁ + p₂ + q - 1) q) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ)) := by
  subst q
  have hq4' : 4 ≤ S.q := hq4
  have hpzero' : ∀ j, 3 ≤ j → j < S.q → S.p j = 0 := hpzero
  have hn : S.Pleft.card = p₁ + p₂ := support12_Pleft_card_eq S p₁ p₂ hq4' hp₁ hp₂ hpzero'
  have hge := support12_W0_ge_eta S p₁ p₂ hq4' hp₁ hp₂ hpzero' hn
  have hbound := etaTotal_le_multiset_count S hq4' hn
  have hle_choose : p₁ + p₂ ≤ Nat.choose (p₁ + p₂ + S.q - 1) S.q :=
    self_le_choose_add (p₁ + p₂) S.q (by omega)
  have hbound' : (∑ j ∈ Finset.Icc 2 S.q, eta S j) + (p₁ + p₂) ≤
      Nat.choose (p₁ + p₂ + S.q - 1) S.q := by omega
  have hboundZ : ((∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ)) : ℤ) +
      ((p₁ + p₂ : ℕ) : ℤ) ≤
      (Nat.choose (p₁ + p₂ + S.q - 1) S.q : ℤ) := by
    have hsumZ : (∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ)) =
        ((∑ j ∈ Finset.Icc 2 S.q, eta S j : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hsumZ]
    push_cast at hbound' ⊢
    exact_mod_cast hbound'
  have hqnonneg : (0 : ℤ) ≤ (S.q : ℤ) := by positivity
  have hmul : (S.q : ℤ) * (∑ j ∈ Finset.Icc 2 S.q, (eta S j : ℤ)) ≤
      (S.q : ℤ) * (((Nat.choose (p₁ + p₂ + S.q - 1) S.q : ℤ)) -
        ((p₁ + p₂ : ℕ) : ℤ)) := by
    apply mul_le_mul_of_nonneg_left _ hqnonneg
    linarith
  linarith

end

end NumericalSemigroup.Paper18
