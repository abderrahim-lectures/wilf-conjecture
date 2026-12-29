import Mathlib
import NumericalSemigroup.Basic

/-!
# Paper 16 (`wilf-apery-incidence-algebra`): core definitions

This file sets up the semigroup order `≤_S`, the Apéry poset `Q(S)`, the
semigroup Möbius function `μ_S`, and the Apéry-poset Möbius function `μ_{Q(S)}`,
on top of the project API `NumericalSemigroup.NS`.

All definitions are project definitions on top of Mathlib's finite incidence
algebra (`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`); no axiom,
`sorry`, `admit` or `native_decide` occurs.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## The semigroup order `(S, ≤_S)` -/

/-- Semigroup order on `ℕ`: `x ≤_S y` iff `y = x + d` for some `d ∈ S`. -/
def SLe (S : NS) (x y : ℕ) : Prop := ∃ d : ℕ, d ∈ S ∧ x + d = y

lemma SLe_refl (S : NS) (x : ℕ) : SLe S x x :=
  ⟨0, S.zero_mem, by simp⟩

lemma SLe_trans {S : NS} {x y z : ℕ} (hxy : SLe S x y) (hyz : SLe S y z) :
    SLe S x z := by
  rcases hxy with ⟨a, ha, rfl⟩
  rcases hyz with ⟨b, hb, rfl⟩
  refine ⟨a + b, S.add_mem ha hb, ?_⟩
  ring

lemma SLe_antisymm {S : NS} {x y : ℕ} (hxy : SLe S x y) (hyx : SLe S y x) :
    x = y := by
  rcases hxy with ⟨a, ha, hxy'⟩
  rcases hyx with ⟨b, hb, hyx'⟩
  have ha0 : a = 0 := by omega
  rw [ha0, Nat.add_zero] at hxy'
  exact hxy'

lemma SLe_iff_sub_mem {S : NS} {x y : ℕ} (hxy : x ≤ y) :
    SLe S x y ↔ y - x ∈ S := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [Nat.add_sub_cancel_left] using hd
  · intro h
    exact ⟨y - x, h, Nat.add_sub_cancel' hxy⟩

lemma SLe_le {S : NS} {x y : ℕ} (h : SLe S x y) : x ≤ y := by
  rcases h with ⟨d, -, rfl⟩
  exact Nat.le_add_right x d

lemma mem_of_SLe_zero {S : NS} {y : ℕ} (h : SLe S 0 y) : y ∈ S := by
  rcases h with ⟨d, hd, hd'⟩
  have : d = y := by omega
  subst this
  exact hd

lemma SLe_zero_iff {S : NS} {y : ℕ} : SLe S 0 y ↔ y ∈ S := by
  constructor
  · exact mem_of_SLe_zero
  · intro hy
    exact ⟨y, hy, by simp⟩

/-! ## The Apéry poset `Q(S)` -/

/-- Membership in the Apéry poset `Q(S) = Ap(S,m) \ {0}`. -/
def Qmem (S : NS) (x : ℕ) : Prop := x ∈ S.apery ∧ x ≠ 0

/-- The type of elements of `Q(S)`. -/
def QType (S : NS) : Type := {x : ℕ // Qmem S x}

instance QFintype (S : NS) : Fintype (QType S) :=
  Fintype.ofFinset (p := {x : ℕ | Qmem S x})
    (S.apery.filter (fun x => x ≠ 0)) (by
      intro x
      simp [Qmem])

instance QDecidableEq (S : NS) : DecidableEq (QType S) :=
  Classical.decEq _

/-- The Apéry order on `Q(S)`: `x ≼_S y` iff `y - x ∈ S`. -/
def Qle (S : NS) (x y : QType S) : Prop := SLe S x.1 y.1

lemma Qle_refl (S : NS) (x : QType S) : Qle S x x := SLe_refl S x.1

lemma Qle_trans {S : NS} {x y z : QType S} (hxy : Qle S x y) (hyz : Qle S y z) :
    Qle S x z := SLe_trans hxy hyz

lemma Qle_antisymm {S : NS} {x y : QType S} (hxy : Qle S x y) (hyx : Qle S y x) :
    x = y := Subtype.ext (SLe_antisymm hxy hyx)

instance QPartialOrder (S : NS) : PartialOrder (QType S) where
  le := Qle S
  le_refl := Qle_refl S
  le_trans := fun _ _ _ => Qle_trans
  le_antisymm := fun _ _ => Qle_antisymm

instance QDecidableLE (S : NS) : DecidableRel (fun x y : QType S => x ≤ y) :=
  Classical.decRel _

instance QDecidableLT (S : NS) : DecidableRel (fun x y : QType S => x < y) :=
  Classical.decRel _

instance QLocallyFinite (S : NS) : LocallyFiniteOrder (QType S) :=
  Fintype.toLocallyFiniteOrder

/-- `x ≺_Q y` is the strict Apéry order. -/
lemma Qlt_iff {S : NS} (x y : QType S) :
    x < y ↔ Qle S x y ∧ x ≠ y := by
  constructor
  · intro h
    exact ⟨le_of_lt h, ne_of_lt h⟩
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle hne

lemma Qle_iff_sub_mem {S : NS} {x y : QType S} (hxy : x.1 ≤ y.1) :
    Qle S x y ↔ y.1 - x.1 ∈ S := SLe_iff_sub_mem hxy

/-- `Q(S)` has `m - 1` elements. -/
lemma Q_card (S : NS) : Fintype.card (QType S) = S.mult - 1 := by
  classical
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hcard : (S.apery.erase 0).card = S.apery.card - 1 :=
    Finset.card_erase_of_mem h0
  rw [S.apery_card] at hcard
  have e : QType S ≃ {x : ℕ // x ∈ S.apery.erase 0} :=
    { toFun := fun x => ⟨x.1, by
        rw [Finset.mem_erase]
        exact ⟨x.2.2, x.2.1⟩⟩
      invFun := fun x => ⟨x.1, by
        have hx := (Finset.mem_erase).1 x.2
        exact ⟨hx.2, hx.1⟩⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, hcard]

/-- Natural-number values of the elements of `Q(S)`. -/
lemma Q_val_pos {S : NS} (x : QType S) : 0 < x.1 :=
  Nat.pos_of_ne_zero x.2.2

lemma Q_val_mem {S : NS} (x : QType S) : x.1 ∈ S :=
  ((S.mem_apery).1 x.2.1).1

lemma Q_val_ge_mult {S : NS} (x : QType S) : S.mult ≤ x.1 := by
  have hmem := Q_val_mem x
  have hpos := Q_val_pos x
  exact S.mult_le hmem hpos

lemma Q_val_gt_mult {S : NS} (x : QType S) : S.mult < x.1 := by
  have hge := Q_val_ge_mult x
  refine lt_of_le_of_ne hge ?_
  intro heq
  have hxap : S.IsApery x.1 := (S.mem_apery).1 x.2.1
  rcases hxap.2 with hlt | hnot
  · omega
  · have hsub : x.1 - S.mult = 0 := by omega
    have h0 : (0 : ℕ) ∈ S := S.zero_mem
    exact hnot (hsub ▸ h0)

/-- Every nonzero Apéry element is below `c + m - 1`. -/
lemma Q_val_le_frob_add_mult {S : NS} (x : QType S) : x.1 ≤ S.frob + S.mult :=
  S.apery_le_frob_add_mult x.2.1

/-! ## The semigroup Möbius function `μ_S` -/

/-- The Möbius function of `(S, ≤_S)` at `(0,d)`, extended by `0` outside `S`. -/
def muS (S : NS) (d : ℕ) : ℤ :=
  Nat.strongRecOn (motive := fun _ => ℤ) d fun d ih =>
    if hd : d ∈ S then
      if d = 0 then 1 else
        -∑ z ∈ ((Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S)).attach,
            ih z.1 (Finset.mem_range.mp (Finset.mem_filter.mp z.2).1)
    else 0

lemma muS_eq_def (S : NS) (d : ℕ) :
    muS S d =
      if hd : d ∈ S then
        if d = 0 then 1 else
          -∑ z ∈ (Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S), muS S z
      else 0 := by
  unfold muS
  rw [Nat.strongRecOn_eq]
  by_cases hd : d ∈ S
  · simp only [dif_pos hd]
    by_cases hd0 : d = 0
    · simp [hd0]
    · simp only [ite_eq_right hd0]
      congr 1
      change (∑ x ∈ ((Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S)).attach,
        muS S x.1) =
        ∑ z ∈ (Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S), muS S z
      exact Finset.sum_attach _ (fun z => muS S z)
  · simp [hd]

lemma muS_zero (S : NS) : muS S 0 = 1 := by
  rw [muS_eq_def]
  have h0 : (0 : ℕ) ∈ S := S.zero_mem
  simp [h0]

lemma muS_of_not_mem {S : NS} {d : ℕ} (hd : d ∉ S) : muS S d = 0 := by
  rw [muS_eq_def]
  simp [hd]

lemma muS_eq_neg_sum_range {S : NS} {d : ℕ} (hd : d ∈ S) (hd0 : d ≠ 0) :
    muS S d = -∑ z ∈ (Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S), muS S z := by
  rw [muS_eq_def]
  simp [hd, hd0]

/-- The Möbius convolution identity on `(S, ≤_S)`: for `d ∈ S`,
`∑_{z ∈ S, z ≤_S d} μ_S z = δ_{0,d}`. -/
theorem muS_convolution {S : NS} {d : ℕ} (hd : d ∈ S) :
    ∑ z ∈ (Finset.range (d + 1)).filter (fun z => z ∈ S ∧ d - z ∈ S), muS S z =
      if d = 0 then 1 else 0 := by
  by_cases hd0 : d = 0
  · subst d
    have hf : (Finset.range 1).filter (fun z => z ∈ S ∧ 0 - z ∈ S) = {0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · intro h; subst z
        have h0 : (0 : ℕ) ∈ S := S.zero_mem
        simp [h0]
    rw [hf]
    simp [muS_zero]
  · rw [if_neg hd0]
    let F := (Finset.range (d + 1)).filter (fun z => z ∈ S ∧ d - z ∈ S)
    let G := (Finset.range d).filter (fun z => z ∈ S ∧ d - z ∈ S)
    have hdmem : d ∈ F := by
      have h0 : (0 : ℕ) ∈ S := S.zero_mem
      simp [F, hd, h0]
    have hGerase : F.erase d = G := by
      ext z
      simp only [F, G, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hzd, hzlt, hzS, hdzS⟩
        exact ⟨by omega, hzS, hdzS⟩
      · rintro ⟨hzlt, hzS, hdzS⟩
        exact ⟨by omega, by omega, hzS, hdzS⟩
    have hsumF : ∑ z ∈ F, muS S z = muS S d + ∑ z ∈ G, muS S z := by
      have h := Finset.sum_erase_add F (fun z => muS S z) hdmem
      rw [hGerase] at h
      rw [← h]
      ring
    have hrec := muS_eq_neg_sum_range (S := S) hd hd0
    rw [hsumF, hrec]
    ring

/-- The semigroup `μ_S` vanishes off `S` and `μ_S(0)=1`; its convolution with
`1_S` is the delta function. This packages the recurrence in the form used by
the Hilbert-series proof. -/
lemma muS_recursion_full (S : NS) (d : ℕ) :
    ∑ z ∈ Finset.range (d + 1), (if z ∈ S ∧ d - z ∈ S then muS S z else 0) =
      if d = 0 then 1 else 0 := by
  rw [← Finset.sum_filter]
  by_cases hd : d ∈ S
  · exact muS_convolution (S := S) hd
  · by_cases hd0 : d = 0
    · subst d
      have hf : (Finset.range 1).filter (fun z => z ∈ S ∧ 0 - z ∈ S) = {0} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; omega
        · intro h
          subst z
          have h0 : (0 : ℕ) ∈ S := S.zero_mem
          simp [h0]
      rw [hf]
      simp [muS_zero]
    · rw [ite_eq_right hd0]
      apply Finset.sum_eq_zero
      intro z hz
      have hmem := (Finset.mem_filter.mp hz)
      have hzle : z ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
      have hzS : z ∈ S := hmem.2.1
      have hdzS : d - z ∈ S := hmem.2.2
      exact False.elim (hd (by
        have hsum : z + (d - z) ∈ S.carrier := S.add_mem hzS hdzS
        rw [Nat.add_sub_cancel' hzle] at hsum
        exact hsum))

/-! ## The Apéry-poset Möbius function `μ_Q` -/

/-- The Möbius function of the Apéry poset `Q(S)`, using Mathlib's incidence
algebra on the finite poset `QType S`. -/
def muQ (S : NS) (x y : QType S) : ℤ := IncidenceAlgebra.mu ℤ x y

lemma muQ_self (S : NS) (x : QType S) : muQ S x x = 1 := by
  simp [muQ]

lemma muQ_eq_of_not_le {S : NS} {x y : QType S} (h : ¬ x ≤ y) : muQ S x y = 0 := by
  exact IncidenceAlgebra.apply_eq_zero_of_not_le h (IncidenceAlgebra.mu ℤ)

lemma muQ_eq_neg_sum_Ico {S : NS} {x y : QType S} (hxy : x ≠ y) :
    muQ S x y = -∑ z ∈ Finset.Ico x y, muQ S x z := by
  exact IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy

lemma muQ_sum_Icc_right {S : NS} (x y : QType S) :
    ∑ z ∈ Finset.Icc x y, muQ S x z = if x = y then 1 else 0 := by
  simpa [muQ] using IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) x y

lemma muQ_sum_Icc_left {S : NS} (x y : QType S) :
    ∑ z ∈ Finset.Icc x y, muQ S z y = if x = y then 1 else 0 := by
  simpa [muQ] using IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) x y

lemma muQ_zeta_mul (S : NS) :
    (IncidenceAlgebra.zeta ℤ : IncidenceAlgebra ℤ (QType S)) *
      IncidenceAlgebra.mu ℤ = 1 := by
  exact IncidenceAlgebra.zeta_mul_mu (𝕜 := ℤ) (α := QType S)

lemma muQ_mul_zeta (S : NS) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (QType S)) *
      IncidenceAlgebra.zeta ℤ = 1 := by
  exact IncidenceAlgebra.mu_mul_zeta ℤ (QType S)

end

end Paper16
end NumericalSemigroup
