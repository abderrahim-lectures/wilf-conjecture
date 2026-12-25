import NSFormal.Core

/-!
# Apéry set, Apéry representatives, Kunz coordinates and Apéry quotients

This module develops the Apéry-set layer on top of `NSFormal/Core.lean` and
TauCeti's `AddSubmonoid.aperySet` API.

Main results:

* `mem_X_iff`, `X_coe_eq_aperySet`: `X S` is TauCeti's `S.aperySet (mult S)` as a finset.
* `bijOn_mod_X`: reduction modulo `mult S` is a bijection from `X S` onto `{0, …, m-1}`.
* `card_X`: `|X S| = mult S`.
* `aperyRep_mem_aperySet`, `aperyRep_modEq`, `aperyRep_mod`, `aperyRep_mem_X`,
  `aperyRep_unique`, `eq_aperyRep_iff`: the chosen Apéry representative of a residue.
* `aperyRep_eq_mul_kunz_add`: `w_i = m k_i + i`.
* `aperyQuotient_eq_kunz`: the Apéry quotient `⌊w_i/m⌋` equals the Kunz coordinate `k_i`.
* `X_eq_image_aperyRep`, `X_eq_image_kunz`, `mem_X_iff_exists_kunz`:
  reconstruction of `X` from the Apéry representatives / Kunz coordinates.
* `kunz_add_le`, `kunz_add_le_wrap`: the Kunz inequalities.
-/

namespace NSFormal

open AddSubmonoid

variable (S : AddSubmonoid ℕ)

/-! ## The Apéry set as a finset -/

/-- For a numerical semigroup, the Apéry set with respect to the multiplicity is finite. -/
theorem finite_aperySet_mult (hS : S.IsNumericalSemigroup) :
    (S.aperySet (mult S)).Finite :=
  finite_aperySet (numericalMultiplicity_mem hS)

/-- `X S` is the `Finset` version of TauCeti's Apéry set `S.aperySet (mult S)`. -/
theorem X_eq_toFinset (hS : S.IsNumericalSemigroup) :
    X S = (finite_aperySet_mult S hS).toFinset := by
  unfold X
  exact dite_eq_left (finite_aperySet_mult S hS)

/-- Membership in `X S` is membership in the Apéry set with respect to the multiplicity. -/
theorem mem_X_iff (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ X S ↔ x ∈ S.aperySet (mult S) := by
  have hfin := finite_aperySet_mult S hS
  unfold X
  rw [dite_eq_left hfin]
  exact hfin.mem_toFinset

/-- Coercion of `X S` to a set is the Apéry set. -/
theorem X_coe_eq_aperySet (hS : S.IsNumericalSemigroup) :
    ((X S : Finset ℕ) : Set ℕ) = S.aperySet (mult S) := by
  ext x
  exact mem_X_iff S hS

/-- Reduction modulo the multiplicity is a bijection from `X S` onto `{0, …, m-1}`. -/
theorem bijOn_mod_X (hS : S.IsNumericalSemigroup) :
    Set.BijOn (fun x : ℕ => x % mult S) ((X S : Finset ℕ) : Set ℕ) (Set.Iio (mult S)) := by
  rw [X_coe_eq_aperySet S hS]
  exact hS.bijOn_mod_aperySet (numericalMultiplicity_mem hS)

/-- The Apéry set has exactly `mult S` elements (TauCeti's `ncard_aperySet`). -/
theorem card_X (hS : S.IsNumericalSemigroup) : (X S).card = mult S := by
  have hbij := bijOn_mod_X S hS
  have hn := hbij.ncard_eq
  rw [Set.ncard_coe_finset, Set.ncard_Iio_nat] at hn
  exact hn

/-! ## The Apéry representatives `w_i` -/

/-- The chosen Apéry representative `w_i` lies in the Apéry set. -/
theorem aperyRep_mem_aperySet (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyRep S hS i ∈ S.aperySet (mult S) := by
  unfold aperyRep
  exact (Classical.choose_spec
    (hS.exists_mem_aperySet_modEq (n := mult S)
      (numericalMultiplicity_pos hS).ne' i.1)).1

/-- The chosen Apéry representative `w_i` is congruent to `i` modulo the multiplicity. -/
theorem aperyRep_modEq (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyRep S hS i ≡ i.1 [MOD mult S] := by
  unfold aperyRep
  exact (Classical.choose_spec
    (hS.exists_mem_aperySet_modEq (n := mult S)
      (numericalMultiplicity_pos hS).ne' i.1)).2

/-- The residue of `w_i` modulo the multiplicity is `i`. -/
theorem aperyRep_mod (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyRep S hS i % mult S = i.1 := by
  have h : aperyRep S hS i % mult S = i.1 % mult S := aperyRep_modEq S hS i
  rw [Nat.mod_eq_of_lt i.2] at h
  exact h

/-- The Apéry representative `w_i` belongs to the finset `X S`. -/
theorem aperyRep_mem_X (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyRep S hS i ∈ X S :=
  (mem_X_iff S hS).mpr (aperyRep_mem_aperySet S hS i)

/-- Uniqueness of the Apéry representative in `X S`: an element of `X S` with residue `i`
is `w_i`. -/
theorem aperyRep_unique (hS : S.IsNumericalSemigroup) {i : Fin (mult S)} {w : ℕ}
    (hwX : w ∈ X S) (hwmod : w % mult S = i.1) :
    w = aperyRep S hS i := by
  have hw : w ∈ S.aperySet (mult S) := (mem_X_iff S hS).mp hwX
  have hrep : aperyRep S hS i ∈ S.aperySet (mult S) := aperyRep_mem_aperySet S hS i
  apply eq_of_mem_aperySet_of_modEq (n := mult S) (numericalMultiplicity_mem hS) hw hrep
  change w % mult S = aperyRep S hS i % mult S
  rw [hwmod, aperyRep_mod S hS i]

/-- Uniqueness of the Apéry representative in the full Apéry set. -/
theorem aperyRep_unique_aperySet (hS : S.IsNumericalSemigroup) {i : Fin (mult S)} {w : ℕ}
    (hw : w ∈ S.aperySet (mult S)) (hwmod : w % mult S = i.1) :
    w = aperyRep S hS i :=
  aperyRep_unique S hS ((mem_X_iff S hS).mpr hw) hwmod

/-- On `X S`, `aperyRep` is a right inverse of reduction modulo the multiplicity. -/
theorem aperyRep_mod_self (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ X S) :
    aperyRep S hS ⟨x % mult S, Nat.mod_lt x (numericalMultiplicity_pos hS)⟩ = x :=
  (aperyRep_unique S hS hx rfl).symm

/-- An element of `X S` equals `w_i` exactly when its residue is `i`. -/
theorem eq_aperyRep_iff (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) {w : ℕ}
    (hwX : w ∈ X S) :
    w = aperyRep S hS i ↔ w % mult S = i.1 := by
  constructor
  · intro h
    rw [h]
    exact aperyRep_mod S hS i
  · intro h
    exact aperyRep_unique S hS hwX h

/-! ## The quotient `w_i / m` and the Kunz coordinate -/

/-- Division identity for `w_i`: `w_i = m * ⌊w_i / m⌋ + i`. -/
theorem aperyRep_eq_mul_aperyQuotient_add (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyRep S hS i = mult S * aperyQuotient S hS i + i.1 := by
  have h := Nat.div_add_mod (aperyRep S hS i) (mult S)
  rw [aperyRep_mod S hS i] at h
  unfold aperyQuotient
  exact h.symm

/-- The Apéry quotient `⌊w_i / m⌋` equals the Kunz coordinate `k_i = (w_i - i) / m`. -/
theorem aperyQuotient_eq_kunz (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyQuotient S hS i = kunz S hS i := by
  have hw := aperyRep_eq_mul_aperyQuotient_add S hS i
  have hsub : aperyRep S hS i - i.1 = mult S * aperyQuotient S hS i := by
    rw [hw]
    exact Nat.add_sub_cancel _ _
  unfold kunz
  rw [hsub]
  exact (Nat.mul_div_cancel_left (aperyQuotient S hS i) (numericalMultiplicity_pos hS)).symm

/-- Symmetric form: `k_i = ⌊w_i / m⌋`. -/
theorem kunz_eq_aperyQuotient (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    kunz S hS i = aperyQuotient S hS i :=
  (aperyQuotient_eq_kunz S hS i).symm

/-- The fundamental Apéry/Kunz representation `w_i = m k_i + i`. -/
theorem aperyRep_eq_mul_kunz_add (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    aperyRep S hS i = mult S * kunz S hS i + i.1 := by
  rw [← aperyQuotient_eq_kunz S hS i]
  exact aperyRep_eq_mul_aperyQuotient_add S hS i

/-- The Apéry representative dominates its residue class label, `i ≤ w_i`. -/
theorem le_aperyRep (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    i.1 ≤ aperyRep S hS i := by
  rw [aperyRep_eq_mul_kunz_add S hS i]
  exact Nat.le_add_left i.1 (mult S * kunz S hS i)

/-- Kunz coordinates are nonnegative (they are natural numbers). -/
theorem kunz_nonneg (hS : S.IsNumericalSemigroup) (i : Fin (mult S)) :
    0 ≤ kunz S hS i :=
  Nat.zero_le _

/-- A nonzero residue class has a positive Kunz coordinate: `1 ≤ k_i` for `i ≠ 0`. -/
theorem kunz_pos_of_ne_zero (hS : S.IsNumericalSemigroup) {i : Fin (mult S)}
    (hi : i.1 ≠ 0) : 0 < kunz S hS i := by
  rcases Nat.eq_zero_or_pos (kunz S hS i) with hk | hk
  · exfalso
    have hw : aperyRep S hS i = i.1 := by
      rw [aperyRep_eq_mul_kunz_add S hS i, hk, Nat.mul_zero, Nat.zero_add]
    have hmem : i.1 ∈ S := by
      rw [← hw]
      exact (aperyRep_mem_aperySet S hS i).1
    have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi
    have hle : mult S ≤ i.1 := numericalMultiplicity_le hmem hpos
    exact Nat.not_lt_of_ge hle i.2
  · exact hk

/-- The Apéry representative of the zero residue class is `0`. -/
theorem aperyRep_zero (hS : S.IsNumericalSemigroup) :
    aperyRep S hS ⟨0, numericalMultiplicity_pos hS⟩ = 0 := by
  have h0X : 0 ∈ X S := by
    rw [mem_X_iff S hS]
    exact zero_mem_aperySet (numericalMultiplicity_pos hS).ne'
  have h := aperyRep_unique S hS (i := ⟨0, numericalMultiplicity_pos hS⟩) h0X
    (Nat.zero_mod (mult S))
  exact h.symm

/-- The zero-th Kunz coordinate is zero. -/
theorem kunz_zero (hS : S.IsNumericalSemigroup) :
    kunz S hS ⟨0, numericalMultiplicity_pos hS⟩ = 0 := by
  unfold kunz
  rw [aperyRep_zero S hS]
  exact Nat.zero_div (mult S)

/-- The map `i ↦ w_i` from residues to the Apéry set is injective. -/
theorem aperyRep_injective (hS : S.IsNumericalSemigroup) :
    Function.Injective (aperyRep S hS) := by
  intro i j hij
  apply Fin.ext
  have hi := aperyRep_mod S hS i
  have hj := aperyRep_mod S hS j
  rw [← hi, ← hj, hij]

/-! ## Reconstruction of `X` from the Apéry representatives and Kunz coordinates -/

/-- Every element of `X S` is some `w_i`. -/
theorem X_eq_image_aperyRep (hS : S.IsNumericalSemigroup) :
    X S = Finset.univ.image (fun i : Fin (mult S) => aperyRep S hS i) := by
  ext x
  constructor
  · intro hx
    let i : Fin (mult S) := ⟨x % mult S, Nat.mod_lt x (numericalMultiplicity_pos hS)⟩
    have hxeq : x = aperyRep S hS i := aperyRep_unique S hS hx rfl
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hxeq.symm⟩
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact aperyRep_mem_X S hS i

/-- Reconstruction of the Apéry set from the Kunz coordinates:
`X = {m k_i + i : i ∈ {0, …, m-1}}`. -/
theorem X_eq_image_kunz (hS : S.IsNumericalSemigroup) :
    X S = Finset.univ.image (fun i : Fin (mult S) =>
      mult S * kunz S hS i + i.1) := by
  rw [X_eq_image_aperyRep S hS]
  congr 1
  funext i
  exact aperyRep_eq_mul_kunz_add S hS i

/-- Membership form of the reconstruction of `X` from Kunz coordinates. -/
theorem mem_X_iff_exists_kunz (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ X S ↔ ∃ i : Fin (mult S), x = mult S * kunz S hS i + i.1 := by
  rw [X_eq_image_kunz S hS]
  constructor
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-! ## Kunz inequalities -/

/-- The sum of two Apéry representatives dominates the representative of its residue class:
`w_{(i+j) mod m} ≤ w_i + w_j`. -/
theorem aperyRep_mod_add_le (hS : S.IsNumericalSemigroup) (i j : Fin (mult S)) :
    aperyRep S hS ⟨(i.1 + j.1) % mult S, Nat.mod_lt _ (numericalMultiplicity_pos hS)⟩ ≤
      aperyRep S hS i + aperyRep S hS j := by
  have hn : mult S ∈ S := numericalMultiplicity_mem hS
  have hwr : aperyRep S hS ⟨(i.1 + j.1) % mult S,
      Nat.mod_lt _ (numericalMultiplicity_pos hS)⟩ ∈ S.aperySet (mult S) :=
    aperyRep_mem_aperySet S hS _
  have hsum : aperyRep S hS i + aperyRep S hS j ∈ S :=
    S.add_mem (aperyRep_mem_aperySet S hS i).1 (aperyRep_mem_aperySet S hS j).1
  apply le_of_mem_aperySet_of_modEq hn hwr hsum
  have h1 : aperyRep S hS i + aperyRep S hS j ≡ i.1 + j.1 [MOD mult S] :=
    (aperyRep_modEq S hS i).add (aperyRep_modEq S hS j)
  have h2 : i.1 + j.1 ≡ (i.1 + j.1) % mult S [MOD mult S] :=
    (Nat.mod_modEq (i.1 + j.1) (mult S)).symm
  have h3 : aperyRep S hS ⟨(i.1 + j.1) % mult S,
      Nat.mod_lt _ (numericalMultiplicity_pos hS)⟩
      ≡ (i.1 + j.1) % mult S [MOD mult S] :=
    aperyRep_modEq S hS _
  exact h3.trans (h2.symm.trans h1.symm)

/-- Arithmetic rearrangement of the Apéry/Kunz representation of `w_i + w_j`. -/
theorem aperyRep_add_arith (hS : S.IsNumericalSemigroup) (i j : Fin (mult S)) :
    (mult S * kunz S hS i + i.1) + (mult S * kunz S hS j + j.1) =
      mult S * (kunz S hS i + kunz S hS j) + (i.1 + j.1) := by
  calc
    (mult S * kunz S hS i + i.1) + (mult S * kunz S hS j + j.1)
        = (mult S * kunz S hS i + mult S * kunz S hS j) + (i.1 + j.1) :=
          Nat.add_add_add_comm _ _ _ _
    _ = mult S * (kunz S hS i + kunz S hS j) + (i.1 + j.1) := by
          rw [← Nat.mul_add]

/-- Arithmetic rearrangement `m K + (r + m) = m (K + 1) + r`. -/
theorem mul_add_add_sub_cancel (m K r : ℕ) :
    m * K + (r + m) = m * (K + 1) + r := by
  calc
    m * K + (r + m) = m * K + (m + r) := by rw [Nat.add_comm r m]
    _ = (m * K + m) + r := (Nat.add_assoc (m * K) m r).symm
    _ = m * (K + 1) + r := by rw [Nat.mul_add m K 1, Nat.mul_one m]

/-- Kunz inequality in the non-wrapping case: `k_{i+j} ≤ k_i + k_j` when `i + j < m`. -/
theorem kunz_add_le (hS : S.IsNumericalSemigroup) (i j : Fin (mult S))
    (h : i.1 + j.1 < mult S) :
    kunz S hS ⟨i.1 + j.1, h⟩ ≤ kunz S hS i + kunz S hS j := by
  have hle := aperyRep_mod_add_le S hS i j
  have hidx : (⟨(i.1 + j.1) % mult S, Nat.mod_lt _ (numericalMultiplicity_pos hS)⟩
      : Fin (mult S)) = ⟨i.1 + j.1, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  rw [hidx] at hle
  rw [aperyRep_eq_mul_kunz_add S hS ⟨i.1 + j.1, h⟩,
      aperyRep_eq_mul_kunz_add S hS i,
      aperyRep_eq_mul_kunz_add S hS j] at hle
  rw [aperyRep_add_arith S hS i j] at hle
  have hcancel : mult S * kunz S hS ⟨i.1 + j.1, h⟩ ≤
      mult S * (kunz S hS i + kunz S hS j) :=
    (Nat.add_le_add_iff_right (n := i.1 + j.1)).mp hle
  exact Nat.le_of_mul_le_mul_left hcancel (numericalMultiplicity_pos hS)

/-- Kunz inequality in the wrapping case: `k_{i+j-m} ≤ k_i + k_j + 1` when `m ≤ i + j`. -/
theorem kunz_add_le_wrap (hS : S.IsNumericalSemigroup) (i j : Fin (mult S))
    (h : mult S ≤ i.1 + j.1) :
    kunz S hS ⟨i.1 + j.1 - mult S,
      Nat.sub_lt_left_of_lt_add h (Nat.add_lt_add i.2 j.2)⟩ ≤
      kunz S hS i + kunz S hS j + 1 := by
  have hle := aperyRep_mod_add_le S hS i j
  have hlt : i.1 + j.1 - mult S < mult S :=
    Nat.sub_lt_left_of_lt_add h (Nat.add_lt_add i.2 j.2)
  have hmod : (i.1 + j.1) % mult S = i.1 + j.1 - mult S := by
    rw [Nat.mod_eq_sub_mod h]
    exact Nat.mod_eq_of_lt hlt
  have hidx : (⟨(i.1 + j.1) % mult S, Nat.mod_lt _ (numericalMultiplicity_pos hS)⟩
      : Fin (mult S)) = ⟨i.1 + j.1 - mult S, hlt⟩ := Fin.ext hmod
  rw [hidx] at hle
  rw [aperyRep_eq_mul_kunz_add S hS ⟨i.1 + j.1 - mult S, hlt⟩,
      aperyRep_eq_mul_kunz_add S hS i,
      aperyRep_eq_mul_kunz_add S hS j] at hle
  rw [aperyRep_add_arith S hS i j] at hle
  have hrhs : mult S * (kunz S hS i + kunz S hS j) + (i.1 + j.1) =
      mult S * (kunz S hS i + kunz S hS j + 1) + (i.1 + j.1 - mult S) := by
    calc
      mult S * (kunz S hS i + kunz S hS j) + (i.1 + j.1)
          = mult S * (kunz S hS i + kunz S hS j) +
              ((i.1 + j.1 - mult S) + mult S) := by
                rw [Nat.sub_add_cancel h]
      _ = mult S * (kunz S hS i + kunz S hS j + 1) + (i.1 + j.1 - mult S) :=
            mul_add_add_sub_cancel (mult S) (kunz S hS i + kunz S hS j)
              (i.1 + j.1 - mult S)
  rw [hrhs] at hle
  have hcancel : mult S * kunz S hS ⟨i.1 + j.1 - mult S, hlt⟩ ≤
      mult S * (kunz S hS i + kunz S hS j + 1) :=
    (Nat.add_le_add_iff_right (n := i.1 + j.1 - mult S)).mp hle
  exact Nat.le_of_mul_le_mul_left hcancel (numericalMultiplicity_pos hS)

end NSFormal
