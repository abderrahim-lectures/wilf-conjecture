import Mathlib
import TauCeti.NumberTheory.NumericalSemigroup.Apery

/-!
# Kunz coordinates of a numerical semigroup

For a numerical semigroup `S : AddSubmonoid ℕ` with multiplicity `m` and
residue `r`, let `w r` be the unique element of the Apéry set `S.aperySet m`
with `w r ≡ r [MOD m]` (TauCeti:
`IsNumericalSemigroup.exists_mem_aperySet_modEq`). The Kunz coordinate of `r`
is `k r = w r / m`, so `w r = (r % m) + m * k r`.

This file builds on Mathlib's `AddSubmonoid`, `Nat.ModEq` and TauCeti's
`AddSubmonoid.IsNumericalSemigroup`, `aperySet` and its API. It proves:

* `aperyElem_eq`: `w r = r % m + m * k r`;
* `mem_iff_kunz_le`: `n ∈ S ↔ n % m + m * k (n % m) ≤ n` (reconstruction);
* `kunz_zero`: `k r = 0` when `m ∣ r`;
* `one_le_kunz`: `1 ≤ k r` when `r % m ≠ 0` and `m` is the least positive
  element of `S`;
* `kunz_add_le`: `k (i + j) ≤ k i + k j` for `i, j < m` with `i + j < m`;
* `kunz_add_carry`: `k (i + j - m) ≤ k i + k j + 1` for `i, j < m` with
  `m ≤ i + j`;
* `kunz_injective`: two numerical semigroups with the same multiplicity and
  the same Kunz coordinates are equal.
-/

namespace AddSubmonoid
namespace Kunz

variable {S : AddSubmonoid ℕ}

/-- The Apéry element of `S` with respect to `m` in the residue class of `r`. -/
noncomputable def aperyElem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ)
    (hm : m ≠ 0) (r : ℕ) : ℕ :=
  Classical.choose (hS.exists_mem_aperySet_modEq hm r)

lemma aperyElem_mem (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (r : ℕ) : aperyElem S hS m hm r ∈ S.aperySet m :=
  (Classical.choose_spec (hS.exists_mem_aperySet_modEq hm r)).1

lemma aperyElem_modEq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (r : ℕ) : aperyElem S hS m hm r ≡ r [MOD m] :=
  (Classical.choose_spec (hS.exists_mem_aperySet_modEq hm r)).2

lemma aperyElem_mod (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (r : ℕ) : aperyElem S hS m hm r % m = r % m :=
  aperyElem_modEq S hS m hm r

/-- The Kunz coordinate of the residue class of `r`. -/
noncomputable def kunz (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (r : ℕ) : ℕ :=
  aperyElem S hS m hm r / m

/-- The Apéry element in the residue class of `r` is `r % m + m * k r`. -/
lemma aperyElem_eq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (r : ℕ) : aperyElem S hS m hm r = r % m + m * kunz S hS m hm r := by
  have hmod : aperyElem S hS m hm r % m = r % m := aperyElem_mod S hS m hm r
  calc
    aperyElem S hS m hm r
        = aperyElem S hS m hm r % m + m * (aperyElem S hS m hm r / m) :=
          (Nat.mod_add_div _ _).symm
    _ = r % m + m * kunz S hS m hm r := by rw [hmod, kunz]

/-- `n ∈ S` iff the Apéry element of its residue class modulo `m` is at most `n`. -/
theorem mem_iff_aperyElem_le (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ)
    (hm : m ≠ 0) (hmS : m ∈ S) (n : ℕ) :
    n ∈ S ↔ aperyElem S hS m hm (n % m) ≤ n := by
  have hmod : aperyElem S hS m hm (n % m) ≡ n [MOD m] :=
    (aperyElem_modEq S hS m hm (n % m)).trans (Nat.mod_modEq n m)
  exact mem_iff_le_of_mem_aperySet_of_modEq hmS (aperyElem_mem S hS m hm (n % m)) hmod

/-- Reconstruction from Kunz coordinates:
`n ∈ S ↔ n % m + m * k (n % m) ≤ n`. -/
theorem mem_iff_kunz_le (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ)
    (hm : m ≠ 0) (hmS : m ∈ S) (n : ℕ) :
    n ∈ S ↔ n % m + m * kunz S hS m hm (n % m) ≤ n := by
  rw [mem_iff_aperyElem_le S hS m hm hmS n, aperyElem_eq S hS m hm (n % m), Nat.mod_mod]

/-- The Kunz coordinate of a multiple of `m` is zero. -/
theorem kunz_zero (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (hmS : m ∈ S) (r : ℕ) (hr : r % m = 0) : kunz S hS m hm r = 0 := by
  have hzero : (0 : ℕ) ∈ S.aperySet m := zero_mem_aperySet hm
  have hmod : aperyElem S hS m hm r ≡ (0 : ℕ) [MOD m] := by
    show aperyElem S hS m hm r % m = (0 : ℕ) % m
    rw [aperyElem_mod S hS m hm r, hr, Nat.zero_mod]
  have heq : aperyElem S hS m hm r = 0 :=
    eq_of_mem_aperySet_of_modEq hmS (aperyElem_mem S hS m hm r) hzero hmod
  simp [kunz, heq]

/-- If `m` is the multiplicity of `S` and `r % m ≠ 0`, then `k r ≥ 1`. -/
theorem one_le_kunz (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (_hmS : m ∈ S) (hmin : ∀ x ∈ S, x = 0 ∨ m ≤ x) (r : ℕ) (hr : r % m ≠ 0) :
    1 ≤ kunz S hS m hm r := by
  have hmem : aperyElem S hS m hm r ∈ S := (aperyElem_mem S hS m hm r).1
  have hne : aperyElem S hS m hm r ≠ 0 := by
    intro h0
    apply hr
    rw [← aperyElem_mod S hS m hm r, h0, Nat.zero_mod]
  have hge : m ≤ aperyElem S hS m hm r := (hmin _ hmem).resolve_left hne
  rw [kunz, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm)]
  simpa [Nat.mul_comm] using hge

/-- First Kunz inequality: for `i, j < m` with `i + j < m`, `k (i + j) ≤ k i + k j`. -/
theorem kunz_add_le (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (hmS : m ∈ S) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i + j < m) :
    kunz S hS m hm (i + j) ≤ kunz S hS m hm i + kunz S hS m hm j := by
  have hmem : aperyElem S hS m hm i + aperyElem S hS m hm j ∈ S :=
    S.add_mem (aperyElem_mem S hS m hm i).1 (aperyElem_mem S hS m hm j).1
  have hmod : aperyElem S hS m hm (i + j) ≡
      aperyElem S hS m hm i + aperyElem S hS m hm j [MOD m] :=
    (aperyElem_modEq S hS m hm (i + j)).trans
      ((aperyElem_modEq S hS m hm i).add (aperyElem_modEq S hS m hm j)).symm
  have hle : aperyElem S hS m hm (i + j) ≤
      aperyElem S hS m hm i + aperyElem S hS m hm j :=
    le_of_mem_aperySet_of_modEq hmS (aperyElem_mem S hS m hm (i + j)) hmem hmod
  rw [aperyElem_eq S hS m hm (i + j), aperyElem_eq S hS m hm i, aperyElem_eq S hS m hm j,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hij] at hle
  have hcancel : m * kunz S hS m hm (i + j) ≤
      m * (kunz S hS m hm i + kunz S hS m hm j) := by
    rw [Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.pos_of_ne_zero hm)

/-- Second Kunz inequality: for `i, j < m` with `m ≤ i + j`,
`k (i + j - m) ≤ k i + k j + 1`. -/
theorem kunz_add_carry (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0)
    (hmS : m ∈ S) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : m ≤ i + j) :
    kunz S hS m hm (i + j - m) ≤ kunz S hS m hm i + kunz S hS m hm j + 1 := by
  have hmem : aperyElem S hS m hm i + aperyElem S hS m hm j ∈ S :=
    S.add_mem (aperyElem_mem S hS m hm i).1 (aperyElem_mem S hS m hm j).1
  have hcong : i + j - m ≡ i + j [MOD m] := by
    rw [Nat.modEq_iff_dvd' (by omega : i + j - m ≤ i + j)]
    exact ⟨1, by omega⟩
  have hmod : aperyElem S hS m hm (i + j - m) ≡
      aperyElem S hS m hm i + aperyElem S hS m hm j [MOD m] :=
    (aperyElem_modEq S hS m hm (i + j - m)).trans
      (hcong.trans ((aperyElem_modEq S hS m hm i).add (aperyElem_modEq S hS m hm j)).symm)
  have hle : aperyElem S hS m hm (i + j - m) ≤
      aperyElem S hS m hm i + aperyElem S hS m hm j :=
    le_of_mem_aperySet_of_modEq hmS (aperyElem_mem S hS m hm (i + j - m)) hmem hmod
  have hlt : i + j - m < m := by omega
  rw [aperyElem_eq S hS m hm (i + j - m), aperyElem_eq S hS m hm i, aperyElem_eq S hS m hm j,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hlt] at hle
  have hcancel : m * kunz S hS m hm (i + j - m) ≤
      m * (kunz S hS m hm i + kunz S hS m hm j + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.pos_of_ne_zero hm)

/-- Kunz coordinates determine the semigroup: if two numerical semigroups have
the same multiplicity `m` and the same Kunz coordinates, they are equal. -/
theorem kunz_injective {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hT : T.IsNumericalSemigroup) (m : ℕ) (hm : m ≠ 0) (hmS : m ∈ S) (hmT : m ∈ T)
    (h : ∀ r, kunz S hS m hm r = kunz T hT m hm r) : S = T := by
  ext n
  rw [mem_iff_kunz_le S hS m hm hmS n, mem_iff_kunz_le T hT m hm hmT n, h (n % m)]

end Kunz
end AddSubmonoid
