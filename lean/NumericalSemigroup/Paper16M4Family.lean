import NumericalSemigroup.Paper16M4DepthTwoNS

open NumericalSemigroup
open NumericalSemigroup.Paper30Census

namespace Paper16

/-- The first-level residues in `prop:depth2`, with `m = a+b+1`. -/
def familyU (a : ℕ) : Finset ℕ := Finset.Icc 1 a

lemma family_hm {a b : ℕ} (ha : 0 < a) : 2 ≤ a + b + 1 := by omega
lemma family_hN {a b : ℕ} (ha : 0 < a) : 0 < a + b := by omega
lemma family_hNU (a b : ℕ) (hb : 0 < b) : a + b ∉ familyU a := by
  simp [familyU]
  omega

/-- The semigroup `S_{m,b}` in `prop:depth2`, parameterized by `a,b`. -/
noncomputable def familyNS (a b : ℕ) (ha : 0 < a) : NS :=
  depthTwoNS (a + b) 0 (familyU a) (family_hm (b := b) ha)

lemma familyNS_mult (a b : ℕ) (ha : 0 < a) : (familyNS a b ha).mult = a + b + 1 := by
  exact depthTwoNS_mult _ _ _ _

lemma familyNS_conductor (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (familyNS a b ha).conductor = 2 * (a + b + 1) := by
  have h := depthTwoNS_conductor (a + b) 0 (familyU a) (family_hm (b := b) ha)
    (family_hN (b := b) ha) (family_hNU a b hb)
  simpa only [familyNS, Nat.add_zero, Nat.sub_zero] using h

lemma familyNS_q (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (familyNS a b ha).q = 2 := by
  exact depthTwoNS_q _ _ _ _ (family_hN (b := b) ha) (family_hNU a b hb)

lemma familyNS_rho (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (familyNS a b ha).rho = 0 := by
  exact depthTwoNS_rho _ _ _ _ (family_hN (b := b) ha) (family_hNU a b hb)

lemma familyX_of_lt {a b r : ℕ} (hr0 : r ≠ 0) (hr : r < a + b + 1) :
    depthTwoX (a + b) (familyU a) r = if r ≤ a then 1 else 2 := by
  by_cases hra : r ≤ a
  · have hmem : r ∈ familyU a := by simp [familyU, show 1 ≤ r by omega, hra]
    simp [depthTwoX, hr0, hmem, hra]
  · have hmem : r ∉ familyU a := by simp [familyU, hra]
    have hrN : r ≤ a + b := by omega
    simp [depthTwoX, hr0, hmem, hra, hrN]

lemma mem_apery_iff_exists_rep (S : NS) {x : ℕ} :
    x ∈ S.apery ↔ ∃ r : Fin S.mult, S.aperyRep r = x := by
  constructor
  · intro hx
    let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
    exact ⟨r, (S.eq_aperyRep_of_mem_apery hx).symm⟩
  · rintro ⟨r, rfl⟩
    exact S.mem_apery.mpr (S.aperyRep_apery r)

/-- The displayed Apéry set of `S_{m,b}`. -/
def familyApery (a b : ℕ) : Finset ℕ :=
  insert 0 ((Finset.Icc 1 a).image (fun i => (a + b + 1) + i) ∪
    (Finset.Icc 1 b).image (fun j => 2 * (a + b + 1) + a + j))

/-- `prop:depth2`: exact Apéry set of the two-level family. -/
theorem familyNS_apery (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (familyNS a b ha).apery = familyApery a b := by
  let S := familyNS a b ha
  ext x
  rw [mem_apery_iff_exists_rep]
  simp only [familyApery, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨r, hrep⟩
    have hrlt : r.1 < a + b + 1 :=
      lt_of_lt_of_eq r.2 (familyNS_mult a b ha)
    have hrep' := depthTwoNS_aperyRep_of_lt (a + b) 0 (familyU a)
      (family_hm (b := b) ha) hrlt
    have hrfin : (⟨r.1, by rw [depthTwoNS_mult]; exact hrlt⟩ :
        Fin (depthTwoNS (a + b) 0 (familyU a) (family_hm (b := b) ha)).mult) = r :=
      Fin.ext rfl
    have hrep'' : S.aperyRep r = r.1 + (a + b + 1) * depthTwoX (a + b) (familyU a) r.1 := by
      rw [← hrfin]
      simpa only [S, familyNS, Nat.add_zero] using hrep'
    rw [hrep''] at hrep
    by_cases hr0 : r.1 = 0
    · left
      simp [hr0] at hrep
      exact hrep.symm
    right
    rw [familyX_of_lt hr0 hrlt] at hrep
    by_cases hra : r.1 ≤ a
    · left
      refine ⟨r.1, ⟨by omega, hra⟩, ?_⟩
      simp [hra] at hrep
      omega
    · right
      refine ⟨r.1 - a, ⟨by omega, by omega⟩, ?_⟩
      simp [hra] at hrep
      omega
  · intro hx
    rcases hx with hx | hx
    · subst x
      let r : Fin S.mult := ⟨0, by rw [familyNS_mult]; omega⟩
      refine ⟨r, ?_⟩
      have hrep := depthTwoNS_aperyRep_of_lt (a + b) 0 (familyU a)
        (family_hm (b := b) ha) (show 0 < a + b + 1 by omega)
      change S.aperyRep r = 0
      simpa only [S, familyNS, r, Nat.add_zero, depthTwoX_zero, mul_zero, add_zero] using hrep
    rcases hx with hx | hx
    · rcases hx with ⟨i, ⟨hi1, hia⟩, rfl⟩
      let r : Fin S.mult := ⟨i, by rw [familyNS_mult]; omega⟩
      refine ⟨r, ?_⟩
      have hrep := depthTwoNS_aperyRep_of_lt (a + b) 0 (familyU a)
        (family_hm (b := b) ha) (show i < a + b + 1 by omega)
      change S.aperyRep r = _
      have hrepS : S.aperyRep r = i + (a + b + 1) * depthTwoX (a + b) (familyU a) i := by
        simpa only [S, familyNS, r, Nat.add_zero] using hrep
      rw [hrepS, familyX_of_lt (by omega : i ≠ 0) (by omega)]
      simp [r, hia]
      ring
    · rcases hx with ⟨j, ⟨hj1, hjb⟩, rfl⟩
      let r : Fin S.mult := ⟨a + j, by rw [familyNS_mult]; omega⟩
      refine ⟨r, ?_⟩
      have hrep := depthTwoNS_aperyRep_of_lt (a + b) 0 (familyU a)
        (family_hm (b := b) ha) (show a + j < a + b + 1 by omega)
      change S.aperyRep r = _
      have hrepS : S.aperyRep r = a + j + (a + b + 1) * depthTwoX (a + b) (familyU a) (a + j) := by
        simpa only [S, familyNS, r, Nat.add_zero] using hrep
      rw [hrepS, familyX_of_lt (by omega : a + j ≠ 0) (by omega)]
      simp [r, show ¬a + j ≤ a by omega]
      ring

/-- Strict semigroup order on naturals. -/
def StrictSemigroupOrder (S : NS) (x y : ℕ) : Prop := x < y ∧ y - x ∈ S

/-- `prop:depth2comp`: comparability from level one to level two. -/
theorem family_comparability_iff (a b : ℕ) (ha : 0 < a) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 a) (hj : j ∈ Finset.Icc 1 b) :
    StrictSemigroupOrder (familyNS a b ha)
      ((a + b + 1) + i) (2 * (a + b + 1) + a + j) ↔ j ≤ i := by
  have hi' : 1 ≤ i ∧ i ≤ a := Finset.mem_Icc.mp hi
  have hj' : 1 ≤ j ∧ j ≤ b := Finset.mem_Icc.mp hj
  let m := a + b + 1
  let t := a + j - i
  have ht : t = a + j - i := rfl
  have htpos : 0 < t := by dsimp [t]; omega
  have htlt : t < a + b + 1 := by dsimp [t]; omega
  have hdiff : (2 * (a + b + 1) + a + j) - ((a + b + 1) + i) =
      (a + b + 1) + t := by dsimp [t]; omega
  unfold StrictSemigroupOrder
  rw [hdiff]
  have hlt : (a + b + 1) + i < 2 * (a + b + 1) + a + j := by omega
  simp only [hlt, true_and]
  change (a + b + 1) + t ∈ depthTwoNS (a + b) 0 (familyU a)
    (family_hm (b := b) ha) ↔ j ≤ i
  rw [mem_mult_add_depthTwoNS_iff (a + b) 0 (familyU a)
    (family_hm (b := b) ha) htlt]
  have hx := familyX_of_lt (a := a) (b := b) (r := t) (by omega) htlt
  rw [hx]
  have ht0 : t ≠ 0 := by omega
  constructor
  · intro h
    split_ifs at h with hta
    · dsimp [t] at hta
      omega
    · simp [ht0] at h
  · intro hji
    have hta : t ≤ a := by dsimp [t]; omega
    simp [hta]

/-- Distinct elements on either displayed level are not strictly comparable:
their positive difference is smaller than the multiplicity. -/
lemma family_no_same_level_comparability (a b : ℕ) (ha : 0 < a)
    {x y d : ℕ} (hxy : x < y) (hyd : y - x = d) (hd : d < a + b + 1) :
    ¬ StrictSemigroupOrder (familyNS a b ha) x y := by
  rintro ⟨-, hmem⟩
  have hm := (familyNS a b ha).mult_le hmem (by omega : 0 < y - x)
  rw [familyNS_mult] at hm
  omega

end Paper16
