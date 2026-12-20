import Mathlib

/-!
# Quantitative level additivity for concentrated band tables

This file is deliberately independent of the project-specific relaxation. It
proves the set/cardinality statements from which level-additivity inequalities
on exact Apéry strata follow. The integer model avoids truncated subtraction.
-/

open scoped Pointwise

namespace LevelAdditivity

/-- The shifted level interval `I_u = [u*m-rho, (u+1)*m-rho)` over `ℤ`. -/
def InBand (m rho u x : ℤ) : Prop :=
  u * m - rho ≤ x ∧ x < (u + 1) * m - rho

/-- Two different shifted level intervals are disjoint. -/
theorem inBand_level_unique {m rho u v x : ℤ} (hm : 0 < m)
    (hu : InBand m rho u x) (hv : InBand m rho v x) : u = v := by
  have huv : u * m < (v + 1) * m := by
    dsimp [InBand] at hu hv
    omega
  have hvu : v * m < (u + 1) * m := by
    dsimp [InBand] at hu hv
    omega
  have huv' : u < v + 1 := by
    by_contra h
    have hge : v + 1 ≤ u := by omega
    have hmul := mul_le_mul_of_nonneg_right hge hm.le
    omega
  have hvu' : v < u + 1 := by
    by_contra h
    have hge : u + 1 ≤ v := by omega
    have hmul := mul_le_mul_of_nonneg_right hge hm.le
    omega
  omega

/-- If `x` has level `u` and `y` has level `v`, then `x+y` has one of the
levels `u+v-1`, `u+v`, or `u+v+1`. -/
theorem add_in_three_bands {m rho u v x y : ℤ}
    (hm : 0 < m) (hrho0 : 0 ≤ rho) (hrhom : rho < m)
    (hx : InBand m rho u x) (hy : InBand m rho v y) :
    InBand m rho (u + v - 1) (x + y) ∨
    InBand m rho (u + v) (x + y) ∨
    InBand m rho (u + v + 1) (x + y) := by
  dsimp [InBand] at hx hy ⊢
  have hlow : u * m + v * m - 2 * rho ≤ x + y := by omega
  have hhigh : x + y < (u + 1) * m + (v + 1) * m - 2 * rho := by omega
  by_cases h0 : x + y < (u + v) * m - rho
  · left
    constructor <;> nlinarith
  by_cases h1 : x + y < (u + v + 1) * m - rho
  · right; left
    constructor <;> nlinarith
  · right; right
    constructor <;> nlinarith

/-- The sharp one-dimensional sumset bound `|A+B| >= |A|+|B|-1`, stated
without truncated subtraction. -/
theorem card_add_card_le_card_add_add_one {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + 1 := by
  let a := A.max' hA
  let b := B.min' hB
  let L := A.image (· + b)
  let R := B.image (a + ·)
  have ha : a ∈ A := A.max'_mem hA
  have hb : b ∈ B := B.min'_mem hB
  have hL : L ⊆ A + B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact Finset.mem_add.mpr ⟨x, hx, b, hb, rfl⟩
  have hR : R ⊆ A + B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_add.mpr ⟨a, ha, y, hy, rfl⟩
  have hinter : L ∩ R ⊆ {a + b} := by
    intro z hz
    rw [Finset.mem_inter] at hz
    rcases Finset.mem_image.mp hz.1 with ⟨x, hx, hxz⟩
    rcases Finset.mem_image.mp hz.2 with ⟨y, hy, hyz⟩
    have hxa : x ≤ a := A.le_max' x hx
    have hby : b ≤ y := B.min'_le y hy
    have hxy : x + b = a + y := by omega
    have hxeq : x = a := by omega
    have hyeq : y = b := by omega
    rw [Finset.mem_singleton]
    omega
  have hab : a + b ∈ L ∩ R := by
    apply Finset.mem_inter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hi : (L ∩ R).card = 1 := by
    have heq : L ∩ R = {a + b} :=
      Finset.Subset.antisymm hinter (Finset.singleton_subset_iff.mpr hab)
    simp [heq]
  have hLcard : L.card = A.card := by
    dsimp [L]
    exact Finset.card_image_of_injective A (add_left_injective b)
  have hRcard : R.card = B.card := by
    dsimp [R]
    exact Finset.card_image_of_injective B (add_right_injective a)
  have hu := Finset.card_union_add_card_inter L R
  have huc := Finset.card_le_card (Finset.union_subset hL hR)
  omega

/-- Abstract quantitative level-additivity inequality. -/
theorem exact_stratum_card_bound {A B C D F : Finset ℤ} {cap : ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum : A + B ⊆ C) (htarget : D ⊆ C)
    (hcap : C.card ≤ cap) (hreachable : (A + B) ∩ D ⊆ F) :
    D.card + A.card + B.card ≤ cap + F.card + 1 := by
  have hsource := card_add_card_le_card_add_add_one hA hB
  have hu : (A + B) ∪ D ⊆ C := Finset.union_subset hsum htarget
  have huc := (Finset.card_le_card hu).trans hcap
  have hi := Finset.card_le_card hreachable
  have heq := Finset.card_union_add_card_inter (A + B) D
  omega

/-- A special case: no target exact element lies in a reachable level. -/
theorem exact_stratum_deficit_of_disjoint {A B C D : Finset ℤ} {cap : ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum : A + B ⊆ C) (htarget : D ⊆ C)
    (hcap : C.card ≤ cap) (hdisjoint : Disjoint (A + B) D) :
    D.card + A.card + B.card ≤ cap + 1 := by
  have hreach : (A + B) ∩ D ⊆ (∅ : Finset ℤ) := by
    simpa [Finset.disjoint_iff_inter_eq_empty.mp hdisjoint]
  simpa using exact_stratum_card_bound hA hB hsum htarget hcap hreach

/-- Pairwise level-capacity inequality. If source strata have levels `u` and
`v`, then their pairwise sums avoid every target stratum at level at most
`u+v-2`. Taking cards gives
`|D|+|A|+|B|-1 <= cap`, where `D` is the union of those low target strata. -/
theorem pairwise_level_capacity
    {m rho u v : ℤ} (hm : 0 < m) (hrho0 : 0 ≤ rho) (hrhom : rho < m)
    {A B C D : Finset ℤ} {cap : ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hsum : A + B ⊆ C) (htarget : D ⊆ C) (hcap : C.card ≤ cap)
    (hlevelA : ∀ x ∈ A, InBand m rho u x)
    (hlevelB : ∀ x ∈ B, InBand m rho v x)
    (hlevelD : ∀ z ∈ D, ∃ j : ℤ, j + 2 ≤ u + v ∧ InBand m rho j z) :
    D.card + A.card + B.card ≤ cap + 1 := by
  have hdisjoint : Disjoint (A + B) D := by
    rw [Finset.disjoint_left]
    intro z hzsum hzD
    rcases Finset.mem_add.mp hzsum with ⟨x, hx, y, hy, rfl⟩
    have hs := add_in_three_bands hm hrho0 hrhom (hlevelA x hx) (hlevelB y hy)
    obtain ⟨j, hj, ht⟩ := hlevelD (x + y) hzD
    rcases hs with hlow | hmid | hhigh
    · have heq := inBand_level_unique hm hlow ht
      omega
    · have heq := inBand_level_unique hm hmid ht
      omega
    · have heq := inBand_level_unique hm hhigh ht
      omega
  exact exact_stratum_deficit_of_disjoint hA hB hsum htarget hcap hdisjoint

/-- The arithmetic violation in the newly found abstract `(q,n)=(9,4)` table:
using source entries at `(u,r)=(5,3)` and `(v,s)=(6,4)`, the low target at
`(j,r+s)=(9,7)` would force `23+10+10 <= 36+1`. -/
theorem pairwise_capacity_q9_n4_check :
    (4 + 1).choose 3 = 10 ∧ (4 + 5).choose 7 = 36 ∧
      ¬ (23 + 10 + 10 ≤ 36 + 1) := by
  native_decide

/-- No exact-stratum sets can realize the decisive 3- and 6-fold part of the
artificial high-depth table. -/
theorem no_artificial_three_six_pattern
    {n : ℕ} (hn : 2 ≤ n)
    {m rho : ℤ} (hm : 0 < m) (hrho0 : 0 ≤ rho) (hrhom : rho < m)
    (E3 E6 C6 : Finset ℤ)
    (hsum : E3 + E3 ⊆ C6) (htarget : E6 ⊆ C6)
    (hcap : C6.card ≤ (n + 4).choose 6)
    (hcard3 : E3.card = (n + 1).choose 3)
    (hcard6 : E6.card = (n + 4).choose 6)
    (hlevel3 : ∀ x ∈ E3, InBand m rho 5 x)
    (hlevel6 : ∀ x ∈ E6, InBand m rho 8 x) : False := by
  have hB3 : 0 < (n + 1).choose 3 := Nat.choose_pos (by omega)
  have hA : E3.Nonempty := Finset.card_pos.mp (by omega)
  have hD : E6.Nonempty := Finset.card_pos.mp (by
    rw [hcard6]
    exact Nat.choose_pos (by omega))
  have hdisjoint : Disjoint (E3 + E3) E6 := by
    rw [Finset.disjoint_left]
    intro z hzsum hz6
    rcases Finset.mem_add.mp hzsum with ⟨x, hx, y, hy, rfl⟩
    have hs := add_in_three_bands hm hrho0 hrhom (hlevel3 x hx) (hlevel3 y hy)
    have ht := hlevel6 (x + y) hz6
    rcases hs with h9 | h10 | h11
    · have := inBand_level_unique hm h9 ht
      omega
    · have := inBand_level_unique hm h10 ht
      omega
    · have := inBand_level_unique hm h11 ht
      omega
  have hbound := exact_stratum_deficit_of_disjoint hA hA hsum htarget hcap hdisjoint
  rw [hcard3, hcard6] at hbound
  omega

/-- `B_3=4` and `B_6=7` when `n=3`, checked by native evaluation. -/
theorem artificial_q8_n3_counts :
    (3 + 1).choose 3 = 4 ∧ (3 + 4).choose 6 = 7 := by
  native_decide

/-- The exact artificial table from the band obstruction. -/
def artificialBeta (q n j r : ℕ) : ℕ :=
  if r = 2 then
    if j = 3 then n.choose 2 else 0
  else if 3 ≤ r ∧ r ≤ q - 2 ∧ j = r + 2 then
    (n + r - 2).choose r
  else 0

/-- Target entries whose levels are reachable by adding two level-5 exact
3-fold sums. -/
def artificialReachableTarget (q n : ℕ) : ℕ :=
  artificialBeta q n 9 6 + artificialBeta q n 10 6 + artificialBeta q n 11 6

/-- Exact checks on the artificial tables for `q=8..12` and `n=2..6`: the
3-fold and 6-fold totals sit solely at levels 5 and 8, respectively, no target
entry has a reachable level, and the source sumset forces a positive deficit.
These are checks of the table arithmetic; the impossibility theorem above is
universally quantified over `n>=2` and does not depend on this finite list. -/
theorem artificial_small_range_check :
    ∀ q ∈ [8, 9, 10, 11, 12], ∀ n ∈ [2, 3, 4, 5, 6],
      artificialBeta q n 5 3 = (n + 1).choose 3 ∧
      artificialBeta q n 8 6 = (n + 4).choose 6 ∧
      artificialReachableTarget q n = 0 ∧
      1 < 2 * (n + 1).choose 3 := by
  native_decide

end LevelAdditivity

#print axioms LevelAdditivity.add_in_three_bands
#print axioms LevelAdditivity.card_add_card_le_card_add_add_one
#print axioms LevelAdditivity.exact_stratum_card_bound
#print axioms LevelAdditivity.pairwise_level_capacity
#print axioms LevelAdditivity.no_artificial_three_six_pattern
#print axioms LevelAdditivity.artificial_small_range_check
