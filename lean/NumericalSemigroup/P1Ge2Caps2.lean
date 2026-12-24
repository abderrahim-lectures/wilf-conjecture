import NumericalSemigroup.P1Ge2Caps

namespace NumericalSemigroup
namespace Depth5Gen
open Section5

noncomputable section

variable {S : NS}

/-- Triple-type cap for profile `(2,1,1)` under `2ρ ≤ m`:
`β_{3,3}+β_{4,3}+β_{5,3} ≤ 6`. -/
theorem triple_cap_p1eq2_p2eq1_p3eq1 (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : S.p 1 = 2) (hp2 : S.p 2 = 1) (hp3 : S.p 3 = 1)
    (hlow : 2 * S.rho ≤ S.mult) :
    gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 ≤ 6 := by
  classical
  let X := (S.Plevel 1).erase S.mult
  let Y := S.Plevel 2
  let Z := S.Plevel 3
  have hXeqX : X = S.Xlevel 1 := by
    dsimp [X]
    rw [Plevel_one_eq (S := S) (by omega)]
    exact erase_mult_firstLevelPrims S
  have hXcard : X.card = 1 := by
    dsimp [X]
    rw [Plevel1_erase_card S (by omega)]
    omega
  obtain ⟨x, hXeq⟩ := Finset.card_eq_one.mp hXcard
  obtain ⟨y, hYeq⟩ := Finset.card_eq_one.mp (by
    have : Y.card = S.p 2 := rfl
    rw [this, hp2])
  obtain ⟨z, hZeq⟩ := Finset.card_eq_one.mp (by
    have : Z.card = S.p 3 := rfl
    rw [this, hp3])
  have hxXlevel : x ∈ S.Xlevel 1 := by
    rw [← hXeqX, hXeq]
    simp
  have hxge : S.mult + 1 ≤ x := Xlevel_one_ge_succ hxXlevel
  have hyge : 2 * S.mult - S.rho ≤ y := by
    apply Plevel2_ge_mult hq
    have hyY : y ∈ Y := by rw [hYeq]; simp
    simpa [Y] using hyY
  have hzge : 3 * S.mult - S.rho ≤ z := by
    apply Plevel3_ge_mult hq
    have hzZ : z ∈ Z := by rw [hZeq]; simp
    simpa [Z] using hzZ
  have hPeq : S.Pleft.erase S.mult = ({x,y,z} : Finset ℕ) := by
    rw [Pleft_erase_mult_eq_ge2 hq hp4]
    rw [show (S.Plevel 1).erase S.mult = X from rfl, hXeq]
    rw [show S.Plevel 2 = Y from rfl, hYeq]
    rw [show S.Plevel 3 = Z from rfl, hZeq]
    ext a
    simp [or_assoc, or_left_comm, or_comm]
  have hνlt_of : ∀ {j ν : ℕ}, j ≤ 5 → ν ∈ gStratum S S.Pleft j 3 →
      ν < 6 * S.mult - S.rho := fun hj hν => gStratum_three_lt (S := S) hq hj hν
  -- bound: every stratum element belongs to the six allowed values
  have hsub_j : ∀ j ≤ 5, gStratum S S.Pleft j 3 ⊆
      ({3*x, 2*x+y, 2*x+z, x+2*y, x+y+z, 3*y} : Finset ℕ) := by
    intro j hj5 ν hν
    have hνer := gStratum_three_subset_erase (S := S) hq hν
    rw [hPeq] at hνer
    have h10 := sumExact_triple_singletons_subset x y z hνer
    simp only [Finset.mem_insert, Finset.mem_singleton] at h10
    have hνlt := hνlt_of hj5 hν
    have hr := S.rho_lt_mult
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h10 with h | h | h | h | h | h | h | h | h | h
    · subst h; simp
    · subst h; simp
    · subst h; simp
    · subst h; simp [add_assoc, add_comm, add_left_comm]
    · subst h; simp [add_assoc, add_comm, add_left_comm]
    · subst h; exfalso; omega
    · subst h; exfalso; omega
    · subst h; exfalso; omega
    · subst h; simp
    · subst h; exfalso; omega
  have hsub : gStratum S S.Pleft 3 3 ∪ gStratum S S.Pleft 4 3 ∪
      gStratum S S.Pleft 5 3 ⊆
      ({3*x, 2*x+y, 2*x+z, x+2*y, x+y+z, 3*y} : Finset ℕ) := by
    intro ν hν
    simp only [Finset.mem_union] at hν
    rcases hν with (h3 | h4) | h5
    · exact hsub_j 3 (by norm_num) h3
    · exact hsub_j 4 (by norm_num) h4
    · exact hsub_j 5 le_rfl h5
  have hcardU : (gStratum S S.Pleft 3 3 ∪ gStratum S S.Pleft 4 3 ∪
      gStratum S S.Pleft 5 3).card =
      gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 := by
    have hd34 : Disjoint (gStratum S S.Pleft 3 3) (gStratum S S.Pleft 4 3) :=
      gStratum_disjoint_level (by norm_num)
    have hd345 : Disjoint (gStratum S S.Pleft 3 3 ∪ gStratum S S.Pleft 4 3)
        (gStratum S S.Pleft 5 3) := by
      rw [Finset.disjoint_union_left]
      exact ⟨gStratum_disjoint_level (by norm_num), gStratum_disjoint_level (by norm_num)⟩
    rw [Finset.card_union_of_disjoint hd345, Finset.card_union_of_disjoint hd34]
    unfold gbeta
    omega
  have hcard6 : (({3*x, 2*x+y, 2*x+z, x+2*y, x+y+z, 3*y} : Finset ℕ)).card ≤ 6 := by
    have h1 := Finset.card_insert_le (3*x) ({2*x+y, 2*x+z, x+2*y, x+y+z, 3*y} : Finset ℕ)
    have h2 := Finset.card_insert_le (2*x+y) ({2*x+z, x+2*y, x+y+z, 3*y} : Finset ℕ)
    have h3 := Finset.card_insert_le (2*x+z) ({x+2*y, x+y+z, 3*y} : Finset ℕ)
    have h4 := Finset.card_insert_le (x+2*y) ({x+y+z, 3*y} : Finset ℕ)
    have h5 := Finset.card_insert_le (x+y+z) ({3*y} : Finset ℕ)
    have h6 : (({3*y} : Finset ℕ)).card ≤ 1 := by simp
    omega
  calc gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3
      = (gStratum S S.Pleft 3 3 ∪ gStratum S S.Pleft 4 3 ∪
          gStratum S S.Pleft 5 3).card := hcardU.symm
    _ ≤ (({3*x, 2*x+y, 2*x+z, x+2*y, x+y+z, 3*y} : Finset ℕ)).card :=
        Finset.card_le_card hsub
    _ ≤ 6 := hcard6

end

end Depth5Gen
end NumericalSemigroup
