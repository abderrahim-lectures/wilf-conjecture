import NumericalSemigroup.P1Ge2Coeffs
open NumericalSemigroup Section5

lemma sumExact_insert_three_subset (x : ℕ) (Z : Finset ℕ) :
    sumExact (insert x Z) 3 ⊆
      insert (3*x) (Z.image (fun z => 2*x+z)) ∪
        ((sumExact Z 2).image (fun y => x+y) ∪ sumExact Z 3) := by
  intro ν hν
  rw [mem_sumExact_succ] at hν
  rcases hν with ⟨u, hu, c, hc, rfl⟩
  rw [mem_sumExact_succ] at hu
  rcases hu with ⟨v, hv, b, hb, heq⟩
  rw [mem_sumExact_one] at hv
  subst heq
  rcases Finset.mem_insert.mp hv with rfl | hvZ
  · rcases Finset.mem_insert.mp hb with rfl | hbZ
    · rcases Finset.mem_insert.mp hc with rfl | hcZ
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_insert.mpr (Or.inl ?_)
        omega
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_insert.mpr (Or.inr ?_)
        exact Finset.mem_image.mpr ⟨c, hcZ, by omega⟩
    · rcases Finset.mem_insert.mp hc with rfl | hcZ
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_insert.mpr (Or.inr ?_)
        exact Finset.mem_image.mpr ⟨b, hbZ, by omega⟩
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_image.mpr ⟨b + c, ?_, by omega⟩
        rw [show 2 = 1 + 1 by omega]
        exact sumExact_add_mem (mem_sumExact_one.mpr hbZ) (mem_sumExact_one.mpr hcZ)
  · rcases Finset.mem_insert.mp hb with rfl | hbZ
    · rcases Finset.mem_insert.mp hc with rfl | hcZ
      · refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_insert.mpr (Or.inr ?_)
        exact Finset.mem_image.mpr ⟨v, hvZ, by omega⟩
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_image.mpr ⟨v + c, ?_, by omega⟩
        rw [show 2 = 1 + 1 by omega]
        exact sumExact_add_mem (mem_sumExact_one.mpr hvZ) (mem_sumExact_one.mpr hcZ)
    · rcases Finset.mem_insert.mp hc with rfl | hcZ
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_union.mpr (Or.inl ?_)
        refine Finset.mem_image.mpr ⟨v + b, ?_, by omega⟩
        rw [show 2 = 1 + 1 by omega]
        exact sumExact_add_mem (mem_sumExact_one.mpr hvZ) (mem_sumExact_one.mpr hbZ)
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_union.mpr (Or.inr ?_)
        have h1 : v + b ∈ sumExact Z 2 := by
          rw [show 2 = 1 + 1 by omega]
          exact sumExact_add_mem (mem_sumExact_one.mpr hvZ) (mem_sumExact_one.mpr hbZ)
        have h2 : (v + b) + c ∈ sumExact Z (2 + 1) :=
          sumExact_add_mem h1 (mem_sumExact_one.mpr hcZ)
        simpa using h2

lemma sumExact_singleton_two (z : ℕ) : sumExact {z} 2 = {2*z} := by
  ext ν
  constructor
  · intro hν
    rw [mem_sumExact_succ] at hν
    rcases hν with ⟨u, hu, a, ha, rfl⟩
    rw [mem_sumExact_one] at hu
    simp only [Finset.mem_singleton] at hu ha
    subst hu; subst ha
    simp only [Finset.mem_singleton]
    omega
  · intro hν
    simp only [Finset.mem_singleton] at hν
    subst hν
    rw [show 2*z = z + z by ring]
    rw [show 2 = 1 + 1 by omega]
    exact sumExact_add_mem (mem_sumExact_one.mpr (by simp)) (mem_sumExact_one.mpr (by simp))

lemma sumExact_singleton_three (z : ℕ) : sumExact {z} 3 = {3*z} := by
  ext ν
  constructor
  · intro hν
    rw [mem_sumExact_succ] at hν
    rcases hν with ⟨u, hu, a, ha, rfl⟩
    rw [sumExact_singleton_two] at hu
    simp only [Finset.mem_singleton] at hu ha
    subst hu; subst ha
    simp only [Finset.mem_singleton]
    omega
  · intro hν
    simp only [Finset.mem_singleton] at hν
    subst hν
    rw [show 3*z = (2*z) + z by ring]
    rw [show 3 = 2 + 1 by omega]
    exact sumExact_add_mem (by rw [sumExact_singleton_two]; simp) (mem_sumExact_one.mpr (by simp))

lemma sumExact_pair_two_subset (y z : ℕ) :
    sumExact ({y,z} : Finset ℕ) 2 ⊆ ({2*y, y+z, 2*z} : Finset ℕ) := by
  intro ν hν
  rw [mem_sumExact_succ] at hν
  rcases hν with ⟨u, hu, a, ha, rfl⟩
  rw [mem_sumExact_one] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu ha
  rcases hu with hu | hu <;> rcases ha with ha | ha <;>
    rw [hu, ha] <;>
    simp [Finset.mem_insert, Finset.mem_singleton] <;> omega

lemma sumExact_pair_three_subset (y z : ℕ) :
    sumExact ({y,z} : Finset ℕ) 3 ⊆ ({3*y, 2*y+z, y+2*z, 3*z} : Finset ℕ) := by
  intro ν hν
  rw [mem_sumExact_succ] at hν
  rcases hν with ⟨u, hu, a, ha, rfl⟩
  rw [mem_sumExact_succ] at hu
  rcases hu with ⟨v, hv, b, hb, heq⟩
  rw [mem_sumExact_one] at hv
  subst heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hb ha
  rcases hv with hv | hv <;> rcases hb with hb | hb <;> rcases ha with ha | ha <;>
    rw [hv, hb, ha] <;>
    simp [Finset.mem_insert, Finset.mem_singleton] <;> omega

lemma sumExact_triple_singletons_subset (x y z : ℕ) :
    sumExact ({x,y,z} : Finset ℕ) 3 ⊆
      ({3*x, 2*x+y, 2*x+z, x+2*y, x+y+z, x+2*z, 2*y+z, y+2*z, 3*y, 3*z} : Finset ℕ) := by
  intro ν hν
  have h := sumExact_insert_three_subset x {y,z} hν
  have hset : ({x,y,z} : Finset ℕ) = insert x {y,z} := rfl
  rw [hset] at hν
  rcases Finset.mem_union.mp h with hA | hBC
  · rcases Finset.mem_insert.mp hA with h3x | hImg
    · rw [h3x]
      simp
    · rcases Finset.mem_image.mp hImg with ⟨a, ha, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [add_assoc, add_comm, add_left_comm]
  · rcases Finset.mem_union.mp hBC with hB | hC
    · rcases Finset.mem_image.mp hB with ⟨w, hw, rfl⟩
      have hw' := sumExact_pair_two_subset y z hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with hw' | hw' | hw'
      · rw [hw']; simp [add_assoc, add_comm, add_left_comm]
      · rw [hw']; simp [add_assoc, add_comm, add_left_comm]
      · rw [hw']; simp [add_assoc, add_comm, add_left_comm]
    · have hC' := sumExact_pair_three_subset y z hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC'
      rcases hC' with h | h | h | h <;> rw [h] <;> simp

namespace NumericalSemigroup
namespace Depth5Gen
open Section5

noncomputable section

variable {S : NS}

/-- An Apéry element in `gStratum j 3` is a sum of three elements of
`Pleft.erase m`. -/
lemma gStratum_three_subset_erase (hq : S.q = 5) {j x : ℕ}
    (hx : x ∈ gStratum S S.Pleft j 3) :
    x ∈ sumExact (S.Pleft.erase S.mult) 3 := by
  rcases (mem_gStratum.mp hx) with ⟨hxa, hexact, -⟩
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hap := Xlevel_isApery hxX
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro h
    rcases hap.2 with hlt | hn
    · omega
    · exact hn h.2
  exact sumExact_erase_mult (Pleft_subset_S S) hexact hnot

lemma gStratum_three_lt (hq : S.q = 5) {j x : ℕ} (hj5 : j ≤ 5)
    (hx : x ∈ gStratum S S.Pleft j 3) :
    x < 6 * S.mult - S.rho := by
  have hxa := (mem_gStratum.mp hx).1
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hup := Xlevel_lt_upper hxX
  have hmul : (j + 1) * S.mult ≤ 6 * S.mult := Nat.mul_le_mul_right _ (by omega)
  omega

lemma Pleft_erase_eq_of_p1eq2_p2zero (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : S.p 1 = 2) (hp2 : S.p 2 = 0) :
    S.Pleft.erase S.mult = (S.Plevel 1).erase S.mult ∪ S.Plevel 3 := by
  rw [Pleft_erase_mult_eq_ge2 hq hp4]
  have hY : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp hp2
  ext x
  simp [hY]

lemma Xlevel_one_ge_succ {x : ℕ} (hx : x ∈ S.Xlevel 1) :
    S.mult + 1 ≤ x := by
  have hge := Xlevel_ge_mult (S := S) (by norm_num) hx
  have hap := Xlevel_isApery hx
  by_contra hlt
  have hxeq : x = S.mult := by omega
  rcases hap.2 with hsmall | hnot
  · omega
  · exact hnot (by
      have hsub : x - S.mult = 0 := by omega
      rw [hsub]
      exact S.zero_mem)

lemma Plevel2_ge_mult (hq : S.q = 5) {y : ℕ} (hy : y ∈ S.Plevel 2) :
    2 * S.mult - S.rho ≤ y := by
  exact ((S.mem_Plevel).1 hy).2.1.1

lemma Plevel3_ge_mult (hq : S.q = 5) {z : ℕ} (hz : z ∈ S.Plevel 3) :
    3 * S.mult - S.rho ≤ z := by
  exact ((S.mem_Plevel).1 hz).2.1.1

lemma gStratum_three_subset_insert_of_p1eq2_p2zero
    (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : S.p 1 = 2) (hp2 : S.p 2 = 0)
    {x : ℕ} (hXeq : (S.Plevel 1).erase S.mult = {x})
    (hxge : S.mult + 1 ≤ x)
    {j : ℕ} (hj5 : j ≤ 5)
    {ν : ℕ} (hν : ν ∈ gStratum S S.Pleft j 3) :
    ν ∈ insert (3*x) ((S.Plevel 3).image (fun z => 2*x+z)) := by
  have hνer := gStratum_three_subset_erase (S := S) hq hν
  have hPeq : S.Pleft.erase S.mult =
      (S.Plevel 1).erase S.mult ∪ S.Plevel 3 :=
    Pleft_erase_eq_of_p1eq2_p2zero hq hp4 hp1 hp2
  rw [hPeq, hXeq] at hνer
  have hins := sumExact_insert_three_subset x (S.Plevel 3) hνer
  have hνlt := gStratum_three_lt (S := S) hq hj5 hν
  rcases Finset.mem_union.mp hins with hA | hBC
  · exact hA
  · exfalso
    have hZge : ∀ z ∈ S.Plevel 3, 3 * S.mult - S.rho ≤ z :=
      fun z hz => Plevel3_ge_mult hq hz
    rcases Finset.mem_union.mp hBC with hB | hC
    · rcases Finset.mem_image.mp hB with ⟨w, hw, hweq⟩
      have hwge := sumExact_ge (A := S.Plevel 3) (m := 3 * S.mult - S.rho) hZge hw
      have hr := S.rho_lt_mult
      have hcontra : 6 * S.mult - S.rho ≤ ν := by
        rw [← hweq]
        omega
      omega
    · have hCge := sumExact_ge (A := S.Plevel 3) (m := 3 * S.mult - S.rho) hZge hC
      have hr := S.rho_lt_mult
      omega

/-- Triple-type cap for `p_1 = 2, p_2 = 0`: `β_{3,3}+β_{4,3}+β_{5,3} ≤ 1+p_3`. -/
theorem triple_cap_p1eq2_p2zero (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : S.p 1 = 2) (hp2 : S.p 2 = 0) :
    gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3 ≤ 1 + S.p 3 := by
  classical
  let X := (S.Plevel 1).erase S.mult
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
  have hxXlevel : x ∈ S.Xlevel 1 := by
    rw [← hXeqX, hXeq]
    simp
  have hxge : S.mult + 1 ≤ x := Xlevel_one_ge_succ hxXlevel
  let allowed : Finset ℕ := insert (3 * x) (Z.image (fun z => 2 * x + z))
  have hsub : gStratum S S.Pleft 3 3 ∪ gStratum S S.Pleft 4 3 ∪
      gStratum S S.Pleft 5 3 ⊆ allowed := by
    intro ν hν
    simp only [Finset.mem_union] at hν ⊢
    rcases hν with (h3 | h4) | h5
    · have h := gStratum_three_subset_insert_of_p1eq2_p2zero (S := S)
        hq hp4 hp1 hp2 hXeq hxge (by norm_num : (3:ℕ) ≤ 5) h3
      simpa [allowed, Z] using h
    · have h := gStratum_three_subset_insert_of_p1eq2_p2zero (S := S)
        hq hp4 hp1 hp2 hXeq hxge (by norm_num : (4:ℕ) ≤ 5) h4
      simpa [allowed, Z] using h
    · have h := gStratum_three_subset_insert_of_p1eq2_p2zero (S := S)
        hq hp4 hp1 hp2 hXeq hxge (le_rfl : (5:ℕ) ≤ 5) h5
      simpa [allowed, Z] using h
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
  have hcardAllowed : allowed.card ≤ 1 + S.p 3 := by
    dsimp [allowed]
    calc (insert (3*x) (Z.image (fun z => 2*x+z))).card
        ≤ (Z.image (fun z => 2*x+z)).card + 1 := Finset.card_insert_le _ _
      _ ≤ Z.card + 1 := by
          have := Finset.card_image_le (s := Z) (f := fun z => 2*x+z)
          omega
      _ = 1 + S.p 3 := by
          have : Z.card = S.p 3 := rfl
          omega
  calc gbeta S S.Pleft 3 3 + gbeta S S.Pleft 4 3 + gbeta S S.Pleft 5 3
      = (gStratum S S.Pleft 3 3 ∪ gStratum S S.Pleft 4 3 ∪
          gStratum S S.Pleft 5 3).card := hcardU.symm
    _ ≤ allowed.card := Finset.card_le_card hsub
    _ ≤ 1 + S.p 3 := hcardAllowed

end

end Depth5Gen
end NumericalSemigroup
