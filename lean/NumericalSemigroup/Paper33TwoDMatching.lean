import NumericalSemigroup.Paper33TwoDMatchingPrep
import NumericalSemigroup.Paper33TwoDDilation

/-!
# The 2D matching theorem `thm:2dmatching`

For every nonempty finite 2D downset `X`,

  `vm(G(X)) ≥ ⌊|X|/2⌋ - 1`,

proved by strong induction on `|X|` using the row/column matchings, the common
failure classification of `Paper33TwoDMatchingPrep`, and the dilation lifting
lemma `lem:dilationlift`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

noncomputable section

lemma sub_two_ge_div2_sub_one {m : ℕ} (hm : 1 ≤ m) : m - 2 ≥ m / 2 - 1 := by
  have hdm := Nat.div_add_mod m 2
  have hmod := Nat.mod_lt m (by norm_num : 0 < 2)
  omega

lemma div2_sub_one_le_of_two_vm {m v : ℕ}
    (h : (m : ℤ) - 3 ≤ 2 * (v : ℤ)) : m / 2 - 1 ≤ v := by
  have hdm := Nat.div_add_mod m 2
  have hmod := Nat.mod_lt m (by norm_num : 0 < 2)
  omega

lemma dilation_arith (n : ℕ) :
    4 * (n / 2 - 1) + 6 ≥ (4 * n) / 2 - 1 := by
  have hdm := Nat.div_add_mod n 2
  have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
  have h4 : (4 * n) / 2 = 2 * n := by omega
  omega

/-- The one-variable chain on the `x`-axis has a matching covering `m - 2`
vertices. -/
lemma vmG_ge_card_sub_two_of_xaxis (X : Finset P2) (hX : IsDown2 X)
    (hx : ((1, 0) : P2) ∈ X) (hy : ((0, 1) : P2) ∉ X) :
    vmG X ≥ X.card - 2 := by
  classical
  -- Every point of `X` lies on the `x`-axis.
  have haxis : ∀ p ∈ X, p.2 = 0 := by
    intro p hp
    by_contra hne
    have hpos : 0 < p.2 := Nat.pos_of_ne_zero hne
    exact hy (hX.2 p hp (0, 1) (Nat.zero_le _) (by omega))
  -- The first-coordinate image of `X` is `range X.card`.
  have himgcard : (X.image Prod.fst).card = X.card := by
    rw [Finset.card_image_of_injOn]
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    apply Prod.ext
    · exact hpq
    · rw [haxis p hp, haxis q hq]
  have himgdown : ∀ a ∈ X.image Prod.fst, ∀ a' : ℕ, a' ≤ a →
      a' ∈ X.image Prod.fst := by
    intro a ha a' ha'
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    refine Finset.mem_image.mpr ⟨(a', 0), ?_, rfl⟩
    exact hX.2 p hp (a', 0) ha' (Nat.zero_le _)
  have hrange : X.image Prod.fst = Finset.range X.card := by
    rw [← himgcard]
    exact Paper32.eq_range_card_of_downclosed (X.image Prod.fst) himgdown
  have hcoord : ∀ r : ℕ, ((r, 0) : P2) ∈ X ↔ r < X.card := by
    intro r
    constructor
    · intro h
      have hr : r ∈ X.image Prod.fst := Finset.mem_image.mpr ⟨(r, 0), h, rfl⟩
      rw [hrange] at hr
      exact Finset.mem_range.mp hr
    · intro hr
      have hr' : r ∈ X.image Prod.fst := by
        rw [hrange]; exact Finset.mem_range.mpr hr
      rcases Finset.mem_image.mp hr' with ⟨p, hp, hpr⟩
      have hp2 : p.2 = 0 := haxis p hp
      have hpeq : p = (r, 0) := Prod.ext hpr hp2
      rwa [← hpeq]
  -- The axis matching.
  let m : ℕ := X.card
  have hmpos : 1 ≤ m := isDown2_card_pos hX
  let S : Finset P2 := (Finset.Ico 1 (m - 1)).image (fun r => (r, 0))
  have hmemS : ∀ u : P2, u ∈ S ↔ u.2 = 0 ∧ 1 ≤ u.1 ∧ u.1 < m - 1 := by
    intro u
    constructor
    · intro hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, hru⟩
      rw [Finset.mem_Ico] at hr
      rw [← hru]
      exact ⟨rfl, hr.1, hr.2⟩
    · rintro ⟨h2, h1, hlt⟩
      refine Finset.mem_image.mpr ⟨u.1, ?_, ?_⟩
      · rw [Finset.mem_Ico]; exact ⟨h1, hlt⟩
      · apply Prod.ext
        · rfl
        · exact h2.symm
  let partner : P2 → P2 := fun u =>
    if _ : u ∈ S then (m - 1 - u.1, 0) else z2
  have hpart : ∀ u ∈ S, partner u = (m - 1 - u.1, 0) := by
    intro u hu
    simp [partner, hu]
  have hpartner : ∀ u ∈ S, partner u ∈ S := by
    intro u hu
    have h := (hmemS u).mp hu
    rw [hpart u hu, hmemS]
    exact ⟨rfl, by omega, by omega⟩
  let M : LoopyMatch X := {
    S := S
    partner := partner
    hS := by
      intro u hu
      have h := (hmemS u).mp hu
      have hc : (u.1, 0) ∈ X := (hcoord u.1).mpr (by omega)
      have hueq : u = (u.1, 0) := Prod.ext rfl h.1
      rwa [hueq]
    hpartner := hpartner
    hinvol := by
      intro u hu
      have h := (hmemS u).mp hu
      have hpS : partner u ∈ S := hpartner u hu
      have hu1 : (partner u).1 = m - 1 - u.1 := by rw [hpart u hu]
      rw [hpart (partner u) hpS, hu1]
      apply Prod.ext
      · omega
      · omega
    hsum := by
      intro u hu
      have h := (hmemS u).mp hu
      have hpu := hpart u hu
      have hsum_eq : u + partner u = (m - 1, 0) := by
        rw [hpu]
        apply Prod.ext
        · change u.1 + (m - 1 - u.1) = m - 1
          omega
        · change u.2 + 0 = 0
          omega
      rw [hsum_eq]
      exact (hcoord (m - 1)).mpr (by omega)
    }
  have hMG : M.IsG := by
    intro u hu
    have h := (hmemS u).mp hu
    intro hz
    have h1 : u.1 = 0 := by rw [hz]; rfl
    omega
  have hcardM : M.S.card = m - 2 := by
    change S.card = m - 2
    have hcardimg : S.card = (Finset.Ico 1 (m - 1)).card := by
      rw [Finset.card_image_of_injOn]
      intro a _ b _ hab
      exact congrArg Prod.fst hab
    rw [hcardimg]
    exact card_Ico_one_sub_one hmpos
  have hle := le_vmG (M := M) hMG
  rw [hcardM] at hle
  exact hle

/-- Symmetric version on the `y`-axis, by transposition. -/
lemma vmG_ge_card_sub_two_of_yaxis (X : Finset P2) (hX : IsDown2 X)
    (hx : ((1, 0) : P2) ∉ X) (hy : ((0, 1) : P2) ∈ X) :
    vmG X ≥ X.card - 2 := by
  have hXt : IsDown2 (transpose X) := isDown2_transpose hX
  have hx' : ((1, 0) : P2) ∈ transpose X := by
    rw [mem_transpose]
    simpa [swap2] using hy
  have hy' : ((0, 1) : P2) ∉ transpose X := by
    intro h
    apply hx
    have := mem_transpose.mp h
    simpa [swap2] using this
  have h := vmG_ge_card_sub_two_of_xaxis (transpose X) hXt hx' hy'
  rw [card_transpose, vmG_transpose] at h
  exact h

/-- If neither variable occurs, `X` is the singleton `{0}`. -/
lemma eq_z2_of_no_variables (X : Finset P2) (hX : IsDown2 X)
    (hx : ((1, 0) : P2) ∉ X) (hy : ((0, 1) : P2) ∉ X) : X = {z2} := by
  ext p
  constructor
  · intro hp
    rw [Finset.mem_singleton]
    have hp1 : p.1 = 0 := by
      by_contra hne
      have hpos : 0 < p.1 := Nat.pos_of_ne_zero hne
      exact hx (hX.2 p hp (1, 0) (by omega) (Nat.zero_le _))
    have hp2 : p.2 = 0 := by
      by_contra hne
      have hpos : 0 < p.2 := Nat.pos_of_ne_zero hne
      exact hy (hX.2 p hp (0, 1) (Nat.zero_le _) (by omega))
    exact eq_z2_of_coords hp1 hp2
  · intro hp
    rw [Finset.mem_singleton] at hp
    rw [hp]
    exact hX.1

/-- The `2 × 2` square `D_2({0})` has a matching covering `2` vertices. -/
lemma vmG_Dt_two_singleton_ge_two (Y : Finset P2) (hY : IsDown2 Y)
    (hcard : Y.card = 1) : vmG (Dt 2 Y) ≥ 2 := by
  classical
  have hYeq : Y = {z2} := by
    have hsub : ({z2} : Finset P2) ⊆ Y := by
      intro p hp
      rw [Finset.mem_singleton] at hp
      rw [hp]
      exact hY.1
    have hle : Y.card ≤ ({z2} : Finset P2).card := by
      rw [hcard, Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hmemDt : ∀ z : P2, (z.1 / 2, z.2 / 2) = z2 → z ∈ Dt 2 Y := by
    intro z hz
    rw [mem_Dt_iff (by norm_num : 0 < 2), hYeq, Finset.mem_singleton]
    exact hz
  have h10 : ((1, 0) : P2) ∈ Dt 2 Y := by
    apply hmemDt; norm_num [z2]
  have h01 : ((0, 1) : P2) ∈ Dt 2 Y := by
    apply hmemDt; norm_num [z2]
  have h11 : ((1, 1) : P2) ∈ Dt 2 Y := by
    apply hmemDt; norm_num [z2]
  have hne10 : ((1, 0) : P2) ≠ (0, 1) := by decide
  have h10z : ((1, 0) : P2) ≠ z2 := by decide
  have h01z : ((0, 1) : P2) ≠ z2 := by decide
  let S : Finset P2 := {((1, 0) : P2), ((0, 1) : P2)}
  let partner : P2 → P2 := fun u =>
    if u = (1, 0) then (0, 1) else if u = (0, 1) then (1, 0) else z2
  let M : LoopyMatch (Dt 2 Y) := {
    S := S
    partner := partner
    hS := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact h10
      · exact h01
    hpartner := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · right
        simp [partner, hne10]
      · left
        simp [partner, hne10.symm]
    hinvol := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · simp [partner, hne10, hne10.symm]
      · simp [partner, hne10, hne10.symm]
    hsum := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · have hsum : ((1, 0) : P2) + (0, 1) = (1, 1) := by norm_num
        rw [show partner (1, 0) = (0, 1) by simp [partner, hne10]]
        rw [hsum]
        exact h11
      · have hsum : ((0, 1) : P2) + (1, 0) = (1, 1) := by norm_num
        rw [show partner (0, 1) = (1, 0) by simp [partner, hne10.symm]]
        rw [hsum]
        exact h11
    }
  have hMG : M.IsG := by
    intro u hu
    change u ∈ S at hu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · intro hz; exact h10z hz
    · intro hz; exact h01z hz
  have hcardM : M.S.card = 2 := by
    change S.card = 2
    simp only [S]
    rw [Finset.card_insert_of_notMem]
    · simp
    · intro h
      rw [Finset.mem_singleton] at h
      exact hne10 h
  have hle := le_vmG (M := M) hMG
  rw [hcardM] at hle
  exact hle

/-- Paper 33, Theorem `thm:2dmatching`: every nonempty finite 2D downset `X`
satisfies `vm(G(X)) ≥ ⌊|X|/2⌋ - 1`. -/
theorem thm_2dmatching (X : Finset P2) (hX : IsDown2 X) (_hne : X.Nonempty) :
    vmG X ≥ X.card / 2 - 1 := by
  let P : ℕ → Prop := fun m =>
    ∀ X : Finset P2, IsDown2 X → X.Nonempty → X.card = m →
      vmG X ≥ X.card / 2 - 1
  have hP : ∀ m, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro X hX hne hm
      have hmpos : 1 ≤ X.card := isDown2_card_pos hX
      by_cases h1 : ((1, 0) : P2) ∈ X
      · by_cases h2 : ((0, 1) : P2) ∈ X
        · -- Both variables: either not a dilation, or `X = D_2(Y)`.
          by_cases hdil : ∃ Y : Finset P2, IsDown2 Y ∧ Dt 2 Y = X
          · rcases hdil with ⟨Y, hY, hYX⟩
            have hYcardpos : 1 ≤ Y.card := isDown2_card_pos hY
            have hXcard : X.card = Y.card * 4 := by
              rw [← hYX, card_Dt Y (by norm_num : 0 < 2)]
            by_cases hYone : Y.card = 1
            · -- The `2 × 2` square.
              have hsq := vmG_Dt_two_singleton_ge_two Y hY hYone
              rw [hYX] at hsq
              rw [hXcard, hYone]
              norm_num
              omega
            · -- Inductive dilation lift.
              have hYge2 : 2 ≤ Y.card := by omega
              have hYlt : Y.card < m := by
                rw [← hm, hXcard]
                omega
              have hIH : vmG Y ≥ Y.card / 2 - 1 :=
                ih Y.card hYlt Y hY (isDown2_nonempty hY) rfl
              have hlift := lem_dilationlift Y hY hYge2 (t := 2) (le_refl 2)
              rw [hYX] at hlift
              have hlift' : vmG X ≥ 4 * vmG Y + 6 := by
                simpa using hlift
              have harith := dilation_arith Y.card
              -- combine
              have htarget : X.card / 2 - 1 ≤ 4 * (Y.card / 2 - 1) + 6 := by
                rw [hXcard]
                norm_num at harith ⊢
                omega
              omega
          · -- Non-dilation bound.
            have hnd : ∀ Y : Finset P2, IsDown2 Y → Dt 2 Y ≠ X := by
              intro Y hY hYX
              exact hdil ⟨Y, hY, hYX⟩
            have hbd := two_d_non_dilation_bound X hX h1 h2 hnd
            exact div2_sub_one_le_of_two_vm hbd
        · -- Only `x`-axis.
          have hax := vmG_ge_card_sub_two_of_xaxis X hX h1 h2
          have harith := sub_two_ge_div2_sub_one hmpos
          omega
      · by_cases h2 : ((0, 1) : P2) ∈ X
        · -- Only `y`-axis.
          have hax := vmG_ge_card_sub_two_of_yaxis X hX h1 h2
          have harith := sub_two_ge_div2_sub_one hmpos
          omega
        · -- No variables: `X = {0}`.
          have hXeq := eq_z2_of_no_variables X hX h1 h2
          have hcard1 : X.card = 1 := by rw [hXeq]; simp
          rw [hcard1]
          norm_num
  exact hP X.card X hX (isDown2_nonempty hX) rfl

/-- Integer form of `thm:2dmatching`, with the exact `⌊|X|/2⌋ - 1`
right-hand side (including the value `-1` when `|X| = 1`). -/
theorem thm_2dmatching_int (X : Finset P2) (hX : IsDown2 X) (hne : X.Nonempty) :
    (vmG X : ℤ) ≥ ((X.card / 2 : ℕ) : ℤ) - 1 := by
  have h := thm_2dmatching X hX hne
  by_cases hq : X.card / 2 = 0
  · rw [hq]
    norm_num
  · have hq1 : 1 ≤ X.card / 2 := by omega
    have h' : ((X.card / 2 - 1 : ℕ) : ℤ) ≤ (vmG X : ℤ) := by exact_mod_cast h
    have hcast : ((X.card / 2 - 1 : ℕ) : ℤ) = ((X.card / 2 : ℕ) : ℤ) - 1 := by
      exact Nat.cast_sub hq1
    omega

end

end NumericalSemigroup.Paper33
