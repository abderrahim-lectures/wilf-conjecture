import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Paper28Section2

/-!
# Paper 9, Section `sec:levelpair`: Apéry decomposition and level-pair sumsets

This module starts with the elementary Apéry-sum lemma `lem:apersum`
(Paper 9, Lemma in Section `sec:notation`) and hosts the level-pair
sumset decomposition `thm:levelpair` and its corollaries.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralTruncation

namespace NumericalSemigroup
namespace Paper9

/-! ## Shifted coordinates and the carry (`lem:carry`) -/

/-- The shifted coordinate `t = x - i m` of a point `x ∈ X_i`, as an
integer. -/
noncomputable def shiftCoord (S : NS) (i x : ℕ) : ℤ :=
  (x : ℤ) - (i : ℤ) * (S.mult : ℤ)

/-- The carry `κ = ⌊(t + s + ρ)/m⌋` of a pair of Apéry levels. -/
noncomputable def carry (S : NS) (i j x y : ℕ) : ℤ :=
  (shiftCoord S i x + shiftCoord S j y + (S.rho : ℤ)) / (S.mult : ℤ)

/-- An element of `X_i` has shifted coordinate in `[-ρ, m-ρ)`. -/
lemma shiftCoord_bounds {S : NS} {i x : ℕ} (hx : x ∈ S.Xlevel i) :
    -((S.rho : ℤ)) ≤ shiftCoord S i x ∧
    shiftCoord S i x < (S.mult : ℤ) - (S.rho : ℤ) := by
  have hlev := ((S.mem_Xlevel).1 hx).2
  -- Unfold the level inequalities `i m - ρ ≤ x < (i+1) m - ρ`.
  have h1 : i * S.mult ≤ x + S.rho := Nat.sub_le_iff_le_add.mp hlev.1
  have h2 : x + S.rho < (i + 1) * S.mult := Nat.lt_sub_iff_add_lt.mp hlev.2
  have h1Z : (i : ℤ) * (S.mult : ℤ) ≤ (x : ℤ) + (S.rho : ℤ) := by
    exact_mod_cast h1
  have h2Z : (x : ℤ) + (S.rho : ℤ) < ((i : ℤ) + 1) * (S.mult : ℤ) := by
    have hcast : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
    rw [← hcast]
    exact_mod_cast h2
  unfold shiftCoord
  constructor <;> linarith

/-- A level-one Apéry element has shifted coordinate `t = x - m ≥ 1`. -/
lemma shiftCoord_ge_one_of_Xlevel_one {S : NS} {x : ℕ}
    (hx : x ∈ S.Xlevel 1) : 1 ≤ shiftCoord S 1 x := by
  have hx' := (S.mem_Xlevel).1 hx
  have hxap := hx'.1
  have hxS := (S.mem_apery).1 hxap |>.1
  have hnot := (S.mem_apery).1 hxap |>.2
  have hlev := hx'.2
  -- `x` is positive because the level interval starts at `m - ρ ≥ 1`.
  have hxpos : 0 < x := by
    have hlow : 1 * S.mult - S.rho ≤ x := hlev.1
    have hrho := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  have hmle : S.mult ≤ x := S.mult_le hxS hxpos
  -- Since `x ∈ Ap(S,m)` and `x ≥ m`, we have `x - m ∉ S`.
  have hxm_not : x - S.mult ∉ S := by
    rcases hnot with hlt | hnotmem
    · omega
    · exact hnotmem
  have hxm_ne : x - S.mult ≠ 0 := by
    intro h0
    apply hxm_not
    rw [h0]
    exact S.zero_mem
  have hpos : 1 ≤ x - S.mult := by omega
  -- Cast `x - m` to `ℤ` and identify it with `shiftCoord S 1 x`.
  have hcast : ((x - S.mult : ℕ) : ℤ) = (x : ℤ) - (S.mult : ℤ) :=
    Nat.cast_sub hmle
  have hshift : shiftCoord S 1 x = ((x - S.mult : ℕ) : ℤ) := by
    unfold shiftCoord
    rw [hcast]
    ring
  rw [hshift]
  exact_mod_cast hpos

/-- **Lemma `lem:carry`** (Paper 9, Section `sec:topheavy`): for `x ∈ X_i` and
`y ∈ X_j` with `1 ≤ i, j ≤ q-1`, writing `x = im + t`, `y = jm + s`, the sum
`x + y` lies in level `i + j + κ` with `κ = ⌊(t+s+ρ)/m⌋ ∈ {-1,0,1}`.  If `i = 1`
or `j = 1`, then `κ ≥ 0`. -/
theorem lem_carry (S : NS) {i j x y : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hx : x ∈ S.Xlevel i) (hy : y ∈ S.Xlevel j) :
    carry S i j x y ∈ ({-1, 0, 1} : Set ℤ) ∧
    (Paper28Section2.levelOf S (x + y) : ℤ) =
      (i : ℤ) + (j : ℤ) + carry S i j x y ∧
    (i = 1 ∨ j = 1 → 0 ≤ carry S i j x y) := by
  -- Notation for the integer coordinates.
  let t : ℤ := shiftCoord S i x
  let s : ℤ := shiftCoord S j y
  let m : ℤ := (S.mult : ℤ)
  let rho : ℤ := (S.rho : ℤ)
  have hmpos : 0 < m := by
    dsimp only [m]
    exact_mod_cast S.mult_pos
  have hrho_lt : rho < m := by
    dsimp only [rho, m]
    exact_mod_cast S.rho_lt_mult
  have ht := shiftCoord_bounds hx
  have hs := shiftCoord_bounds hy
  -- `z = t + s + ρ` lies strictly between `-m` and `2m`.
  have hzlo : -m < t + s + rho := by linarith
  have hzhi : t + s + rho < 2 * m := by linarith
  -- The carry is the integer division of `z` by `m`.
  have hκ : carry S i j x y = (t + s + rho) / m := by
    unfold carry
    rfl
  have hκ_range : carry S i j x y ∈ ({-1, 0, 1} : Set ℤ) := by
    rw [hκ]
    have hlow : (-1 : ℤ) ≤ (t + s + rho) / m := by
      rw [Int.le_ediv_iff_mul_le hmpos]
      linarith
    have hhigh : (t + s + rho) / m ≤ 1 := by
      rw [Int.ediv_le_iff_le_mul hmpos]
      linarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  -- The remainder `z % m` is in `[0, m)`, so `r = t + s - κ m` is in `[-ρ, m-ρ)`.
  have hzmod_nonneg : 0 ≤ (t + s + rho) % m :=
    Int.emod_nonneg (t + s + rho) (ne_of_gt hmpos)
  have hzmod_lt : (t + s + rho) % m < m :=
    Int.emod_lt_of_pos (t + s + rho) hmpos
  have hz_split : t + s + rho = m * ((t + s + rho) / m) + (t + s + rho) % m := by
    have h := Int.emod_def (t + s + rho) m
    linarith
  -- Rewrite `x + y + ρ = (i+j+κ) m + (z % m)` in `ℤ`.
  have hxyZ : (x : ℤ) + (y : ℤ) + rho =
      ((i : ℤ) + (j : ℤ) + carry S i j x y) * m + (t + s + rho) % m := by
    have ht_def : (x : ℤ) = (i : ℤ) * m + t := by
      unfold t shiftCoord; ring
    have hs_def : (y : ℤ) = (j : ℤ) * m + s := by
      unfold s shiftCoord; ring
    have hz_split' : t + s + rho = m * carry S i j x y + (t + s + rho) % m := by
      rw [← hκ] at hz_split
      exact hz_split
    calc (x : ℤ) + (y : ℤ) + rho = ((i : ℤ) + (j : ℤ)) * m + (t + s + rho) := by
          rw [ht_def, hs_def]; ring
      _ = ((i : ℤ) + (j : ℤ)) * m + (m * carry S i j x y + (t + s + rho) % m) := by
          nth_rewrite 1 [hz_split']
          ring
      _ = ((i : ℤ) + (j : ℤ) + carry S i j x y) * m + (t + s + rho) % m := by
          ring
  -- The level index `K = i + j + κ` is a natural number since `i,j ≥ 1` and `κ ≥ -1`.
  have hK_nonneg : 0 ≤ (i : ℤ) + (j : ℤ) + carry S i j x y := by
    have : (-1 : ℤ) ≤ carry S i j x y := by
      have hmem := hκ_range
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    have hiZ : (1 : ℤ) ≤ i := by exact_mod_cast hi
    have hjZ : (1 : ℤ) ≤ j := by exact_mod_cast hj
    linarith
  let K : ℕ := ((i : ℤ) + (j : ℤ) + carry S i j x y).toNat
  have hK_cast : (K : ℤ) = (i : ℤ) + (j : ℤ) + carry S i j x y :=
    Int.toNat_of_nonneg hK_nonneg
  -- Put `r = (z % m).toNat`; then `x + y + ρ = K m + r` in `ℕ` with `r < m`.
  let r : ℕ := ((t + s + rho) % m).toNat
  have hr_cast : (r : ℤ) = (t + s + rho) % m :=
    Int.toNat_of_nonneg hzmod_nonneg
  have hr_lt : r < S.mult := by
    have : (r : ℤ) < (S.mult : ℤ) := by
      rw [hr_cast]; exact hzmod_lt
    exact_mod_cast this
  have hxyNatZ : ((x + y + S.rho : ℕ) : ℤ) = (K : ℤ) * (S.mult : ℤ) + (r : ℤ) := by
    have hcast : ((x + y + S.rho : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) + rho := by
      push_cast; ring
    rw [hcast, hxyZ, hK_cast, hr_cast]
  have hxyNat : x + y + S.rho = K * S.mult + r := by
    exact_mod_cast hxyNatZ
  -- Division by `m` now gives `levelOf S (x + y) = K`.
  have hdiv : (x + y + S.rho) / S.mult = K := by
    rw [hxyNat]
    apply Nat.div_eq_of_lt_le
    · exact Nat.le_add_right _ _
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  have hlevel : Paper28Section2.levelOf S (x + y) = K := by
    unfold Paper28Section2.levelOf
    exact hdiv
  refine ⟨hκ_range, ?_, ?_⟩
  · rw [hlevel, hK_cast]
  · intro hfirst
    -- If one level is `1`, its shifted coordinate is at least `1`, so `z > 0`.
    have hzpos : 0 < t + s + rho := by
      rcases hfirst with hi1 | hj1
      · have ht1 : 1 ≤ t := by
          have hx1 : x ∈ S.Xlevel 1 := by rwa [hi1] at hx
          have h := shiftCoord_ge_one_of_Xlevel_one (S := S) hx1
          simpa [t, hi1] using h
        linarith [hs.1]
      · have hs1 : 1 ≤ s := by
          have hy1 : y ∈ S.Xlevel 1 := by rwa [hj1] at hy
          have h := shiftCoord_ge_one_of_Xlevel_one (S := S) hy1
          simpa [s, hj1] using h
        linarith [ht.1]
    rw [hκ]
    exact Int.ediv_nonneg (le_of_lt hzpos) (le_of_lt hmpos)


/-! ## `prop:delta`: support of the top decomposable level and the `δ` bound -/

/-- A positive Apéry element lies in a positive level. -/
lemma levelOf_pos_of_pos {S : NS} {a : ℕ} (ha : a ∈ S.apery) (hapos : 0 < a) :
    1 ≤ Paper28Section2.levelOf S a := by
  by_contra h
  have h0 : Paper28Section2.levelOf S a = 0 := by omega
  have hlev : S.inLevel 0 a :=
    (Paper28Section2.inLevel_iff_levelOf S 0 a).mpr h0
  have hlt : a < S.mult - S.rho := by
    have := hlev.2
    simpa using this
  have hmem : a ∈ S := ((S.mem_apery).1 ha).1
  have hmle : S.mult ≤ a := S.mult_le hmem hapos
  have hrho := S.rho_lt_mult
  omega

/-- An Apéry element strictly below the conductor has level `< q`. -/
lemma levelOf_lt_q_of_apery_lt_conductor {S : NS} {a : ℕ} (ha : a ∈ S.apery)
    (hlt : a < S.conductor) : Paper28Section2.levelOf S a < S.q := by
  obtain ⟨ja, hjaq, hjalev⟩ := Paper28Section2.exists_level_of_apery (S := S) ha
  have hjeq : Paper28Section2.levelOf S a = ja :=
    (Paper28Section2.inLevel_iff_levelOf S ja a).mp hjalev
  rw [hjeq]
  by_contra hnot
  have hqeq : ja = S.q := by omega
  have hlevq : S.inLevel S.q a := by
    rw [← hqeq]
    exact hjalev
  have hc : S.conductor ≤ a := ((S.inLevel_q_iff).1 hlevq).1
  omega

/-- **Proposition `prop:delta`** (Paper 9, Section `sec:topheavy`): if
`α_q ≥ 1`, there are nonempty levels `1 ≤ i, j ≤ q-1` with
`|i + j - q| ≤ 1`; consequently
`|L(T)| = q-1 + ∑_{i=1}^{q-2}(q-1-i) α_i ≥ q + ⌊q/2⌋ - 2`, i.e.
`δ ≥ ⌊q/2⌋ - 1`. -/
theorem prop_delta (S : NS) (hq : 4 ≤ S.q) (hα : 1 ≤ S.alpha S.q) :
    (∃ i j : ℕ, 1 ≤ i ∧ i ≤ S.q - 1 ∧ 1 ≤ j ∧ j ≤ S.q - 1 ∧
      1 ≤ S.alpha i ∧ 1 ≤ S.alpha j ∧
      i + j ≤ S.q + 1 ∧ S.q ≤ i + j + 1) ∧
    S.q + S.q / 2 - 2 ≤ (truncNS S hq).L.card ∧
    S.q / 2 - 1 ≤ delta S hq := by
  -- `α_q ≥ 1` gives a decomposable top Apéry element `x`.
  have hαcard : 1 ≤ S.XqMinusP.card := by
    simpa [Paper7.alpha_q_eq_XqMinusP_card S] using hα
  obtain ⟨x, hxmem⟩ := Finset.card_pos.mp (by omega : 0 < S.XqMinusP.card)
  have hx' := (Paper7.mem_XqMinusP_iff_Xlevel_inter_Dset).1 hxmem
  obtain ⟨hxX, hxD⟩ := hx'
  -- Decompose `x = a + b` with `a, b ∈ S*`.
  obtain ⟨a, b, haS, hbS, hapos, hbpos, hxab⟩ := hxD
  -- Both summands are Apéry elements.
  have hxap : x ∈ S.apery := (S.mem_Xlevel).1 hxX |>.1
  have hap := lem_apersum hxap haS hbS hapos hbpos hxab
  -- Their levels.
  obtain ⟨i, hiq, hilev⟩ := Paper28Section2.exists_level_of_apery (S := S) hap.1
  obtain ⟨j, hjq, hjlev⟩ := Paper28Section2.exists_level_of_apery (S := S) hap.2
  have hia : a ∈ S.Xlevel i := (S.mem_Xlevel).2 ⟨hap.1, hilev⟩
  have hjb : b ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hap.2, hjlev⟩
  have hi1 : 1 ≤ i := by
    have := levelOf_pos_of_pos hap.1 hapos
    have hieq : Paper28Section2.levelOf S a = i :=
      (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
    omega
  have hj1 : 1 ≤ j := by
    have := levelOf_pos_of_pos hap.2 hbpos
    have hjeq : Paper28Section2.levelOf S b = j :=
      (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
    omega
  -- `x ∈ I_q` has level `q`, and `a + b < c + m`, forcing `i, j ≤ q - 1`.
  have hxlevq : S.inLevel S.q x := (S.mem_Xlevel).1 hxX |>.2
  have hxlt : x < S.conductor + S.mult := ((S.inLevel_q_iff).1 hxlevq).2
  have ham : S.mult ≤ a := S.mult_le haS hapos
  have hbm : S.mult ≤ b := S.mult_le hbS hbpos
  have ha_lt_c : a < S.conductor := by omega
  have hb_lt_c : b < S.conductor := by omega
  have hi_lt_q : i < S.q := by
    have h := levelOf_lt_q_of_apery_lt_conductor hap.1 ha_lt_c
    have hieq : Paper28Section2.levelOf S a = i :=
      (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
    omega
  have hj_lt_q : j < S.q := by
    have h := levelOf_lt_q_of_apery_lt_conductor hap.2 hb_lt_c
    have hjeq : Paper28Section2.levelOf S b = j :=
      (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
    omega
  -- The carry formula gives `q = i + j + κ` with `κ ∈ {-1,0,1}`.
  have hc := lem_carry S hi1 hj1 hia hjb
  obtain ⟨hκmem, hlevel, _⟩ := hc
  have hxlevel : Paper28Section2.levelOf S (a + b) = S.q := by
    rw [← hxab]
    exact (Paper28Section2.inLevel_iff_levelOf S S.q x).mp hxlevq
  have hsum : (i : ℤ) + (j : ℤ) + carry S i j a b = (S.q : ℤ) := by
    rw [← hlevel, hxlevel]
  have hκmem' : carry S i j a b = -1 ∨ carry S i j a b = 0 ∨
      carry S i j a b = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hκmem
  have hle1 : i + j ≤ S.q + 1 := by
    have : ((i + j : ℕ) : ℤ) ≤ (S.q : ℤ) + 1 := by
      push_cast
      rcases hκmem' with h | h | h <;> linarith
    exact_mod_cast this
  have hle2 : S.q ≤ i + j + 1 := by
    have : (S.q : ℤ) ≤ ((i + j : ℕ) : ℤ) + 1 := by
      push_cast
      rcases hκmem' with h | h | h <;> linarith
    exact_mod_cast this
  -- Positivity of the two α-counts.
  have hαi : 1 ≤ S.alpha i := by
    have hcard : 1 ≤ (S.Xlevel i).card := Finset.card_pos.mpr ⟨a, hia⟩
    have heq : S.alpha i = (S.Xlevel i).card := by
      unfold NS.alpha
      rw [if_pos hi_lt_q]
    omega
  have hαj : 1 ≤ S.alpha j := by
    have hcard : 1 ≤ (S.Xlevel j).card := Finset.card_pos.mpr ⟨b, hjb⟩
    have heq : S.alpha j = (S.Xlevel j).card := by
      unfold NS.alpha
      rw [if_pos hj_lt_q]
    omega
  have hδ : S.q / 2 - 1 ≤ delta S hq := by
      rw [delta_eq_sum S hq]
      -- Extend the sum to `Icc 1 (q-1)` (the last term vanishes).
      let w : ℕ → ℕ := fun k => S.q - 1 - k
      have hsum_eq : (∑ k ∈ Finset.Icc 1 (S.q - 2), w k * S.alpha k) =
          ∑ k ∈ Finset.Icc 1 (S.q - 1), w k * S.alpha k := by
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_Icc] at hx ⊢
          omega
        · intro x hx hxnot
          simp only [Finset.mem_Icc] at hx hxnot
          have hxeq : x = S.q - 1 := by omega
          subst hxeq
          simp [w]
      rw [hsum_eq]
      by_cases hij : i = j
      · -- One index: contribution `w i α_i ≥ w i ≥ ⌊q/2⌋ - 1`.
        subst hij
        have hmem : i ∈ Finset.Icc 1 (S.q - 1) := by
          simp only [Finset.mem_Icc]
          omega
        have hsingle : w i * S.alpha i ≤
            ∑ k ∈ Finset.Icc 1 (S.q - 1), w k * S.alpha k :=
          Finset.single_le_sum
            (f := fun k => w k * S.alpha k)
            (by intro k _; exact Nat.zero_le _) hmem
        have hw_le : w i ≤ w i * S.alpha i := by
          have := Nat.mul_le_mul_left (w i) hαi
          simpa using this
        have hw : S.q / 2 - 1 ≤ w i := by
          unfold w
          have h2 : 2 * i ≤ S.q + 1 := by omega
          omega
        exact le_trans hw (le_trans hw_le hsingle)
      · -- Two distinct indices: contribution `w_i + w_j ≥ q - 3 ≥ ⌊q/2⌋ - 1`.
        have hpair_sub : ({i, j} : Finset ℕ) ⊆ Finset.Icc 1 (S.q - 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_Icc]
          rcases hx with rfl | rfl <;> omega
        have hpair_le := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
          (fun x _ _ => Nat.zero_le (w x * S.alpha x))
        have hpair_val : (∑ k ∈ ({i, j} : Finset ℕ), w k * S.alpha k) =
            w i * S.alpha i + w j * S.alpha j := by
          rw [Finset.sum_pair hij]
        rw [hpair_val] at hpair_le
        have hwi : w i ≤ w i * S.alpha i := by
          have := Nat.mul_le_mul_left (w i) hαi
          simpa using this
        have hwj : w j ≤ w j * S.alpha j := by
          have := Nat.mul_le_mul_left (w j) hαj
          simpa using this
        have hwsum : S.q - 3 ≤ w i + w j := by
          unfold w
          omega
        have hfl : S.q / 2 - 1 ≤ S.q - 3 := by omega
        omega
  have htr := L_trunc_card_eq S hq
  refine ⟨⟨i, j, hi1, by omega, hj1, by omega, hαi, hαj, hle1, hle2⟩, ?_, hδ⟩
  · omega


/-! ## `lem:levelpairs`: level-pair inclusion bound -/

/-- The sumset `A + B = {a + b : a ∈ A, b ∈ B}` of two finite sets of
natural numbers. -/
noncomputable def sumset (A B : Finset ℕ) : Finset ℕ :=
  A.biUnion (fun a => B.image (fun b => a + b))

lemma mem_sumset {A B : Finset ℕ} {x : ℕ} :
    x ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, x = a + b := by
  unfold sumset
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- The level-pair excess `η_k = α_k - p_k` for `2 ≤ k ≤ q-1`, and
`η_q = α_q`. -/
noncomputable def eta (S : NS) (k : ℕ) : ℕ :=
  if k = S.q then S.alpha S.q else S.alpha k - S.p k

/-- The index set of level pairs contributing to level `k`:
`1 ≤ i, j ≤ k-1` and `|i + j - k| ≤ 1`. -/
noncomputable def levelPairSet (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (k - 1)) ×ˢ (Finset.Icc 1 (k - 1))).filter
    (fun p => p.1 + p.2 ≤ k + 1 ∧ k ≤ p.1 + p.2 + 1)

lemma mem_levelPairSet {k i j : ℕ} :
    (i, j) ∈ levelPairSet k ↔
      1 ≤ i ∧ i ≤ k - 1 ∧ 1 ≤ j ∧ j ≤ k - 1 ∧
        i + j ≤ k + 1 ∧ k ≤ i + j + 1 := by
  unfold levelPairSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- The finite union of the contributing level-pair sumsets. -/
noncomputable def levelPairUnion (S : NS) (k : ℕ) : Finset ℕ :=
  (levelPairSet k).biUnion (fun p => sumset (S.Xlevel p.1) (S.Xlevel p.2))

/-- For `2 ≤ k ≤ q`, `η_k` is the number of decomposable Apéry elements in
level `k`: `η_k = |X_k \ P|`. -/
lemma eta_eq_card_decomp (S : NS) {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ S.q) :
    eta S k = ((S.Xlevel k).filter (fun x => x ∉ S.primitives)).card := by
  unfold eta
  by_cases hkqeq : k = S.q
  · rw [if_pos hkqeq]
    subst hkqeq
    -- `XqMinusP` is definitionally `(Xlevel q).filter (· ∉ primitives)`.
    rw [Paper7.alpha_q_eq_XqMinusP_card S]
    rfl
  · rw [if_neg hkqeq]
    -- `p_k = |Plevel k|` equals `|(Xlevel k).filter primitives|`.
    have hk_lt : k < S.q := by omega
    have hα : S.alpha k = (S.Xlevel k).card := by
      unfold NS.alpha
      rw [if_pos hk_lt]
    have hP : S.Plevel k = (S.Xlevel k).filter (fun x => x ∈ S.primitives) := by
      ext x
      constructor
      · intro hx
        rcases (S.mem_Plevel).1 hx with ⟨hxS, hxlev, hxprim⟩
        have hxap : x ∈ S.apery := by
          -- primitives in level `k ≥ 2` are Apéry elements
          exact ((S.mem_Xlevel).1 (Paper7.Plevel_subset_Xlevel_of_two_le hk2 hx)).1
        exact Finset.mem_filter.mpr
          ⟨(S.mem_Xlevel).2 ⟨hxap, hxlev⟩, hxprim⟩
      · intro hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxprim⟩
        rcases (S.mem_Xlevel).1 hxX with ⟨hxap, hxlev⟩
        have hxS : x ∈ S := ((S.mem_apery).1 hxap).1
        exact (S.mem_Plevel).2 ⟨hxS, hxlev, hxprim⟩
    have hp : S.p k = ((S.Xlevel k).filter (fun x => x ∈ S.primitives)).card := by
      unfold NS.p
      rw [hP]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := S.Xlevel k) (p := fun x => x ∈ S.primitives)
    rw [hα, hp]
    omega

/-- **Lemma `lem:levelpairs`** (Paper 9, Section `sec:topheavy`): for
`2 ≤ k ≤ q`, the excess level count is bounded by the sum of the level-pair
sumset sizes over pairs `1 ≤ i, j ≤ k-1` with `|i+j-k| ≤ 1`. -/
theorem lem_levelpairs (S : NS) {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ S.q) :
    eta S k ≤
      ∑ p ∈ levelPairSet k,
        (sumset (S.Xlevel p.1) (S.Xlevel p.2)).card := by
  -- Replace `η_k` by the cardinality of the decomposable Apéry elements.
  rw [eta_eq_card_decomp S hk2 hkq]
  -- Every such element is in the union of the contributing pair sumsets.
  have hsub : (S.Xlevel k).filter (fun x => x ∉ S.primitives) ⊆ levelPairUnion S k := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxnotprim⟩
    rcases (S.mem_Xlevel).1 hxX with ⟨hxap, hxlev⟩
    have hxS : x ∈ S := ((S.mem_apery).1 hxap).1
    -- `x` is positive because `k ≥ 2`.
    have hxpos : 0 < x := by
      have hlo : k * S.mult - S.rho ≤ x := hxlev.1
      have hmul : 2 * S.mult ≤ k * S.mult := Nat.mul_le_mul_right S.mult hk2
      have hrho := S.rho_lt_mult
      have hm := S.mult_pos
      have : S.mult < k * S.mult - S.rho := by
        have h2 : 2 * S.mult - S.rho ≤ k * S.mult - S.rho :=
          Nat.sub_le_sub_right hmul S.rho
        omega
      omega
    -- `x` is decomposable.
    have hxD : x ∈ Paper7.Dset S :=
      (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2
        (by intro hp; exact hxnotprim ((S.mem_primitives).2 hp))
    obtain ⟨a, b, hap, hbp, hapos, hbpos, hxab⟩ :=
      lem_apersum_exists hxap hxD
    -- Their levels `i`, `j`.
    obtain ⟨i, hiq, hilev⟩ := Paper28Section2.exists_level_of_apery (S := S) hap
    obtain ⟨j, hjq, hjlev⟩ := Paper28Section2.exists_level_of_apery (S := S) hbp
    have haX : a ∈ S.Xlevel i := (S.mem_Xlevel).2 ⟨hap, hilev⟩
    have hbX : b ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hbp, hjlev⟩
    have hi1 : 1 ≤ i := by
      have h := levelOf_pos_of_pos hap hapos
      have heq : Paper28Section2.levelOf S a = i :=
        (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
      omega
    have hj1 : 1 ≤ j := by
      have h := levelOf_pos_of_pos hbp hbpos
      have heq : Paper28Section2.levelOf S b = j :=
        (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
      omega
    -- `a, b < c`, so their levels are `< q`.
    have hxupper : x < (k + 1) * S.mult - S.rho := hxlev.2
    have hbm : S.mult ≤ b := S.mult_le ((S.mem_apery).1 hbp).1 hbpos
    have ham : S.mult ≤ a := S.mult_le ((S.mem_apery).1 hap).1 hapos
    have ha_lt_c : a < S.conductor := by
      have hck : (k + 1) * S.mult - S.rho ≤ S.conductor + S.mult := by
        have hkq' : k + 1 ≤ S.q + 1 := by omega
        have hmul : (k + 1) * S.mult ≤ (S.q + 1) * S.mult :=
          Nat.mul_le_mul_right S.mult hkq'
        have hsub := Nat.sub_le_sub_right hmul S.rho
        rw [S.q_succ_mul_sub_rho] at hsub
        exact hsub
      omega
    have hb_lt_c : b < S.conductor := by
      have hck : (k + 1) * S.mult - S.rho ≤ S.conductor + S.mult := by
        have hkq' : k + 1 ≤ S.q + 1 := by omega
        have hmul : (k + 1) * S.mult ≤ (S.q + 1) * S.mult :=
          Nat.mul_le_mul_right S.mult hkq'
        have hsub := Nat.sub_le_sub_right hmul S.rho
        rw [S.q_succ_mul_sub_rho] at hsub
        exact hsub
      omega
    have hi_lt_q : i < S.q := by
      have h := levelOf_lt_q_of_apery_lt_conductor hap ha_lt_c
      have heq : Paper28Section2.levelOf S a = i :=
        (Paper28Section2.inLevel_iff_levelOf S i a).mp hilev
      omega
    have hj_lt_q : j < S.q := by
      have h := levelOf_lt_q_of_apery_lt_conductor hbp hb_lt_c
      have heq : Paper28Section2.levelOf S b = j :=
        (Paper28Section2.inLevel_iff_levelOf S j b).mp hjlev
      omega
    -- The carry formula `k = i + j + κ` with `κ ∈ {-1,0,1}`.
    have hc := lem_carry S hi1 hj1 haX hbX
    obtain ⟨hκmem, hlevel, hκnonneg⟩ := hc
    have hxlev_eq : Paper28Section2.levelOf S x = k :=
      (Paper28Section2.inLevel_iff_levelOf S k x).mp hxlev
    have hsum : (i : ℤ) + (j : ℤ) + carry S i j a b = (k : ℤ) := by
      rw [← hlevel, ← hxab, hxlev_eq]
    have hκmem' : carry S i j a b = -1 ∨ carry S i j a b = 0 ∨
        carry S i j a b = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hκmem
    -- `i, j ≤ k - 1` (using `κ ≥ 0` when a level is `1`).
    have hi_le : i ≤ k - 1 := by
      by_contra hnot
      have hik : k ≤ i := by omega
      have hikZ : (k : ℤ) ≤ (i : ℤ) := by exact_mod_cast hik
      have hjκ : (j : ℤ) + carry S i j a b ≤ 0 := by linarith
      have hj1Z : (1 : ℤ) ≤ j := by exact_mod_cast hj1
      have hκlow : (-1 : ℤ) ≤ carry S i j a b := by omega
      have hj_eq_one : j = 1 := by
        have : (j : ℤ) = 1 := by omega
        exact_mod_cast this
      have hκ_eq_neg : carry S i j a b = -1 := by omega
      have hnonneg := hκnonneg (Or.inr hj_eq_one)
      omega
    have hj_le : j ≤ k - 1 := by
      by_contra hnot
      have hjk : k ≤ j := by omega
      have hjkZ : (k : ℤ) ≤ (j : ℤ) := by exact_mod_cast hjk
      have hiκ : (i : ℤ) + carry S i j a b ≤ 0 := by linarith
      have hi1Z : (1 : ℤ) ≤ i := by exact_mod_cast hi1
      have hκlow : (-1 : ℤ) ≤ carry S i j a b := by omega
      have hi_eq_one : i = 1 := by
        have : (i : ℤ) = 1 := by omega
        exact_mod_cast this
      have hκ_eq_neg : carry S i j a b = -1 := by omega
      have hnonneg := hκnonneg (Or.inl hi_eq_one)
      omega
    -- The pair is in `levelPairSet k`.
    have hpair : (i, j) ∈ levelPairSet k := by
      rw [mem_levelPairSet]
      refine ⟨hi1, hi_le, hj1, hj_le, ?_, ?_⟩
      · have : ((i + j : ℕ) : ℤ) ≤ (k : ℤ) + 1 := by
          push_cast
          rcases hκmem' with h | h | h <;> linarith
        exact_mod_cast this
      · have : (k : ℤ) ≤ ((i + j : ℕ) : ℤ) + 1 := by
          push_cast
          rcases hκmem' with h | h | h <;> linarith
        exact_mod_cast this
    -- `x = a + b` lies in the corresponding sumset.
    have hxsum : x ∈ sumset (S.Xlevel i) (S.Xlevel j) := by
      rw [mem_sumset]
      exact ⟨a, haX, b, hbX, hxab⟩
    -- Hence `x` is in the union.
    unfold levelPairUnion
    rw [Finset.mem_biUnion]
    exact ⟨(i, j), hpair, hxsum⟩
  -- Cardinality comparison with the union and the sum over pairs.
  calc ((S.Xlevel k).filter (fun x => x ∉ S.primitives)).card
      ≤ (levelPairUnion S k).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ levelPairSet k,
          (sumset (S.Xlevel p.1) (S.Xlevel p.2)).card :=
        Finset.card_biUnion_le

end Paper9
end NumericalSemigroup
