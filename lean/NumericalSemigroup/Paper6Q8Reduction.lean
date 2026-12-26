import NumericalSemigroup.Paper6Q8LP
import NumericalSemigroup.Paper6Q8CellBridge
import NumericalSemigroup.Paper6Q8Feasible
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.Paper6ConstraintsSC

/-!
# Paper 6: semantic reduction for `lem:q8lp`

This module connects the concrete numerical-semigroup data (`S : NS` with
`q = 8`, `p_7 = 0`, `3 ≤ n ≤ 8`) to the finite profile-cell predicate
`Paper6Q8.Q8Feasible` of `Paper6Q8.LP`.  It reuses the checked analytic
semantic layer of `Paper6Q8Feasible` (`Q8LP.xOf_primal`,
`Q8LP.lp_objective_bound`) for the base constraints and objective, and
proves the additional scaling/capacity rows used by the exact certificate
package (Lemmas `lem:sc` and `lem:ckpm`).
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace Paper6Q8

noncomputable section

/-! ## Profile and type conversion -/

/-- The six-entry profile of `S` shifted to `Fin 6` indexing:
`pOf S u = p_{u+1}(S)`. -/
def pOf (S : NS) : Fin 6 → ℕ := fun u => S.p (u.1 + 1)

/-- Expand a six-term `Icc` sum into its six explicit summands. -/
lemma sum_Icc1_6 {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ j ∈ (Finset.Icc 1 6 : Finset ℕ), f j) =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (6 : ℕ) = 5 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 5 + 1)]
  rw [show (5 : ℕ) = 4 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 4 + 1)]
  rw [show (4 : ℕ) = 3 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3 + 1)]
  rw [show (3 : ℕ) = 2 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1)]
  rw [show (2 : ℕ) = 1 + 1 by norm_num,
    Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1)]
  simp [add_assoc]

/-- The profile sum `∑_{u=1}^6 p_u` equals the total number of primitive
elements below the conductor when `q = 8` and `p_7 = 0`. -/
lemma profileSum_pOf {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0) :
    profileSum (pOf S) = S.Pleft.card := by
  classical
  have hcard := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
  rw [hq] at hcard
  have hI : (Finset.Icc 1 7 : Finset ℕ) =
      insert 7 (Finset.Icc 1 6) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h7 : (7 : ℕ) ∉ Finset.Icc 1 6 := by
    simp only [Finset.mem_Icc]; omega
  rw [hI, Finset.sum_insert h7, hp7, zero_add] at hcard
  -- Expand the Fin 6 sum.
  have hsum : profileSum (pOf S) =
      S.p 1 + S.p 2 + S.p 3 + S.p 4 + S.p 5 + S.p 6 := by
    unfold profileSum pOf
    rw [Fin.sum_univ_six]
    norm_num
  rw [hsum, ← sum_Icc1_6 (fun j => S.p j)]
  exact hcard.symm

/-- The profile is a valid `q = 8` profile. -/
lemma isQ8Profile_pOf {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    (hn3 : 3 ≤ S.Pleft.card) (hn8 : S.Pleft.card ≤ 8) :
    IsQ8Profile (pOf S) := by
  refine ⟨?_, ?_, ?_⟩
  · change 1 ≤ S.p 1
    exact GeneralProfileBands.p_one_pos (S := S)
  · rw [profileSum_pOf hq hp7]; exact hn3
  · rw [profileSum_pOf hq hp7]; exact hn8

/-- `bCount (pOf S) u = bOf S u`. -/
lemma bCount_pOf (S : NS) (u : Fin 6) :
    bCount (pOf S) u = Q8LP.bOf S u := by
  unfold bCount pOf Q8LP.bOf
  by_cases hu : u.1 = 0
  · simp [hu]
  · simp [hu]

/-- Convert a count vector `τ : Tau` with `2 ≤ r ≤ 8` to `Q8LP.TypeIdx`. -/
def toQ8Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 8) : Q8LP.TypeIdx :=
  ⟨τ, by
    change Q8LP.idxSum τ ∈ (Finset.Icc 2 8 : Finset ℕ)
    rw [Finset.mem_Icc]
    exact h⟩

lemma rOf_toQ8Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 8) :
    Q8LP.rOf (toQ8Type τ h) = tauR τ := rfl

lemma sumLev_toQ8Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 8) :
    Q8LP.sumLev (toQ8Type τ h) = tauS τ := rfl

lemma n1Of_toQ8Type (τ : Tau) (h : 2 ≤ tauR τ ∧ tauR τ ≤ 8) :
    Q8LP.n1Of (toQ8Type τ h) = tauN1 τ := rfl

/-- The c₁ coefficient of a type is `n₁ - r + 1`. -/
lemma c1_cast (τ : Tau) :
    (c1 τ : ℚ) = (tauN1 τ : ℚ) - (tauR τ : ℚ) + 1 := by
  unfold c1
  push_cast
  ring

/-- Type capacities agree between `Paper6Q8.cap` and `Q8LP.capOf`. -/
lemma cap_pOf_eq_capOf (S : NS) (τ : Tau)
    (h : 2 ≤ tauR τ ∧ tauR τ ≤ 8) :
    cap (pOf S) τ = Q8LP.capOf S (toQ8Type τ h) := by
  unfold cap Q8LP.capOf
  apply Finset.prod_congr rfl
  intro u _
  have hcnt : Q8LP.cnt (toQ8Type τ h) u = (τ u : ℕ) := rfl
  rw [hcnt, ← bCount_pOf S u]
  by_cases hzero : (τ u : ℕ) = 0
  · simp [hzero]
  · simp [hzero]

/-- The degree-one band number `h1` agrees with `Q8LP.H1Of`. -/
lemma h1_eq_H1Of (S : NS) {w : ℕ} (hw1 : 1 ≤ w) (hw8 : w ≤ 8) :
    h1 (pOf S) w = Q8LP.H1Of (fun j => S.p j) w := by
  have hsum : (∑ j ∈ (Finset.Icc 1 (min w 6) : Finset ℕ), S.p j) =
      (if 1 ≤ w then S.p 1 else 0) + (if 2 ≤ w then S.p 2 else 0) +
        (if 3 ≤ w then S.p 3 else 0) + (if 4 ≤ w then S.p 4 else 0) +
        (if 5 ≤ w then S.p 5 else 0) + (if 6 ≤ w then S.p 6 else 0) := by
    interval_cases w <;> simp [Finset.sum_Icc_succ_top]
  unfold h1 Q8LP.H1Of
  rw [hsum, Fin.sum_univ_six]
  simp [pOf, add_assoc]

/-! ## Exact-length strata and the primal vector `x` -/

/-- A `gStratum` element of exact length `r` at level `j` has `r ≤ j ≤ q`. -/
lemma gStratum_level_bounds {S : NS} {j r x : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ Depth5Gen.gStratum S S.Pleft j r) :
    r ≤ j ∧ j ≤ S.q := by
  have hx' := Depth5Gen.mem_gStratum.mp hx
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j hx'.1
  have hlev : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  have hap : S.IsApery x := Section5.Xlevel_isApery hxX
  have hge : r * S.mult ≤ x :=
    Section5.sumExact_ge (Depth5Gen.Pleft_ge_mult S) hx'.2.1
  have hup : x < (j + 1) * S.mult - S.rho := Section5.Xlevel_lt_upper hxX
  have hρ := S.rho_lt_mult
  have hm := S.mult_pos
  constructor
  · by_contra hlt
    have hstep : j + 1 ≤ r := by omega
    have hmul : (j + 1) * S.mult ≤ r * S.mult :=
      Nat.mul_le_mul_right S.mult hstep
    omega
  · obtain ⟨j', hj'q, hj'⟩ :=
      Depth5Bands.exists_level_of_apery ((S.mem_apery).2 hap)
    have heq : j' = j := Section5.inLevel_unique hj' hlev
    omega

/-- If the type fibre at level `j` is nonempty, its type is a valid sparse
type (`IsQ8Type`). -/
lemma isQ8Type_of_pos {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {τ : Tau} (hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 8) {j : ℕ}
    (hpos : 0 < (Q8LP.stratumType S (toQ8Type τ hvalid) j).card) :
    IsQ8Type (pOf S) τ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  unfold Q8LP.stratumType at hx
  rcases Finset.mem_filter.mp hx with ⟨hxG, htype⟩
  have hxG' := Depth5Gen.mem_gStratum.mp hxG
  have hxsum : x ∈ Section5.sumExact S.Pleft (Q8LP.rOf (toQ8Type τ hvalid)) :=
    hxG'.2.1
  have hr8 : Q8LP.rOf (toQ8Type τ hvalid) ≤ 8 := by
    rw [rOf_toQ8Type]; exact hvalid.2
  have hm : Q8LP.repSym S.Pleft (r := Q8LP.rOf (toQ8Type τ hvalid)) x ∈
      S.Pleft.sym (Q8LP.rOf (toQ8Type τ hvalid)) :=
    Q8LP.repSym_mem S.Pleft hxsum
  have hmB : ∀ a ∈ Q8LP.repSym S.Pleft (r := Q8LP.rOf (toQ8Type τ hvalid)) x,
      a ∈ Q8LP.Bset8 S :=
    Q8LP.repSym_mem_Bset (S := S) hq hxG
  have htypefun :
      Q8LP.idxOfSym S (Q8LP.repSym S.Pleft (r := Q8LP.rOf (toQ8Type τ hvalid)) x) =
        τ := by
    simpa [toQ8Type] using htype
  refine ⟨hvalid.1, hvalid.2, ?_⟩
  intro u hu
  -- The count of level `u+1` in the representative is `τ u`.
  have hcount : Q8LP.symCount S u
      (Q8LP.repSym S.Pleft (r := Q8LP.rOf (toQ8Type τ hvalid)) x) = (τ u : ℕ) := by
    have happly := congrFun htypefun u
    have happly' := congrArg (fun z : Fin 9 => (z : ℕ)) happly
    rw [Q8LP.idxOfSym_apply S _ hr8 u] at happly'
    exact happly'
  have hcountpos : 0 < Q8LP.symCount S u
      (Q8LP.repSym S.Pleft (r := Q8LP.rOf (toQ8Type τ hvalid)) x) := by omega
  have hsum := Q8LP.symCount_eq_sum_ble
    (S := S) (m := Q8LP.repSym S.Pleft (r := Q8LP.rOf (toQ8Type τ hvalid)) x)
    hmB u
  have hne : (∑ a ∈ Q8LP.Ble S u,
      Multiset.count a (Q8LP.repSym S.Pleft
        (r := Q8LP.rOf (toQ8Type τ hvalid)) x : Multiset ℕ)) ≠ 0 := by
    rw [← hsum]; omega
  obtain ⟨a, ha, hnecount⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hBne : (Q8LP.Ble S u).Nonempty := ⟨a, ha⟩
  have hcard : 0 < (Q8LP.Ble S u).card := Finset.card_pos.mpr hBne
  have hBcard := Q8LP.Ble_card (S := S) hq u
  have hbpos : 0 < Q8LP.bOf S u := by omega
  rw [bCount_pOf S u]
  exact hbpos

/-- For a cell `c ∈ cells36` containing `α`, the endpoints bound `α`. -/
lemma cell_bounds_of_contains {c : Q8LP.Cell} (hc : c ∈ Q8LP.cells36) {α : ℚ}
    (hcont : Q8LP.CellContains c α) : c.lam ≤ α ∧ α ≤ c.upper := by
  unfold Q8LP.CellContains at hcont
  cases hio : c.isOpen with
  | true =>
      simp [hio] at hcont
      exact ⟨le_of_lt hcont.1, le_of_lt hcont.2⟩
  | false =>
      simp [hio] at hcont
      obtain ⟨_, _, _, _, _, _, hlamu, _, _⟩ :=
        Q8LP.cells36_point_spec hc hio
      exact ⟨le_of_eq hcont.symm, by rw [hcont, hlamu]⟩

/-- If the type fibre of `τ` at level `j` is nonempty, then `j` lies in the
`Q8LP` cell level window `levelOK` of `Paper6Q8.LP`. -/
lemma levelOK_of_pos {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {τ : Tau} (hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 8) {j : ℕ}
    (hpos : 0 < (Q8LP.stratumType S (toQ8Type τ hvalid) j).card) :
    levelOK (ofQ8Cell cQ) τ j := by
  classical
  let τ' : Q8LP.TypeIdx := toQ8Type τ hvalid
  have hrτ : Q8LP.rOf τ' = tauR τ := rfl
  have hSτ : Q8LP.sumLev τ' = tauS τ := rfl
  have hn1τ : Q8LP.n1Of τ' = tauN1 τ := rfl
  -- Level range `2 ≤ j ≤ 8` from the stratum bounds.
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  unfold Q8LP.stratumType at hx
  have hxG : x ∈ Depth5Gen.gStratum S S.Pleft j (Q8LP.rOf τ') :=
    (Finset.mem_filter.mp hx).1
  have hr1 : 1 ≤ Q8LP.rOf τ' := by omega
  have hboundsStratum := gStratum_level_bounds (S := S) hr1 hxG
  have hj2 : 2 ≤ j := by
    have : 2 ≤ Q8LP.rOf τ' := by rw [hrτ]; exact hvalid.1
    omega
  have hj8 : j ≤ 8 := by rw [← hq]; exact hboundsStratum.2
  have hjJ : j ∈ Q8LP.Jset := Finset.mem_Icc.mpr ⟨hj2, hj8⟩
  -- `Q8LP` cell window bounds.
  have hbounds := Q8LP.xOf_stratumType_bounds (S := S) hq hp7 hcQ hcontQ hα
    hjJ hx
  have hα0 : 0 ≤ α := by rw [hα]; exact Q8LP.alphaQ_nonneg S
  have hα1 : α < 1 := by rw [hα]; exact Q8LP.alphaQ_lt_one S
  have hcell := cell_bounds_of_contains hcQ hcontQ
  refine ⟨hj2, hj8, ?_, ?_, ?_⟩
  · -- `r ≤ j` from `loOf ≤ j` and `loOf = max r ...`.
    have hlo := Q8LP.loOf_eq_floor hcQ hcontQ hα0 hα1 τ'
    have hmaxle : max (Q8LP.rOf τ')
        (Int.floor ((Q8LP.sumLev τ' : ℚ) +
          ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α)).toNat ≤ j := by
      rw [← hlo]; exact hbounds.1
    have hrle : Q8LP.rOf τ' ≤ j := le_trans (le_max_left _ _) hmaxle
    have hcast : (Q8LP.rOf τ' : ℤ) ≤ (j : ℤ) := by exact_mod_cast hrle
    simpa [hrτ] using hcast
  · -- `tmin ≤ j`.
    have hlo := Q8LP.loOf_eq_floor hcQ hcontQ hα0 hα1 τ'
    have hmaxle : max (Q8LP.rOf τ')
        (Int.floor ((Q8LP.sumLev τ' : ℚ) +
          ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α)).toNat ≤ j := by
      rw [← hlo]; exact hbounds.1
    have hfl_nat_le : (Int.floor ((Q8LP.sumLev τ' : ℚ) +
        ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α)).toNat ≤ j :=
      le_trans (le_max_right _ _) hmaxle
    have hrt := Q8LP.rOf_le_tmin (τ := τ') hα0 hα1
    have hfl_nonneg : 0 ≤ Int.floor ((Q8LP.sumLev τ' : ℚ) +
        ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α) := by
      have hle : (Q8LP.rOf τ' : ℤ) ≤ Int.floor ((Q8LP.sumLev τ' : ℚ) +
          ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α) :=
        Int.le_floor.mpr hrt
      have hr0 : (0 : ℤ) ≤ (Q8LP.rOf τ' : ℤ) := by exact_mod_cast Nat.zero_le _
      linarith
    have hfl_le_j : Int.floor ((Q8LP.sumLev τ' : ℚ) +
        ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α) ≤ (j : ℤ) := by
      have hcast : ((Int.floor ((Q8LP.sumLev τ' : ℚ) +
          ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α)).toNat : ℤ) ≤
          (j : ℤ) := by exact_mod_cast hfl_nat_le
      have heq : ((Int.floor ((Q8LP.sumLev τ' : ℚ) +
          ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α)).toNat : ℤ) =
          Int.floor ((Q8LP.sumLev τ' : ℚ) +
            ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α) :=
        Int.toNat_of_nonneg hfl_nonneg
      omega
    -- Compare the floor with the `Paper6Q8` lower window.
    have hXeq : (Q8LP.sumLev τ' : ℚ) +
        ((Q8LP.n1Of τ' : ℚ) - (Q8LP.rOf τ' : ℚ) + 1) * α =
        (tauS τ : ℚ) + (c1 τ : ℚ) * α := by
      rw [hSτ, hn1τ, hrτ, c1_cast]
    rw [hXeq] at hfl_le_j
    have hsplit : Int.floor ((tauS τ : ℚ) + (c1 τ : ℚ) * α) =
        (tauS τ : ℤ) + Int.floor ((c1 τ : ℚ) * α) := by
      have hcast : (tauS τ : ℚ) = ((tauS τ : ℤ) : ℚ) := by push_cast; ring
      rw [hcast, add_comm, Int.floor_add_intCast]
      ring
    have hfloor_coeff_le : Int.floor ((c1 τ : ℚ) * leftEnd (ofQ8Cell cQ) τ) ≤
        Int.floor ((c1 τ : ℚ) * α) := by
      apply Int.floor_mono
      have hleft : leftEnd (ofQ8Cell cQ) τ =
          if 0 ≤ c1 τ then cQ.lam else cQ.upper := by
        unfold leftEnd c1 ofQ8Cell
        dsimp only
      rw [hleft]
      by_cases hc1 : 0 ≤ c1 τ
      · rw [if_pos hc1]
        exact mul_le_mul_of_nonneg_left hcell.1 (by exact_mod_cast hc1)
      · rw [if_neg hc1]
        have hneg : (c1 τ : ℚ) ≤ 0 := by
          have : c1 τ ≤ 0 := by omega
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonpos_left hcell.2 hneg
        -- `upper * c1 ≤ α * c1`
        nlinarith [hmul]
    -- Conclude `tmin ≤ j`.
    have hfloor_sum_le : (tauS τ : ℤ) + Int.floor ((c1 τ : ℚ) * α) ≤ (j : ℤ) := by
      rw [← hsplit]; exact hfl_le_j
    unfold tmin
    omega
  · -- `j ≤ tmax`.
    have hhi := Q8LP.hiOf_eq_ceil hcQ hcontQ hα0 hα1 τ'
    have hj_hi : j ≤ Q8LP.hiOf cQ τ' := hbounds.2
    rw [hhi] at hj_hi
    have hj_toNat : j ≤ (Int.ceil ((Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
        ((Q8LP.rOf τ' : ℚ) - 1) * α) - 1).toNat :=
      le_trans hj_hi (min_le_right _ _)
    -- Show the integer inside `toNat` is nonnegative, then bound it.
    have hterm_nonneg : 0 ≤ Int.ceil ((Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
        ((Q8LP.rOf τ' : ℚ) - 1) * α) - 1 := by
      by_contra hneg
      have hle : Int.ceil ((Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
          ((Q8LP.rOf τ' : ℚ) - 1) * α) - 1 ≤ 0 := le_of_lt (lt_of_not_ge hneg)
      have hz : (Int.ceil ((Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
          ((Q8LP.rOf τ' : ℚ) - 1) * α) - 1).toNat = 0 :=
        Int.toNat_of_nonpos hle
      omega
    have hj_le_ceil : (j : ℤ) ≤ Int.ceil ((Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
        ((Q8LP.rOf τ' : ℚ) - 1) * α) - 1 :=
      (Int.le_toNat hterm_nonneg).mp hj_toNat
    -- Compare α with λ in the ceiling.
    have hα_ge_lam : cQ.lam ≤ α := hcell.1
    have hrpos : 0 ≤ (Q8LP.rOf τ' : ℚ) - 1 := by
      have : 2 ≤ Q8LP.rOf τ' := by rw [hrτ]; exact hvalid.1
      have h1 : (1 : ℚ) ≤ (Q8LP.rOf τ' : ℚ) := by exact_mod_cast (by omega : 1 ≤ Q8LP.rOf τ')
      linarith
    have hX2le : (Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
          ((Q8LP.rOf τ' : ℚ) - 1) * α ≤
        (Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
          ((Q8LP.rOf τ' : ℚ) - 1) * cQ.lam := by
      have hmul := mul_le_mul_of_nonneg_left hα_ge_lam hrpos
      linarith
    have hceil_le := Int.ceil_mono hX2le
    have hceil_split : Int.ceil ((Q8LP.sumLev τ' : ℚ) + (Q8LP.rOf τ' : ℚ) -
          ((Q8LP.rOf τ' : ℚ) - 1) * cQ.lam) =
        (tauS τ : ℤ) + Int.ceil ((tauR τ : ℚ) -
          ((tauR τ : ℚ) - 1) * cQ.lam) := by
      rw [hSτ, hrτ]
      have hrearr : (tauS τ : ℚ) + (tauR τ : ℚ) -
          ((tauR τ : ℚ) - 1) * cQ.lam =
          ((tauR τ : ℚ) - ((tauR τ : ℚ) - 1) * cQ.lam) + ((tauS τ : ℤ) : ℚ) := by
        push_cast; ring
      rw [hrearr, Int.ceil_add_intCast]
      ring
    -- `tmax` equals that ceiling minus one.
    have htmax_eq : tmax (ofQ8Cell cQ) τ =
        (tauS τ : ℤ) + Int.ceil ((tauR τ : ℚ) -
          ((tauR τ : ℚ) - 1) * cQ.lam) - 1 := rfl
    rw [htmax_eq]
    omega

/-- The integer primal vector `x` constructed from the canonical type
representatives of exact-length strata, supported on the cell window. -/
def xNat (S : NS) (p : Fin 6 → ℕ) (c : Cell) (τ : Tau) (j : ℕ) : ℕ := by
  classical
  exact if h : IsQ8Type p τ ∧ levelOK c τ j then
    (Q8LP.stratumType S (toQ8Type τ ⟨h.1.1, h.1.2.1⟩) j).card else 0

/-- On a valid type, `xNat` equals (the natural-cardinality version of)
`Q8LP.xOf` at every level. -/
lemma xNat_cast_eq_xOf {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (τ : Tau) (hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 8) (j : ℕ) :
    (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ) =
      Q8LP.xOf S (toQ8Type τ hvalid) j := by
  classical
  let τ' : Q8LP.TypeIdx := toQ8Type τ hvalid
  unfold xNat Q8LP.xOf
  by_cases hjJ : j ∈ Q8LP.Jset
  · rw [if_pos hjJ]
    by_cases hzero : (Q8LP.stratumType S τ' j).card = 0
    · rw [hzero]
      split_ifs with hcond
      · have hteq : toQ8Type τ ⟨hcond.1.1, hcond.1.2.1⟩ = τ' := by
          apply Subtype.ext
          rfl
        have hst : Q8LP.stratumType S (toQ8Type τ ⟨hcond.1.1, hcond.1.2.1⟩) j = ∅ := by
          rw [hteq]
          exact Finset.card_eq_zero.mp hzero
        rw [hst]
        simp
      · simp
    · have hpos : 0 < (Q8LP.stratumType S τ' j).card := Nat.pos_of_ne_zero hzero
      have hisType : IsQ8Type (pOf S) τ :=
        isQ8Type_of_pos hq hp7 hvalid (by simpa [τ'] using hpos)
      have hOK : levelOK (ofQ8Cell cQ) τ j :=
        levelOK_of_pos hq hp7 hcQ hcontQ hα hvalid (by simpa [τ'] using hpos)
      split_ifs with hcond
      · norm_cast
      · exact absurd ⟨hisType, hOK⟩ hcond
  · rw [if_neg hjJ]
    split_ifs with hcond
    · exfalso
      have hj2 : 2 ≤ j := hcond.2.1
      have hj8 : j ≤ 8 := hcond.2.2.1
      exact hjJ (Finset.mem_Icc.mpr ⟨hj2, hj8⟩)
    · simp

/-- `xNat` vanishes when its defining condition fails. -/
lemma xNat_eq_zero_of_not {S : NS} {p : Fin 6 → ℕ} {c : Cell} {τ : Tau} {j : ℕ}
    (h : ¬ (IsQ8Type p τ ∧ levelOK c τ j)) :
    xNat S p c τ j = 0 := by
  unfold xNat
  exact dif_neg h

/-- `tauR` of a `Q8LP.TypeIdx` agrees with `rOf`. -/
lemma tauR_coe_typeIdx (τ' : Q8LP.TypeIdx) : tauR (τ' : Tau) = Q8LP.rOf τ' := rfl

/-- The fibre-count sum `β_{j,r}` of `xNat` agrees with the `Q8LP.xOf` sum. -/
lemma beta_cast_eq_sum_xOf {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (j r : ℕ) :
    (beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r : ℚ) =
      ∑ τ' : Q8LP.TypeIdx,
        if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0 := by
  classical
  by_cases hr : r ∈ (Finset.Icc 2 8 : Finset ℕ)
  · -- Work over the finite set of valid types of length `r`.
    let s : Finset Tau :=
      Finset.univ.filter (fun τ : Tau => 2 ≤ tauR τ ∧ tauR τ ≤ 8 ∧ tauR τ = r)
    let t : Finset Q8LP.TypeIdx :=
      Finset.univ.filter (fun τ' : Q8LP.TypeIdx => Q8LP.rOf τ' = r)
    have hL1 : (beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r : ℚ) =
        ∑ τ : Tau, (if IsQ8Type (pOf S) τ ∧ tauR τ = r ∧
            levelOK (ofQ8Cell cQ) τ j
          then (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ) else 0) := by
      unfold beta
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hc : IsQ8Type (pOf S) τ ∧ tauR τ = r ∧ levelOK (ofQ8Cell cQ) τ j
      · simp [hc]
      · simp [hc]
    have hL2 : (∑ τ : Tau, (if IsQ8Type (pOf S) τ ∧ tauR τ = r ∧
            levelOK (ofQ8Cell cQ) τ j
          then (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ) else 0)) =
        ∑ τ ∈ s, (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ) := by
      have hs : (∑ τ ∈ s, (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) =
          ∑ τ : Tau, if (2 ≤ tauR τ ∧ tauR τ ≤ 8 ∧ tauR τ = r)
            then (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ) else 0 := by
        dsimp only [s]
        rw [Finset.sum_filter]
      rw [hs]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hv : 2 ≤ tauR τ ∧ tauR τ ≤ 8 ∧ tauR τ = r
      · by_cases hpair : IsQ8Type (pOf S) τ ∧ levelOK (ofQ8Cell cQ) τ j
        · have hcond : IsQ8Type (pOf S) τ ∧ tauR τ = r ∧ levelOK (ofQ8Cell cQ) τ j :=
            ⟨hpair.1, hv.2.2, hpair.2⟩
          rw [if_pos hcond, if_pos hv]
        · have hcond : ¬ (IsQ8Type (pOf S) τ ∧ tauR τ = r ∧
              levelOK (ofQ8Cell cQ) τ j) := by
            intro h
            exact hpair ⟨h.1, h.2.2⟩
          have hz : xNat S (pOf S) (ofQ8Cell cQ) τ j = 0 :=
            xNat_eq_zero_of_not hpair
          rw [if_neg hcond, if_pos hv, hz]
          simp
      · have hcond_false : ¬ (IsQ8Type (pOf S) τ ∧ tauR τ = r ∧
            levelOK (ofQ8Cell cQ) τ j) := by
          intro hc
          exact hv ⟨hc.1.1, hc.1.2.1, hc.2.1⟩
        simp [hv, hcond_false]
    have hR : (∑ τ' : Q8LP.TypeIdx,
        if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) =
        ∑ τ' ∈ t, Q8LP.xOf S τ' j := by
      rw [← Finset.sum_filter]
    rw [hL1, hL2, hR]
    -- Reindex `s` by `t` via the subtype inclusion.
    symm
    refine Finset.sum_bij (fun (τ' : Q8LP.TypeIdx) (_ : τ' ∈ t) => (τ' : Tau))
      ?mem ?inj ?surj ?eq
    · intro τ' hτ'
      have hr' : Q8LP.rOf τ' = r := by
        simpa [t] using hτ'
      have hvalid : 2 ≤ tauR (τ' : Tau) ∧ tauR (τ' : Tau) ≤ 8 := by
        constructor
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q8LP.rOf_mem τ')).1
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q8LP.rOf_mem τ')).2
      have htreq : tauR (τ' : Tau) = r := by
        rw [tauR_coe_typeIdx, hr']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid.1, hvalid.2, htreq⟩
    · intro τ1 _ τ2 _ h
      exact Subtype.ext h
    · intro τ hτ
      have hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 8 ∧ tauR τ = r := by
        simpa [s] using hτ
      let τ' : Q8LP.TypeIdx := toQ8Type τ ⟨hvalid.1, hvalid.2.1⟩
      refine ⟨τ', ?_, rfl⟩
      have hr' : Q8LP.rOf τ' = r := by
        simpa [τ', rOf_toQ8Type] using hvalid.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
    · intro τ' _
      have hvalid : 2 ≤ tauR (τ' : Tau) ∧ tauR (τ' : Tau) ≤ 8 := by
        constructor
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q8LP.rOf_mem τ')).1
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q8LP.rOf_mem τ')).2
      have hcast := xNat_cast_eq_xOf (S := S) hq hp7 hcQ hcontQ hα
        (τ' : Tau) hvalid j
      have hτ'eq : toQ8Type (τ' : Tau) hvalid = τ' := by
        apply Subtype.ext; rfl
      have hcast' : (xNat S (pOf S) (ofQ8Cell cQ) (τ' : Tau) j : ℚ) =
          Q8LP.xOf S τ' j := by
        simpa [hτ'eq] using hcast
      exact hcast'.symm
  · -- Impossible length: both sides vanish.
    have hL : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r = 0 := by
      unfold beta
      apply Finset.sum_eq_zero
      intro τ _
      by_cases hc : IsQ8Type (pOf S) τ ∧ tauR τ = r ∧ levelOK (ofQ8Cell cQ) τ j
      · exfalso
        have h2 := hc.1.1
        have h8 := hc.1.2.1
        have he := hc.2.1
        exact hr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · simp [hc]
    rw [hL, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro τ' _
    by_cases hro : Q8LP.rOf τ' = r
    · exfalso; exact hr (by rw [← hro]; exact Q8LP.rOf_mem τ')
    · simp [hro]

/-- Type capacity for `xNat`. -/
lemma xNat_cap {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    (τ : Tau) (htype : IsQ8Type (pOf S) τ) :
    (∑ j ∈ Finset.range 9,
        xNat S (pOf S) (ofQ8Cell cQ) τ j) ≤ cap (pOf S) τ := by
  classical
  let hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 8 := ⟨htype.1, htype.2.1⟩
  let τ' : Q8LP.TypeIdx := toQ8Type τ hvalid
  have hsumQ : ((∑ j ∈ Finset.range 9,
        xNat S (pOf S) (ofQ8Cell cQ) τ j : ℕ) : ℚ) =
      ∑ j ∈ Q8LP.Jset, Q8LP.xOf S τ' j := by
    rw [Nat.cast_sum]
    have hterms : (∑ j ∈ Finset.range 9,
        (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) =
        ∑ j ∈ Finset.range 9, Q8LP.xOf S τ' j := by
      apply Finset.sum_congr rfl
      intro j _
      exact xNat_cast_eq_xOf hq hp7 hcQ hcontQ hα τ hvalid j
    rw [hterms]
    -- `xOf` vanishes outside `Jset`, and `Jset ⊆ range 9`.
    have hsubset : Q8LP.Jset ⊆ Finset.range 9 := by
      intro j hj
      have hjI : j ∈ Finset.Icc 2 8 := by simpa [Q8LP.Jset] using hj
      rw [Finset.mem_Icc] at hjI
      simp only [Finset.mem_range]; omega
    calc (∑ j ∈ Finset.range 9, Q8LP.xOf S τ' j)
        = ∑ j ∈ Finset.range 9,
            (if j ∈ Q8LP.Jset then Q8LP.xOf S τ' j else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hjJ : j ∈ Q8LP.Jset
          · simp [hjJ]
          · have hzero : Q8LP.xOf S τ' j = 0 := by
              unfold Q8LP.xOf
              simp [hjJ]
            simp [hjJ, hzero]
      _ = ∑ j ∈ (Finset.range 9).filter (fun j => j ∈ Q8LP.Jset),
            Q8LP.xOf S τ' j := by
          rw [Finset.sum_filter]
      _ = ∑ j ∈ Q8LP.Jset, Q8LP.xOf S τ' j := by
          rw [show (Finset.range 9).filter (fun j => j ∈ Q8LP.Jset) = Q8LP.Jset by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · intro h; exact h.2
            · intro hj; exact ⟨hsubset hj, hj⟩]
  have hcapQ := Q8LP.xOf_cap (S := S) hq hp7 τ'
  have hnat : (∑ j ∈ Finset.range 9,
      xNat S (pOf S) (ofQ8Cell cQ) τ j) ≤ Q8LP.capOf S τ' := by
    exact_mod_cast (hsumQ.trans_le hcapQ)
  have hcapEq : Q8LP.capOf S τ' = cap (pOf S) τ := by
    rw [cap_pOf_eq_capOf S τ hvalid]
  simpa [hcapEq] using hnat

/-- Exact-length degree capacity for `xNat`: `∑_j β_{j,r} ≤ B_r`. -/
lemma xNat_rsum {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {r : ℕ} (hr : r ∈ (Finset.Icc 2 8 : Finset ℕ)) :
    (∑ j ∈ Finset.range 9,
      beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r) ≤
      Nat.choose (profileSum (pOf S) + r - 2) r := by
  classical
  have hQ : ((∑ j ∈ Finset.range 9,
      beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r : ℕ) : ℚ) =
      ∑ j ∈ Finset.range 9,
        (∑ τ' : Q8LP.TypeIdx,
          if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact beta_cast_eq_sum_xOf hq hp7 hcQ hcontQ hα j r
  -- Prove the inequality first over `ℚ`.
  have hQle : ((∑ j ∈ Finset.range 9,
      beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r : ℕ) : ℚ) ≤
      (Q8LP.Bchoose S.Pleft.card r : ℚ) := by
    rw [hQ]
    -- Restrict to `Jset` (the terms outside vanish since `rOf τ' ∈ [2,8]`).
    have hout : ∀ j ∉ Q8LP.Jset,
        (∑ τ' : Q8LP.TypeIdx,
            if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) = 0 := by
      intro j hj
      apply Finset.sum_eq_zero
      intro τ' _
      by_cases hro : Q8LP.rOf τ' = r
      · have hx0 : Q8LP.xOf S τ' j = 0 := by
          unfold Q8LP.xOf
          simp [hj]
        simp [hro, hx0]
      · simp [hro]
    have hsubset : Q8LP.Jset ⊆ Finset.range 9 := by
      intro j hj
      have hjI : j ∈ Finset.Icc 2 8 := by simpa [Q8LP.Jset] using hj
      rw [Finset.mem_Icc] at hjI
      simp only [Finset.mem_range]; omega
    have hrestrict : (∑ j ∈ Finset.range 9,
          (∑ τ' : Q8LP.TypeIdx,
            if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0)) =
        ∑ j ∈ Q8LP.Jset,
          (∑ τ' : Q8LP.TypeIdx,
            if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) := by
      calc
        (∑ j ∈ Finset.range 9,
            (∑ τ' : Q8LP.TypeIdx,
              if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0))
            = ∑ j ∈ Finset.range 9, (if j ∈ Q8LP.Jset then
                (∑ τ' : Q8LP.TypeIdx,
                  if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) else 0) := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hjJ : j ∈ Q8LP.Jset
              · simp [hjJ]
              · simp [hjJ, hout j hjJ]
        _ = ∑ j ∈ (Finset.range 9).filter (fun j => j ∈ Q8LP.Jset),
              (∑ τ' : Q8LP.TypeIdx,
                if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) := by
              rw [Finset.sum_filter]
        _ = ∑ j ∈ Q8LP.Jset,
              (∑ τ' : Q8LP.TypeIdx,
                if Q8LP.rOf τ' = r then Q8LP.xOf S τ' j else 0) := by
              rw [show (Finset.range 9).filter (fun j => j ∈ Q8LP.Jset) = Q8LP.Jset by
                ext j
                simp only [Finset.mem_filter]
                constructor
                · intro h; exact h.2
                · intro hj; exact ⟨hsubset hj, hj⟩]
    rw [hrestrict, Finset.sum_comm]
    exact Q8LP.xOf_rsum (S := S) hq hp7 hcQ hcontQ hα hr
  have hBcast : (Q8LP.Bchoose S.Pleft.card r : ℚ) =
      (Nat.choose (profileSum (pOf S) + r - 2) r : ℚ) := by
    unfold Q8LP.Bchoose
    rw [profileSum_pOf hq hp7]
  rw [hBcast] at hQle
  exact_mod_cast hQle


/-- `β_{j,r}` of `xNat` equals the exact-length stratum count `gbeta`. -/
lemma beta_eq_gbeta {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {j r : ℕ} (hr : r ∈ (Finset.Icc 2 8 : Finset ℕ))
    (hj : j ∈ Q8LP.Jset) :
    beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r =
      Depth5Gen.gbeta S S.Pleft j r := by
  apply Nat.cast_injective (R := ℚ)
  rw [beta_cast_eq_sum_xOf (S := S) hq hp7 hcQ hcontQ hα j r,
    ← Q8LP.sum_xOf_eq_gbeta (S := S) hq hp7 hj hr]

/-- The primitive stratum count `primCount (pOf S) u` equals `bOf S u`. -/
lemma primCount_pOf {S : NS} {u : ℕ} (hu1 : 1 ≤ u) (hu6 : u ≤ 6) :
    primCount (pOf S) u = Q8LP.bOf S ⟨u - 1, by omega⟩ := by
  classical
  unfold primCount
  rw [dif_pos ⟨hu1, hu6⟩]
  rw [bCount_pOf]

/-- For a primitive level `u ∈ [1,6]`, `primCount` equals `gbeta S u 1`. -/
lemma primCount_eq_gbeta_one {S : NS} (hq : S.q = 8)
    {u : ℕ} (hu1 : 1 ≤ u) (hu6 : u ≤ 6) :
    primCount (pOf S) u = Depth5Gen.gbeta S S.Pleft u 1 := by
  classical
  rw [primCount_pOf hu1 hu6]
  interval_cases u
  · -- u = 1
    simp only [Nat.sub_zero, Q8LP.bOf]
    change S.p 1 - 1 = Depth5Gen.gbeta S S.Pleft 1 1
    rw [GeneralProfileBands.gbeta_one_one (S := S) (by omega : 2 ≤ S.q)]
  · -- u = 2
    simp only [Q8LP.bOf]
    norm_num
    rw [GeneralProfileBands.gbeta_one_eq_of_lt (S := S) (j := 2) (by omega) (by omega)]
  · simp only [Q8LP.bOf]
    norm_num
    rw [GeneralProfileBands.gbeta_one_eq_of_lt (S := S) (j := 3) (by omega) (by omega)]
  · simp only [Q8LP.bOf]
    norm_num
    rw [GeneralProfileBands.gbeta_one_eq_of_lt (S := S) (j := 4) (by omega) (by omega)]
  · simp only [Q8LP.bOf]
    norm_num
    rw [GeneralProfileBands.gbeta_one_eq_of_lt (S := S) (j := 5) (by omega) (by omega)]
  · simp only [Q8LP.bOf]
    norm_num
    rw [GeneralProfileBands.gbeta_one_eq_of_lt (S := S) (j := 6) (by omega) (by omega)]

/-- Scaling rows from `lem:sc` for `xNat`. -/
lemma xNat_scaling {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {r u k : ℕ} (hr : r ∈ (Finset.Icc 2 8 : Finset ℕ))
    (hu : u ∈ Finset.Icc r 8) (hk : k ∈ Finset.Icc 2 (8 / r))
    (hbig : k * (u - 1) + 1 > 8) :
    beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r +
        (∑ j ∈ Finset.Icc (k * r) 8,
          beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j (k * r)) ≤
      Nat.choose (profileSum (pOf S) + k * r - 2) (k * r) := by
  classical
  have hrI := Finset.mem_Icc.mp hr
  have huI := Finset.mem_Icc.mp hu
  have hkI := Finset.mem_Icc.mp hk
  have hk2 : 2 ≤ k := hkI.1
  have hk_le : k ≤ 8 / r := hkI.2
  have hkr_le8 : k * r ≤ 8 := by
    have h1 : k * r ≤ (8 / r) * r := Nat.mul_le_mul_right r hk_le
    have h2 : (8 / r) * r ≤ 8 := Nat.div_mul_le_self 8 r
    omega
  have hkr_ge4 : 4 ≤ k * r := by
    have h1 : 2 * 2 ≤ k * r := Nat.mul_le_mul hk2 hrI.1
    omega
  -- Equalities with the `gbeta` / `gT` quantities.
  have huJ : u ∈ Q8LP.Jset := by
    unfold Q8LP.Jset; rw [Finset.mem_Icc]; exact ⟨by omega, huI.2⟩
  have hβ : beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) u r =
      Depth5Gen.gbeta S S.Pleft u r :=
    beta_eq_gbeta hq hp7 hcQ hcontQ hα hr huJ
  have hsum : (∑ j ∈ Finset.Icc (k * r) 8,
        beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j (k * r)) =
      GeneralProfileBands.gT S (k * r) := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.Icc (k * r) 8,
        (beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j (k * r) : ℚ) =
          (Depth5Gen.gbeta S S.Pleft j (k * r) : ℚ) := by
      intro j hj
      have hjI := Finset.mem_Icc.mp hj
      have hjJ : j ∈ Q8LP.Jset := by
        unfold Q8LP.Jset; rw [Finset.mem_Icc]; exact ⟨by omega, hjI.2⟩
      have hrkr : k * r ∈ (Finset.Icc 2 8 : Finset ℕ) :=
        Finset.mem_Icc.mpr ⟨by omega, hkr_le8⟩
      exact_mod_cast (beta_eq_gbeta (S := S) hq hp7 hcQ hcontQ hα (j := j) (r := k * r) hrkr hjJ)
    rw [Finset.sum_congr rfl hterm]
    unfold GeneralProfileBands.gT
    -- `Icc (k*r) 8 = Icc (k*r) S.q`
    have hI : (Finset.Icc (k * r) 8 : Finset ℕ) = Finset.Icc (k * r) S.q := by
      rw [hq]
    rw [hI, Nat.cast_sum]
  rw [hβ, hsum]
  -- Apply `lem:sc` first part.
  have hru : r ≤ u := huI.1
  have hsq : k * r + 0 ≤ S.q := by rw [hq]; omega
  have hbigZ : S.q < k * u + 0 - k + 1 := by
    rw [hq]
    have hu1 : 1 ≤ u := by omega
    have hmul : k * (u - 1) = k * u - k := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hsc := (Paper6Constraints.lem_sc S (r := r) (u := u) (k := k) (h := 0)
    hrI.1 hru (by rw [hq]; exact huI.2) (by omega) hsq hbigZ).1
  have hB : Paper6Constraints.BandCount S (k * r + 0) =
      Nat.choose (profileSum (pOf S) + k * r - 2) (k * r) := by
    unfold Paper6Constraints.BandCount GeneralProfileBands.gB
    rw [profileSum_pOf hq hp7]
    norm_num
  rw [hB] at hsc
  simpa [Paper6Constraints.betaA, Nat.add_zero] using hsc

/-- The degree-one band number agrees with `gBand S w 1`. -/
lemma h1_eq_gBand_one {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {w : ℕ} (hw1 : 1 ≤ w) (hw8 : w ≤ 8) :
    h1 (pOf S) w = GeneralProfileBands.gBand S w 1 := by
  rw [h1_eq_H1Of S hw1 hw8]
  exact Q8LP.H1Of_prof_eq_gBand_one S hq hp7 hw1

/-- The band number `hbar` of `xNat` agrees with `gBand S w r`. -/
lemma hbar_cast_eq_gBand {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {r w : ℕ} (hr : r ∈ (Finset.Icc 2 8 : Finset ℕ)) (hw : 1 ≤ w) :
    (hbar (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) r w : ℚ) =
      (GeneralProfileBands.gBand S w r : ℚ) := by
  classical
  unfold hbar
  rw [if_neg (by have := (Finset.mem_Icc.mp hr).1; omega : r ≠ 1)]
  rw [Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.Icc r (min 8 (r + w - 1)),
      (beta (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) j r : ℚ) =
        (Depth5Gen.gbeta S S.Pleft j r : ℚ) := by
    intro j hj
    rw [beta_cast_eq_sum_xOf (S := S) hq hp7 hcQ hcontQ hα j r]
    have hjI := Finset.mem_Icc.mp hj
    have hrI := Finset.mem_Icc.mp hr
    have hjJ : j ∈ Q8LP.Jset := by
      unfold Q8LP.Jset
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    rw [← Q8LP.sum_xOf_eq_gbeta (S := S) hq hp7 hjJ hr]
  rw [Finset.sum_congr rfl hterm]
  have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S hr1 hw, Nat.cast_sum, hq]

/-- Condensed Macaulay band inequality for `xNat`. -/
lemma xNat_macaulay {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S)
    {r w : ℕ} (hr : r ∈ (Finset.Icc 2 8 : Finset ℕ))
    (hw : w ∈ (Finset.Icc 1 8 : Finset ℕ)) :
    r * hbar (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) r w ≤
      (h1 (pOf S) w + r - 1) *
        hbar (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) (r - 1) w := by
  classical
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hrI := Finset.mem_Icc.mp hr
  have hq2 : 2 ≤ S.q := by rw [hq]; norm_num
  have hr1 : 1 ≤ r := by omega
  have hmac := GeneralProfileBands.gBandMacaulay S hq2 (w := w) (r := r) hr1 hw1
  -- Compare `h1` with `gBand S w 1`.
  have h1eq : h1 (pOf S) w = GeneralProfileBands.gBand S w 1 :=
    h1_eq_gBand_one hq hp7 hw1 (Finset.mem_Icc.mp hw).2
  -- Case `r = 2` uses `gBand w 1` as the previous band.
  by_cases hr2 : r = 2
  · subst r
    have hbar2 := hbar_cast_eq_gBand (S := S) hq hp7 hcQ hcontQ hα
      (r := 2) (w := w) (by norm_num) hw1
    have h1eqQ : (h1 (pOf S) w : ℚ) = (GeneralProfileBands.gBand S w 1 : ℚ) := by
      exact_mod_cast h1eq
    have hQ : (2 : ℚ) * (hbar (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) 2 w : ℚ) ≤
        ((h1 (pOf S) w + 2 - 1 : ℕ) : ℚ) * (h1 (pOf S) w : ℚ) := by
      rw [hbar2, h1eq]
      have h := hmac
      -- `gBandMacaulay` at `r = 2` has the same shape.
      have hcast : (2 : ℚ) * (GeneralProfileBands.gBand S w 2 : ℚ) ≤
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) *
            (GeneralProfileBands.gBand S w 1 : ℚ) := by
        exact_mod_cast hmac
      have hnum : ((GeneralProfileBands.gBand S w 1 + 2 - 1 : ℕ) : ℚ) =
          ((GeneralProfileBands.gBand S w 1 + 1 : ℕ) : ℚ) := by
        congr 1
      rw [hnum]
      exact hcast
    have hbar1 : hbar (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) 1 w = h1 (pOf S) w := by
      unfold hbar
      rw [if_pos rfl]
    change (2 : ℕ) * hbar (pOf S) (ofQ8Cell cQ)
        (xNat S (pOf S) (ofQ8Cell cQ)) 2 w ≤
      (h1 (pOf S) w + 2 - 1) *
        hbar (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) 1 w
    rw [hbar1]
    exact_mod_cast hQ
  · -- `r ≥ 3`: use `gBandMacaulay` directly.
    have hr3 : 3 ≤ r := by omega
    have hrprev : r - 1 ∈ (Finset.Icc 2 8 : Finset ℕ) := by
      rw [Finset.mem_Icc]; omega
    have hbar_r := hbar_cast_eq_gBand (S := S) hq hp7 hcQ hcontQ hα
      (r := r) (w := w) hr hw1
    have hbar_prev := hbar_cast_eq_gBand (S := S) hq hp7 hcQ hcontQ hα
      (r := r - 1) (w := w) hrprev hw1
    have h1eqQ : (h1 (pOf S) w : ℚ) = (GeneralProfileBands.gBand S w 1 : ℚ) := by
      exact_mod_cast h1eq
    have hcast : (r : ℚ) * (GeneralProfileBands.gBand S w r : ℚ) ≤
        ((GeneralProfileBands.gBand S w 1 + r - 1 : ℕ) : ℚ) *
          (GeneralProfileBands.gBand S w (r - 1) : ℚ) := by
      exact_mod_cast hmac
    have hQ : (r : ℚ) * (hbar (pOf S) (ofQ8Cell cQ)
          (xNat S (pOf S) (ofQ8Cell cQ)) r w : ℚ) ≤
        ((h1 (pOf S) w + r - 1 : ℕ) : ℚ) *
          (hbar (pOf S) (ofQ8Cell cQ)
            (xNat S (pOf S) (ofQ8Cell cQ)) (r - 1) w : ℚ) := by
      rw [hbar_r, hbar_prev, h1eq]
      exact hcast
    exact_mod_cast hQ

/-- Summing `xNat` over all `Tau` at a fixed level equals the sum of
`Q8LP.xOf` over all `Q8LP.TypeIdx` (both vanish outside `Jset`). -/
lemma sum_tau_xNat_eq_sum_typeIdx_xOf {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S) (j : ℕ) :
    (∑ τ : Tau, (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) =
      ∑ τ' : Q8LP.TypeIdx, Q8LP.xOf S τ' j := by
  classical
  by_cases hjJ : j ∈ Q8LP.Jset
  · let s : Finset Tau :=
      Finset.univ.filter (fun τ : Tau => 2 ≤ tauR τ ∧ tauR τ ≤ 8)
    have hL : (∑ τ : Tau, (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) =
        ∑ τ ∈ s, (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ) := by
      symm
      apply Finset.sum_subset
      · intro τ hτ; simp [s]
      · intro τ _ hnot
        have hnotvalid : ¬ (2 ≤ tauR τ ∧ tauR τ ≤ 8) := by
          intro hv; exact hnot (by simp [s, hv])
        have hcond : ¬ (IsQ8Type (pOf S) τ ∧ levelOK (ofQ8Cell cQ) τ j) := by
          intro hc; exact hnotvalid ⟨hc.1.1, hc.1.2.1⟩
        rw [xNat_eq_zero_of_not hcond]
        simp
    rw [hL]
    refine Finset.sum_bij (fun (τ : Tau) (hτ : τ ∈ s) =>
        toQ8Type τ ⟨(Finset.mem_filter.mp hτ).2.1,
          (Finset.mem_filter.mp hτ).2.2⟩)
      ?mem ?inj ?surj ?eq
    · intro τ hτ
      exact Finset.mem_univ _
    · intro τ1 h1 τ2 h2 h
      exact congrArg Subtype.val h
    · intro τ' _
      let τ : Tau := (τ' : Tau)
      have hvalid : 2 ≤ tauR τ ∧ tauR τ ≤ 8 := by
        constructor
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q8LP.rOf_mem τ')).1
        · rw [tauR_coe_typeIdx]; exact (Finset.mem_Icc.mp (Q8LP.rOf_mem τ')).2
      have hτs : τ ∈ s := by simp [s, hvalid]
      refine ⟨τ, hτs, ?_⟩
      apply Subtype.ext
      rfl
    · intro τ hτ
      have hv : 2 ≤ tauR τ ∧ tauR τ ≤ 8 := (Finset.mem_filter.mp hτ).2
      exact xNat_cast_eq_xOf (S := S) hq hp7 hcQ hcontQ hα τ hv j
  · -- `j ∉ Jset`: both sides vanish.
    have hL : (∑ τ : Tau, (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      have hcond : ¬ (IsQ8Type (pOf S) τ ∧ levelOK (ofQ8Cell cQ) τ j) := by
        intro hc
        have hj2 : 2 ≤ j := hc.2.1
        have hj8 : j ≤ 8 := hc.2.2.1
        exact hjJ (Finset.mem_Icc.mpr ⟨hj2, hj8⟩)
      rw [xNat_eq_zero_of_not hcond]
      simp
    have hR : (∑ τ' : Q8LP.TypeIdx, Q8LP.xOf S τ' j) = 0 := by
      apply Finset.sum_eq_zero
      intro τ' _
      unfold Q8LP.xOf
      simp [hjJ]
    rw [hL, hR]

/-- Weighted sum identity: the variable part of `Lin` with `xNat` equals
`primalObj` with `xOf`. -/
lemma sum_xNat_weight_eq_primalObj {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S) :
    (∑ τ : Tau, ∑ j ∈ Finset.range 9,
        (((profileSum (pOf S) * (8 - j) - 8 : ℤ) : ℚ) + cQ.lam) *
          (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) =
      Q8LP.primalObj S.Pleft.card cQ (Q8LP.xOf S) := by
  classical
  have hn : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hp7
  unfold Q8LP.primalObj
  -- Swap the `Tau` and level sums.
  rw [Finset.sum_comm]
  have hstep : ∀ j : ℕ,
      (∑ τ : Tau,
          (((profileSum (pOf S) * (8 - j) - 8 : ℤ) : ℚ) + cQ.lam) *
            (xNat S (pOf S) (ofQ8Cell cQ) τ j : ℚ)) =
        (if j ∈ Q8LP.Jset then
          (((S.Pleft.card * (8 - j) - 8 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q8LP.TypeIdx, Q8LP.xOf S τ' j) else 0) := by
    intro j
    by_cases hjJ : j ∈ Q8LP.Jset
    · rw [if_pos hjJ]
      rw [← Finset.mul_sum]
      have hsum := sum_tau_xNat_eq_sum_typeIdx_xOf (S := S) hq hp7 hcQ hcontQ hα j
      rw [hsum, hn]
    · rw [if_neg hjJ]
      apply Finset.sum_eq_zero
      intro τ _
      have hcond : ¬ (IsQ8Type (pOf S) τ ∧ levelOK (ofQ8Cell cQ) τ j) := by
        intro hc
        have hj2 : 2 ≤ j := hc.2.1
        have hj8 : j ≤ 8 := hc.2.2.1
        exact hjJ (Finset.mem_Icc.mpr ⟨hj2, hj8⟩)
      rw [xNat_eq_zero_of_not hcond]
      simp
  rw [Finset.sum_congr rfl (fun j _ => hstep j)]
  -- Restrict the sum over `range 9` to `Jset` and rewrite the coefficient.
  have hsubset : Q8LP.Jset ⊆ Finset.range 9 := by
    intro j hj
    have hjI : j ∈ Finset.Icc 2 8 := by simpa [Q8LP.Jset] using hj
    rw [Finset.mem_Icc] at hjI
    simp only [Finset.mem_range]; omega
  calc (∑ j ∈ Finset.range 9,
        (if j ∈ Q8LP.Jset then
          (((S.Pleft.card * (8 - j) - 8 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q8LP.TypeIdx, Q8LP.xOf S τ' j) else 0))
      = ∑ j ∈ (Finset.range 9).filter (fun j => j ∈ Q8LP.Jset),
          (((S.Pleft.card * (8 - j) - 8 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q8LP.TypeIdx, Q8LP.xOf S τ' j) := by
        rw [Finset.sum_filter]
    _ = ∑ j ∈ Q8LP.Jset,
          (((S.Pleft.card * (8 - j) - 8 : ℤ) : ℚ) + cQ.lam) *
            (∑ τ' : Q8LP.TypeIdx, Q8LP.xOf S τ' j) := by
        rw [show (Finset.range 9).filter (fun j => j ∈ Q8LP.Jset) = Q8LP.Jset by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact h.2
          · intro hj; exact ⟨hsubset hj, hj⟩]
    _ = ∑ j ∈ Q8LP.Jset, ∑ τ' : Q8LP.TypeIdx,
          (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + cQ.lam) *
            Q8LP.xOf S τ' j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjI := Finset.mem_Icc.mp (by simpa [Q8LP.Jset] using hj)
        have hj8 : j ≤ 8 := hjI.2
        have hcoef : ((S.Pleft.card * (8 - j) - 8 : ℤ) : ℚ) =
            (S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8 := by
          push_cast
          ring
        rw [hcoef, Finset.mul_sum]
    _ = ∑ τ' : Q8LP.TypeIdx, ∑ j ∈ Q8LP.Jset,
          (((S.Pleft.card : ℚ) * ((8 : ℚ) - (j : ℚ)) - 8) + cQ.lam) *
            Q8LP.xOf S τ' j := Finset.sum_comm

/-- The weighted profile sum `Lp (pOf S)` in the `Q8LP` normalization. -/
lemma Lp_pOf_cast (S : NS) :
    (Lp (pOf S) : ℚ) =
      ∑ j ∈ (Finset.Icc 1 6 : Finset ℕ),
        (((j : ℚ) - 1) * (S.p j : ℚ)) := by
  unfold Lp pOf
  rw [Nat.cast_sum]
  have hsum := sum_Icc1_6 (fun j : ℕ => (((j : ℚ) - 1) * (S.p j : ℚ)))
  rw [hsum, Fin.sum_univ_six]
  norm_num

/-- The `Paper6Q8` linear objective `Lin` with `xNat` equals the `Q8LP`
constant plus primal objective plus the rounding correction. -/
lemma lin_eq_linConst_add_primalObj {S : NS} (hq : S.q = 8) (hp7 : S.p 7 = 0)
    {cQ : Q8LP.Cell} (hcQ : cQ ∈ Q8LP.cells36) {α : ℚ}
    (hcontQ : Q8LP.CellContains cQ α) (hα : α = Q8LP.alphaQ S) :
    Lin (pOf S) (ofQ8Cell cQ) (xNat S (pOf S) (ofQ8Cell cQ)) =
      Q8LP.linConst S.Pleft.card (FinalConditional.Phi 8 S.Pleft.card)
          (fun j => S.p j) cQ.lam +
        Q8LP.primalObj S.Pleft.card cQ (Q8LP.xOf S) + cQ.extra := by
  classical
  have hn : profileSum (pOf S) = S.Pleft.card := profileSum_pOf hq hp7
  have hsum := sum_xNat_weight_eq_primalObj (S := S) hq hp7 hcQ hcontQ hα
  have hLp := Lp_pOf_cast S
  have hK : (K8 (profileSum (pOf S)) : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * 7 -
        (FinalConditional.Phi 8 S.Pleft.card : ℚ) := by
    have hphi := GeneralProfileBands.Phi_closed_form 8 S.Pleft.card (by norm_num)
    unfold K8
    rw [hn, hphi]
    push_cast
    ring
  unfold Lin Q8LP.linConst
  simp only [ofQ8Cell] at hsum ⊢
  rw [hK, hLp, hsum, hn]
  ring

end

end Paper6Q8
