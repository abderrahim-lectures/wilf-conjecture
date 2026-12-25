import NumericalSemigroup.SemigroupBounds
import NumericalSemigroup.CellFacts

/-!
# Level-interval bounds for the `q = 6` multiset types

This file proves that for any stratum element `x ∈ gStratum S Pleft j r`
with `2 ≤ r ≤ 6` and `α = ρ / m` in cell `i < 20`, the checker's
`tmin`/`tmax` interval computed by `GeneralProfilesQ6.finishType` contains
`j`.  This is the analytic bridge between the semigroup strata and the
surviving type list `richTypes`.
-/

open NumericalSemigroup
open scoped BigOperators

namespace Q6LP

noncomputable section

open Q6 GeneralProfilesQ6 Depth5Gen

/-! ## Finite bounds on the checker tables -/

lemma ceOf_le_all :
    (List.finRange 20).all (fun i =>
      (List.finRange 5).all (fun j =>
        decide (ceOf (cellAt i.val) (j.val + 1) ≤ j.val + 1))) = true := by
  decide

lemma ceOf_le {i k : Nat} (hi : i < 20) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    ceOf (cellAt i) k ≤ k := by
  have h := ceOf_le_all
  rw [List.all_eq_true] at h
  have h1 := h ⟨i, by simpa using hi⟩ (by simp)
  rw [List.all_eq_true] at h1
  have h2 := h1 ⟨k - 1, by omega⟩ (by simp)
  have hk : k - 1 + 1 = k := by omega
  simpa [hk] using h2

lemma toOf_le_all :
    (List.finRange 20).all (fun i =>
      (List.finRange 5).all (fun j =>
        decide (toOf (cellAt i.val) (j.val + 2) ≤ j.val + 1))) = true := by
  decide

lemma toOf_le {i r : Nat} (hi : i < 20) (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    toOf (cellAt i) r ≤ r - 1 := by
  have h := toOf_le_all
  rw [List.all_eq_true] at h
  have h1 := h ⟨i, by simpa using hi⟩ (by simp)
  rw [List.all_eq_true] at h1
  have h2 := h1 ⟨r - 2, by omega⟩ (by simp)
  have hr : r - 2 + 2 = r := by omega
  have hrm : r - 2 + 1 = r - 1 := by omega
  simpa [hr, hrm] using h2

lemma tauSum_ge_r {v : Nat × Nat × Nat × Nat}
    (hv : v.1 + v.2.1 + v.2.2.1 + v.2.2.2 = r) : r ≤ tauSum v := by
  unfold tauSum
  omega

/-! ## Basic stratum facts -/

/-- An exact-length `r` stratum element in level `j` satisfies `r ≤ j`. -/
lemma stratum_r_le_level {S : NS} {j r x : Nat}
    (hx : x ∈ gStratum S S.Pleft j r) : r ≤ j := by
  have hxa : x ∈ Depth5Bands.aperyLevel S j := (mem_gStratum.mp hx).1
  have hxex : x ∈ Section5.sumExact S.Pleft r := (mem_gStratum.mp hx).2.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hin : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  have hxge : r * S.mult ≤ x :=
    Section5.sumExact_ge (Pleft_ge_mult S) hxex
  by_contra hlt
  have hj1 : j + 1 ≤ r := by omega
  have hmul : (j + 1) * S.mult ≤ r * S.mult :=
    Nat.mul_le_mul_right S.mult hj1
  unfold NS.inLevel at hin
  omega

lemma stratum_le_six {S : NS} (hq : S.q = 6) {j r x : Nat}
    (hj6 : j ≤ 6) (hx : x ∈ gStratum S S.Pleft j r) : r ≤ 6 := by
  have hxa : x ∈ Depth5Bands.aperyLevel S j := (mem_gStratum.mp hx).1
  have hxex : x ∈ Section5.sumExact S.Pleft r := (mem_gStratum.mp hx).2.1
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hin : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  have hxge : r * S.mult ≤ x :=
    Section5.sumExact_ge (Pleft_ge_mult S) hxex
  by_contra hgt
  have hr7 : 7 ≤ r := by omega
  have hmul : 7 * S.mult ≤ r * S.mult :=
    Nat.mul_le_mul_right S.mult hr7
  have hup : x < (j + 1) * S.mult - S.rho := hin.2
  have hjm : (j + 1) * S.mult ≤ 7 * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have := S.rho_lt_mult
  have := S.mult_pos
  omega

/-! ## `tmin` and `tmax` bounds -/

/-- The checker's `tmin` value is at most the actual level `j`. -/
lemma tmin_le_level {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j r x : Nat} (hi : i < 20) (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (hx : x ∈ gStratum S S.Pleft j r)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    let m := repSym S r x
    let v := levelCounts S m
    (if v.1 + 1 ≥ r then tauSum v
      else tauSum v - ceOf (cellAt i) (r - (v.1 + 1))) ≤ j := by
  intro m v
  have hlow := lower_sum_bound hq hp5 hx
  dsimp only at hlow
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j (mem_gStratum.mp hx).1
  have hin : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  have hup : (x : ℚ) + (S.rho : ℚ) < ((j : ℚ) + 1) * (S.mult : ℚ) := by
    have hN : x + S.rho < (j + 1) * S.mult := by
      unfold NS.inLevel at hin; omega
    have hcast : ((x + S.rho : Nat) : ℚ) < (((j + 1) * S.mult : Nat) : ℚ) := by
      exact_mod_cast hN
    push_cast at hcast
    simpa [add_comm, add_left_comm, add_assoc, mul_comm] using hcast
  have hmpos : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hvsum := levelCounts_sum_eq hq hp5 (repSym_spec r x (exists_sym_of_mem_gStratum hx)).2
  by_cases hcase : v.1 + 1 ≥ r
  · simp only [hcase, ite_true]
    -- coefficient of rho is nonnegative
    have hcoef : (0 : ℚ) ≤ ((v.1 : ℚ) - (r : ℚ) + 1) * (S.rho : ℚ) := by
      apply mul_nonneg (by
        have : (r : ℚ) ≤ (v.1 : ℚ) + 1 := by exact_mod_cast (by omega : r ≤ v.1 + 1)
        linarith)
      positivity
    have hlow' : (tauSum v : ℚ) * (S.mult : ℚ) ≤ (x : ℚ) + (S.rho : ℚ) := by
      linarith [hlow]
    have hmul : (tauSum v : ℚ) * (S.mult : ℚ) < ((j : ℚ) + 1) * (S.mult : ℚ) :=
      lt_of_le_of_lt hlow' hup
    have hlt : (tauSum v : ℚ) < (j : ℚ) + 1 :=
      (mul_lt_mul_iff_of_pos_right hmpos).mp (by simpa [mul_comm] using hmul)
    have hnat : tauSum v < j + 1 := by exact_mod_cast hlt
    omega
  · simp only [hcase, ite_false]
    have hk1 : 1 ≤ r - (v.1 + 1) := by omega
    have hk5 : r - (v.1 + 1) ≤ 5 := by omega
    have hce := inCell_ce_bound (i := i) (k := r - (v.1 + 1)) hi hk1 hk5 hcell
    -- rewrite coefficient as -(k) * rho
    have hkcast : ((v.1 : ℚ) - (r : ℚ) + 1) =
        -((r - (v.1 + 1) : Nat) : ℚ) := by
      have hle : v.1 + 1 ≤ r := by omega
      have hkr : r = v.1 + 1 + (r - (v.1 + 1)) := by omega
      have hkrq : (r : ℚ) = (v.1 : ℚ) + 1 + ((r - (v.1 + 1) : Nat) : ℚ) := by
        have hcast := congrArg (fun n : Nat => (n : ℚ)) hkr
        push_cast at hcast
        exact hcast
      rw [hkrq]; ring
    rw [hkcast] at hlow
    -- multiply ce bound by m > 0
    have hmne : (S.mult : ℚ) ≠ 0 := ne_of_gt hmpos
    have hceq : ((r - (v.1 + 1) : Nat) : ℚ) * (S.rho : ℚ) ≤
        (ceOf (cellAt i) (r - (v.1 + 1)) : ℚ) * (S.mult : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_right hce (le_of_lt hmpos)
      calc ((r - (v.1 + 1) : Nat) : ℚ) * (S.rho : ℚ)
          = ((((r - (v.1 + 1) : Nat) : ℚ) * ((S.rho : ℚ) / (S.mult : ℚ))) *
              (S.mult : ℚ)) := by field_simp [hmne]
        _ ≤ ((ceOf (cellAt i) (r - (v.1 + 1)) : ℚ) * (S.mult : ℚ)) := hmul
    have hlow'' : (tauSum v : ℚ) * (S.mult : ℚ) -
        (ceOf (cellAt i) (r - (v.1 + 1)) : ℚ) * (S.mult : ℚ) ≤
        (x : ℚ) + (S.rho : ℚ) := by linarith [hlow, hceq]
    have hlt2 : ((tauSum v : ℚ) -
        (ceOf (cellAt i) (r - (v.1 + 1)) : ℚ)) * (S.mult : ℚ) <
        ((j : ℚ) + 1) * (S.mult : ℚ) := by
      have : ((tauSum v : ℚ) - (ceOf (cellAt i) (r - (v.1 + 1)) : ℚ)) *
          (S.mult : ℚ) = (tauSum v : ℚ) * (S.mult : ℚ) -
            (ceOf (cellAt i) (r - (v.1 + 1)) : ℚ) * (S.mult : ℚ) := by ring
      rw [this]; exact lt_of_le_of_lt hlow'' hup
    have hlt : (tauSum v : ℚ) - (ceOf (cellAt i) (r - (v.1 + 1)) : ℚ) <
        (j : ℚ) + 1 := (mul_lt_mul_iff_of_pos_right hmpos).mp hlt2
    -- Nat subtraction cast
    have hvle : tauSum v ≥ r := tauSum_ge_r hvsum
    have hcek : ceOf (cellAt i) (r - (v.1 + 1)) ≤ r - (v.1 + 1) :=
      ceOf_le hi hk1 hk5
    have hceS : ceOf (cellAt i) (r - (v.1 + 1)) ≤ tauSum v := by omega
    have hnatq : ((tauSum v - ceOf (cellAt i) (r - (v.1 + 1)) : Nat) : ℚ) <
        (j : ℚ) + 1 := by
      rw [Nat.cast_sub hceS]; exact hlt
    have hnat : tauSum v - ceOf (cellAt i) (r - (v.1 + 1)) < j + 1 := by
      exact_mod_cast hnatq
    omega

/-- The checker's `tmax` value is at least the actual level `j`. -/
lemma level_le_tmax {S : NS} (hq : S.q = 6) (hp5 : S.p 5 = 0)
    {i j r x : Nat} (hi : i < 20) (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (hx : x ∈ gStratum S S.Pleft j r)
    (hcell : InCellAt i ((S.rho : ℚ) / (S.mult : ℚ))) :
    let m := repSym S r x
    let v := levelCounts S m
    j ≤ tauSum v + toOf (cellAt i) r := by
  intro m v
  have hupb := upper_sum_bound hq hp5 hr2 hx
  dsimp only at hupb
  have hxX : x ∈ S.Xlevel j :=
    Depth5Bands.aperyLevel_subset_Xlevel S j (mem_gStratum.mp hx).1
  have hin : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  have hlowlev : (j : ℚ) * (S.mult : ℚ) ≤ (x : ℚ) + (S.rho : ℚ) := by
    have hN : j * S.mult ≤ x + S.rho := by
      unfold NS.inLevel at hin; omega
    have hcast : ((j * S.mult : Nat) : ℚ) ≤ ((x + S.rho : Nat) : ℚ) := by
      exact_mod_cast hN
    push_cast at hcast
    simpa [mul_comm] using hcast
  have hmpos : (0 : ℚ) < (S.mult : ℚ) := by exact_mod_cast S.mult_pos
  have hto := toOf_le hi hr2 hr6
  have htoq : (toOf (cellAt i) r : ℚ) ≤ (r - 1 : Nat) := by exact_mod_cast hto
  have hz := inCell_to_bound (i := i) (r := r) hi hr2 hr6 hcell
  -- multiply z bound by m
  have hmne : (S.mult : ℚ) ≠ 0 := ne_of_gt hmpos
  have hzm : (((r - 1 : Nat) : ℚ) - (toOf (cellAt i) r : ℚ)) * (S.mult : ℚ) ≤
      ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hz (le_of_lt hmpos)
    calc (((r - 1 : Nat) : ℚ) - (toOf (cellAt i) r : ℚ)) * (S.mult : ℚ)
        ≤ (((r - 1 : Nat) : ℚ) * ((S.rho : ℚ) / (S.mult : ℚ))) * (S.mult : ℚ) := hmul
      _ = ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) := by field_simp [hmne]
  -- chain of inequalities
  have hchain : (j : ℚ) * (S.mult : ℚ) <
      (((tauSum v : ℚ) + (toOf (cellAt i) r : ℚ)) + 1) * (S.mult : ℚ) := by
    have h1 : (j : ℚ) * (S.mult : ℚ) <
        (tauSum v : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
          ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) :=
      lt_of_le_of_lt hlowlev hupb
    have h2 : (tauSum v : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
          ((r - 1 : Nat) : ℚ) * (S.rho : ℚ) ≤
        (tauSum v : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
          (((r - 1 : Nat) : ℚ) - (toOf (cellAt i) r : ℚ)) * (S.mult : ℚ) := by
      linarith [hzm]
    have h3 : (tauSum v : ℚ) * (S.mult : ℚ) + (r : ℚ) * (S.mult : ℚ) -
          (((r - 1 : Nat) : ℚ) - (toOf (cellAt i) r : ℚ)) * (S.mult : ℚ) =
        (((tauSum v : ℚ) + (toOf (cellAt i) r : ℚ)) + 1) * (S.mult : ℚ) := by
      have hrq : (r : ℚ) - ((r - 1 : Nat) : ℚ) = 1 := by
        have : ((r - 1 : Nat) : ℚ) = (r : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
        rw [this]; ring
      nlinarith [hrq]
    linarith
  have hlt : (j : ℚ) < ((tauSum v : ℚ) + (toOf (cellAt i) r : ℚ)) + 1 :=
    (mul_lt_mul_iff_of_pos_right hmpos).mp hchain
  have hnat : j < tauSum v + toOf (cellAt i) r + 1 := by exact_mod_cast hlt
  omega

end
end Q6LP
