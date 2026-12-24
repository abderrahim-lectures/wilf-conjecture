import NumericalSemigroup.P1Ge2Low

/-!
# Depth-five `p_1 ≥ 2`: the high regime `2ρ > m`
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2
open Section5

noncomputable section

variable {S : NS}

/-- Combined positivity of the high-regime constant `M_H`. -/
theorem MH_pos (n k s t : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hsum : k + s + t = n) :
    0 < MH n k s t := by
  by_cases h7 : n ≤ 7
  · exact MH_pos_small n k s t hn h7 hk hsum
  · exact MH_pos_ge8 n k s t (by omega) hk hsum

set_option maxHeartbeats 2000000 in
/-- High-regime theorem for `p_1 ≥ 2`, non-concentrated profiles. -/
theorem depth5_general_p1ge2_high (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) (hst : 1 ≤ S.p 2 + S.p 3) (hhigh : S.mult < 2 * S.rho) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  classical
  set n := S.Pleft.card
  set k := S.p 1
  set s := S.p 2
  set t := S.p 3
  set a := gbeta S S.Pleft 2 2
  set b := gbeta S S.Pleft 3 2
  set x := gbeta S S.Pleft 4 2
  set y := gbeta S S.Pleft 5 2
  set c := gbeta S S.Pleft 3 3
  set d := gbeta S S.Pleft 4 3
  set e := gbeta S S.Pleft 5 3
  set f := gbeta S S.Pleft 4 4
  set g := gbeta S S.Pleft 5 4
  set h := gbeta S S.Pleft 5 5
  have hk2 : 2 ≤ k := by dsimp [k]; exact hp1
  have hst' : 1 ≤ s + t := by dsimp [s,t]; exact hst
  have hn : n = k + s + t := by
    dsimp [n,k,s,t]
    exact Pleft_card_eq_profile hq hp4
  have hn3 : 3 ≤ n := by omega
  have hn3Q : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn3
  have hk2Q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
  have hkub_nat : k ≤ n - 1 := by omega
  have hkubQ : (k : ℚ) ≤ (n : ℚ) - 1 := by
    have h : (k : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hkub_nat
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    exact h
  have hstQ : (1 : ℚ) ≤ (s : ℚ) + (t : ℚ) := by exact_mod_cast hst'
  have hksQ : (k : ℚ) + (s : ℚ) + (t : ℚ) = (n : ℚ) := by
    have := congrArg (fun z : ℕ => (z : ℚ)) hn
    push_cast at this
    linarith
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := p1ge2_alpha_eqs (S := S) hq hp4
  have hα1' : S.alpha 1 = k - 1 := by simpa [k] using hα1
  have hα2' : S.alpha 2 = s + a := by simpa [s,a] using hα2
  have hα3' : S.alpha 3 = t + b + c := by simpa [t,b,c] using hα3
  have hα4' : S.alpha 4 = x + d + f := by simpa [x,d,f] using hα4
  have hα5' : S.alpha 5 = y + e + g + h := by simpa [y,e,g,h] using hα5
  have hG := W0_sub_phi_eq_KObj (S := S) hq hp4 (k := k) (s := s) (t := t)
    (a := a) (b := b) (x := x) (y := y) (c := c) (d := d) (e := e)
    (f := f) (g := g) (h := h) rfl rfl rfl (by omega : 1 ≤ k)
    hα1' hα2' hα3' hα4' hα5' (by simpa [n] using hn)
  have hG' : (S.W0 : ℚ) - Depth5P4.phi n =
      Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * (s : ℚ) - 2 * (n : ℚ) * (t : ℚ) +
        (S.rho : ℚ) +
        Depth5GeneralP1Ge2.Obj (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
          (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) := by
    simpa [n] using hG
  -- high-regime parameters
  let Q : ℚ := (a : ℚ) + (b : ℚ) + (x : ℚ) + (y : ℚ) + (c : ℚ) + (d : ℚ) +
    (e : ℚ) + (f : ℚ) + (g : ℚ) + (h : ℚ)
  let A : ℚ := AH n
  let B : ℚ := BH
  let μH : ℚ := muH n k s
  let H : ℚ := 2 * ((S.W0 : ℚ) - Depth5P4.phi n) - 2 * (S.rho : ℚ) + (n : ℚ) + Q
  have hHid := high_identity (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) (a : ℚ) (b : ℚ)
    (x : ℚ) (y : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ)
    (S.rho : ℚ) (S.p 5 : ℚ) A B μH hn3Q
  have hHid' : H =
      (2 * Depth5GeneralP1Ge2.K (n : ℚ) + (n : ℚ) - 2 * (n : ℚ) * (s : ℚ) -
          4 * (n : ℚ) * (t : ℚ) - 9 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
          3 * ((n : ℚ) + 3) / ((n : ℚ) + 1) *
            (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) -
          (9 - 4 * μH) * ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
            (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24))
        + (A * Depth5GeneralP1Ge2.T14 (k : ℚ) (c : ℚ) (f : ℚ)
          + B * Depth5GeneralP1Ge2.T15 (k : ℚ) (f : ℚ) (h : ℚ)
          + (2 * (n : ℚ) / ((n : ℚ) + 1)) *
              (Depth5GeneralP1Ge2.T23 (k : ℚ) (s : ℚ) (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) +
                Depth5GeneralP1Ge2.T33 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (c : ℚ) (d : ℚ) (e : ℚ))
          + μH * Depth5GeneralP1Ge2.T24 (k : ℚ) (s : ℚ) (c : ℚ) (d : ℚ) (f : ℚ) (g : ℚ)
          + 9 * Depth5GeneralP1Ge2.T2 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
          + (3 * ((n : ℚ) + 3) / ((n : ℚ) + 1)) *
              Depth5GeneralP1Ge2.T3 (n : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)
          + (9 - 4 * μH) *
              ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
                (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24 -
                (f : ℚ) - (g : ℚ)))
        + (2 * (n : ℚ) * (2 * (n : ℚ) - ((k : ℚ) + (s : ℚ)) + 1) / ((n : ℚ) + 1) * (a : ℚ)
          + 2 * (n : ℚ) * ((n : ℚ) - ((k : ℚ) + (s : ℚ))) / ((n : ℚ) + 1) * (b : ℚ)
          + (2 * (n : ℚ) - A * ((k : ℚ) + 2)) * (c : ℚ)
          + (2 * (n : ℚ) * ((n : ℚ) + 4) -
                μH * ((n : ℚ) + 1) * (((k : ℚ) + (s : ℚ)) + 2)) / ((n : ℚ) + 1) *
              ((c : ℚ) + (d : ℚ))
          + (2 * (n : ℚ) + 4 * A - B * ((k : ℚ) + 3)) * (f : ℚ)
          + (5 * B - 9) * (h : ℚ)) := by
    have hHL : H =
        2 * (Depth5GeneralP1Ge2.K (n : ℚ) - (n : ℚ) * (s : ℚ) - 2 * (n : ℚ) * (t : ℚ) +
            (S.rho : ℚ) +
            Depth5GeneralP1Ge2.Obj (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
              (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ)) -
            2 * (S.rho : ℚ) +
            ((n : ℚ) + ((a : ℚ) + (b : ℚ) + (x : ℚ) + (y : ℚ) + (c : ℚ) + (d : ℚ) +
              (e : ℚ) + (f : ℚ) + (g : ℚ) + (h : ℚ))) := by
      dsimp [H, Q]
      rw [← hG']
      ring
    rw [hHL, hHid]
    ring
  -- combinatorial inputs
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := p1ge2_band_ineqs (S := S) hq hp4
  have hb1' : 4 * f ≤ (k + 2) * c := by simpa [k,c,f] using hb1
  have hb2' : 5 * h ≤ (k + 3) * f := by simpa [k,f,h] using hb2
  have hb3' : 3 * (c + d) ≤ (k + s + 1) * (a + b) := by
    simpa [k,s,a,b,c,d] using hb3
  have hb4' : 4 * (f + g) ≤ (k + s + 2) * (c + d) := by
    simpa [k,s,c,d,f,g] using hb4
  have hb5' : 3 * (c + d + e) ≤ (n + 1) * (a + b + x) := by
    simpa [n,a,b,x,c,d,e] using hb5
  have hT14 : 0 ≤ T14 (k : ℚ) (c : ℚ) (f : ℚ) := T14_nonneg hb1'
  have hT15 : 0 ≤ T15 (k : ℚ) (f : ℚ) (h : ℚ) := T15_nonneg hb2'
  have hT23 : 0 ≤ T23 (k : ℚ) (s : ℚ) (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) := T23_nonneg hb3'
  have hT24 : 0 ≤ T24 (k : ℚ) (s : ℚ) (c : ℚ) (d : ℚ) (f : ℚ) (g : ℚ) := T24_nonneg hb4'
  have hT33 : 0 ≤ T33 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) :=
    T33_nonneg hb5'
  have hT2cap : a + b + x + y ≤ n.choose 2 := by
    simpa [n,a,b,x,y] using p1ge2_T2 (S := S) hq
  have hT2 : 0 ≤ T2 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) := T2_nonneg_ge2 hT2cap
  have hT3cap : c + d + e ≤ (n + 1).choose 3 := by
    simpa [n,c,d,e] using p1ge2_T3 (S := S) hq
  have hT3 : 0 ≤ T3 (n : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) :=
    T3_nonneg_ge2 (by omega) hT3cap
  -- fourfold high cap
  have hC4Hcap_nat := p1ge2_C4H_cap (S := S) hq hp4
  have hC4Hcap : f + g ≤ (k + s + 2).choose 4 := by
    simpa [k,s,f,g] using hC4Hcap_nat
  have hC4Hnonneg : 0 ≤
      ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
        (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24) - (f : ℚ) - (g : ℚ) := by
    have hEq : ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
        (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24) = C4H k s := rfl
    rw [hEq, C4H_eq_choose (k := k) (s := s)]
    have hcast : ((f + g : ℕ) : ℚ) ≤ (((k + s + 2).choose 4 : ℕ) : ℚ) := by
      exact_mod_cast hC4Hcap
    push_cast at hcast
    linarith
  -- muH bounds and nonnegativity
  have hμH_ge : 2 ≤ μH := by
    dsimp [μH, muH]
    apply le_min
    · norm_num
    · unfold muH0
      have hden : 0 < ((n : ℚ) + 1) * (((k : ℚ) + (s : ℚ)) + 2) := by positivity
      rw [le_div_iff₀ hden]
      nlinarith [hksQ, hkubQ]
  have hμH_le : μH ≤ 9 / 4 := by dsimp [μH, muH]; exact min_le_left _ _
  have hμH_ub : μH ≤ 2 * (n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * (((k : ℚ) + (s : ℚ)) + 2)) := by
    dsimp [μH, muH]
    exact min_le_right _ _
  have hAeq : A = max 0 ((18 - (n : ℚ)) / 20) := by
    dsimp [A, AH]
  have hBeq : B = 9 / 5 := rfl
  have hRH := RH_nonneg (n := (n : ℚ)) (k := (k : ℚ)) (s := (s : ℚ)) (t := (t : ℚ))
    (A := A) (B := B) (mu := μH) (a := (a : ℚ)) (b := (b : ℚ)) (c := (c : ℚ))
    (d := (d : ℚ)) (f := (f : ℚ)) (hh := (h : ℚ))
    hn3Q hk2Q hkubQ (by positivity) (by positivity) hksQ hAeq hBeq hμH_ub
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  -- positivity of the constant term
  have hMHpos : 0 < MH n k s t := MH_pos n k s t hn3 hk2 hn.symm
  have hMHeq : (2 * Depth5GeneralP1Ge2.K (n : ℚ) + (n : ℚ) - 2 * (n : ℚ) * (s : ℚ) -
        4 * (n : ℚ) * (t : ℚ) - 9 * ((n : ℚ) * ((n : ℚ) - 1) / 2) -
        3 * ((n : ℚ) + 3) / ((n : ℚ) + 1) *
          (((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6) -
        (9 - 4 * μH) * ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
          (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24)) = MH n k s t := by
    have hEq : ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
        (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24) = C4H k s := rfl
    rw [hEq]
    dsimp [MH, tauH, μH]
    ring
  -- summand nonnegativity
  have hA0 : 0 ≤ A := by rw [hAeq]; exact le_max_left _ _
  have hB0 : 0 ≤ B := by rw [hBeq]; norm_num
  have h1 : 0 ≤ A * T14 (k : ℚ) (c : ℚ) (f : ℚ) := mul_nonneg hA0 hT14
  have h2 : 0 ≤ B * T15 (k : ℚ) (f : ℚ) (h : ℚ) := mul_nonneg hB0 hT15
  have h3 : 0 ≤ (2 * (n : ℚ) / ((n : ℚ) + 1)) *
      (T23 (k : ℚ) (s : ℚ) (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) +
        T33 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)) := by
    apply mul_nonneg
    · positivity
    · linarith [hT23, hT33]
  have h4 : 0 ≤ μH * T24 (k : ℚ) (s : ℚ) (c : ℚ) (d : ℚ) (f : ℚ) (g : ℚ) :=
    mul_nonneg (by linarith) hT24
  have h5 : 0 ≤ 9 * T2 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) :=
    mul_nonneg (by norm_num) hT2
  have h6 : 0 ≤ (3 * ((n : ℚ) + 3) / ((n : ℚ) + 1)) *
      T3 (n : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
    apply mul_nonneg
    · positivity
    · exact hT3
  have h7 : 0 ≤ (9 - 4 * μH) *
      ((((k : ℚ) + (s : ℚ)) + 2) * (((k : ℚ) + (s : ℚ)) + 1) *
        (((k : ℚ) + (s : ℚ))) * (((k : ℚ) + (s : ℚ)) - 1) / 24 - (f : ℚ) - (g : ℚ)) :=
    mul_nonneg (by linarith) hC4Hnonneg
  have hHpos : 0 < H := by
    rw [hHid']
    linarith [hMHpos, hMHeq, h1, h2, h3, h4, h5, h6, h7, hRH]
  -- convert `H > 0` into `W0 - φ > 0`
  have hQnn : 0 ≤ (a : ℚ) + (b : ℚ) + (x : ℚ) + (y : ℚ) + (c : ℚ) + (d : ℚ) +
      (e : ℚ) + (f : ℚ) + (g : ℚ) + (h : ℚ) := by positivity
  have hmulnat : S.mult = n + (a + b + x + y + c + d + e + f + g + h) + S.p 5 := by
    have hm := mult_eq_sum_alpha_p5 (S := S) hq
    rw [hα1', hα2', hα3', hα4', hα5'] at hm
    omega
  have hmulQ : (S.mult : ℚ) = (n : ℚ) + Q + (S.p 5 : ℚ) := by
    have h := congrArg (fun z : ℕ => (z : ℚ)) hmulnat
    push_cast at h
    dsimp [Q]
    linarith
  have hhighQ : (S.mult : ℚ) < 2 * (S.rho : ℚ) := by exact_mod_cast hhigh
  have hGpos : 0 < (S.W0 : ℚ) - Depth5P4.phi n := by
    have hHdef : H = 2 * ((S.W0 : ℚ) - Depth5P4.phi n) - 2 * (S.rho : ℚ) + (n : ℚ) + Q := rfl
    linarith [hHpos, hHdef, hmulQ, hhighQ]
  linarith [hGpos]

end

end Depth5Gen
end NumericalSemigroup
