import NumericalSemigroup.P1Ge2Caps2

/-!
# Depth-five `p_1 ≥ 2`: the low regime `2ρ ≤ m`
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2
open Section5

noncomputable section

variable {S : NS}

/-- `C4k` agrees with the natural binomial expression. -/
lemma C4k_cast_eq_nat (k s : ℕ) (hk : 1 ≤ k) :
    Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) =
      (((k + 2).choose 4 : ℕ) : ℚ) + (s : ℚ) * (((k + 1).choose 3 : ℕ) : ℚ) := by
  unfold Depth5GeneralP1Ge2.C4k
  rw [Depth5Bands.cast_choose_four (k + 2),
    Depth5Bands.cast_choose_three k hk]
  push_cast
  ring

/-- `ρ - 2 - max 0 (ρ-2) ≥ -2`. -/
lemma rho_sub_two_sub_z_ge (rho : ℕ) :
    -2 ≤ (rho : ℚ) - 2 - ((max 0 (rho - 2) : ℕ) : ℚ) := by
  by_cases h : rho ≤ 2
  · have hz : max 0 (rho - 2) = 0 := by omega
    rw [hz]; push_cast
    have : (rho : ℚ) ≤ 2 := by exact_mod_cast h
    linarith
  · have hge : 2 ≤ rho := by omega
    have hz : max 0 (rho - 2) = rho - 2 := max_eq_right (by omega)
    rw [hz, Nat.cast_sub hge]
    push_cast
    linarith

/-- `φ_5(r)` is the cast of an integer. -/
lemma phi_int_cast (r : ℕ) : ∃ q : ℤ, Depth5P4.phi r = (q : ℚ) := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨0, by norm_num [Depth5P4.phi]⟩
  · have hr : 1 ≤ r := by omega
    have hdvd : 2 ∣ r * (r - 1) := (even_iff_two_dvd).mp (Nat.even_mul_pred_self r)
    have hmul : 2 * (r * (r - 1) / 2) = r * (r - 1) := Nat.mul_div_cancel' hdvd
    have hmulQ : (2 : ℚ) * ((r * (r - 1) / 2 : ℕ) : ℚ) = (r : ℚ) * ((r : ℚ) - 1) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hmul
      push_cast at this
      rw [Nat.cast_sub hr] at this
      push_cast at this
      linarith
    have hrm1 : (((r - 1 : ℕ)) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub hr]; push_cast; ring
    have hcastprod : ((((r * (r - 1) / 2) * (r - 1) : ℕ)) : ℚ) =
        ((r * (r - 1) / 2 : ℕ) : ℚ) * ((r : ℚ) - 1) := by
      rw [Nat.cast_mul, hrm1]
    have h2 : (r : ℚ) * ((r : ℚ) - 1) ^ 2 / 2 =
        ((((r * (r - 1) / 2) * (r - 1) : ℕ)) : ℚ) := by
      rw [hcastprod]
      nlinarith [hmulQ]
    refine ⟨-((r.choose 4 : ℕ) : ℤ) - ((((r * (r - 1) / 2) * (r - 1) : ℕ)) : ℤ), ?_⟩
    unfold Depth5P4.phi
    rw [h2]
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast]

/-- The RHS of the low-regime identity `(4.8)`. -/
def LowExp (n k s t a b x y c d e f g h rho z mu : ℚ) : ℚ :=
  Depth5GeneralP1Ge2.ML n k s t mu (Depth5GeneralP1Ge2.C4k k s) + (rho - 2 - z)
    + (1 / 2) * Depth5GeneralP1Ge2.T14 k c f + Depth5GeneralP1Ge2.T15 k f h
    + (n / (n + 1)) * (Depth5GeneralP1Ge2.T23 k s a b c d +
        Depth5GeneralP1Ge2.T33 n a b x c d e)
    + mu * Depth5GeneralP1Ge2.T24 k s c d f g
    + 5 * Depth5GeneralP1Ge2.T2 n a b x y
    + ((2 * n + 5) / (n + 1)) * Depth5GeneralP1Ge2.T3 n c d e
    + (5 - 4 * mu) * (Depth5GeneralP1Ge2.C4k k s + z - f - g)
    + (n * (2 * n - (k + s) + 1) / (n + 1) * a
      + n * (n - (k + s)) / (n + 1) * b
      - (k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2)
          / (2 * (n + 1)) * c
      + (n * (n + 4) - mu * (k + s + 2) * (n + 1)) / (n + 1) * d
      + (n - k - 1) * f + (1 - (5 - 4 * mu)) * z)

lemma low_identity_LowExp (n k s t a b x y c d e f g h rho z mu : ℚ) (hn : 3 ≤ n) :
    Depth5GeneralP1Ge2.K n - n * s - 2 * n * t + rho +
        Depth5GeneralP1Ge2.Obj n a b x y c d e f g h =
      LowExp n k s t a b x y c d e f g h rho z mu := by
  unfold LowExp
  exact low_identity n k s t a b x y c d e f g h rho z mu hn

/-- Lower bound for `LowExp` obtained by dropping the nonnegative slack terms
except the `T_3` term (kept for the exceptional profiles). -/
lemma LowExp_ge_core (n k s t a b x y c d e f g h rho z mu : ℚ)
    (hhalf14 : 0 ≤ (1 / 2 : ℚ) * Depth5GeneralP1Ge2.T14 k c f)
    (hT15 : 0 ≤ Depth5GeneralP1Ge2.T15 k f h)
    (h23_33 : 0 ≤ (n / (n + 1)) * (Depth5GeneralP1Ge2.T23 k s a b c d +
      Depth5GeneralP1Ge2.T33 n a b x c d e))
    (h24 : 0 ≤ mu * Depth5GeneralP1Ge2.T24 k s c d f g)
    (h2term : 0 ≤ 5 * Depth5GeneralP1Ge2.T2 n a b x y)
    (hC4term : 0 ≤ (5 - 4 * mu) * (Depth5GeneralP1Ge2.C4k k s + z - f - g))
    (hRL : 0 ≤ n * (2 * n - (k + s) + 1) / (n + 1) * a
      + n * (n - (k + s)) / (n + 1) * b
      - (k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2)
          / (2 * (n + 1)) * c
      + (n * (n + 4) - mu * (k + s + 2) * (n + 1)) / (n + 1) * d
      + (n - k - 1) * f + (1 - (5 - 4 * mu)) * z) :
    Depth5GeneralP1Ge2.ML n k s t mu (Depth5GeneralP1Ge2.C4k k s) + (rho - 2 - z)
      + ((2 * n + 5) / (n + 1)) * Depth5GeneralP1Ge2.T3 n c d e ≤
    LowExp n k s t a b x y c d e f g h rho z mu := by
  unfold LowExp
  linarith [hhalf14, hT15, h23_33, h24, h2term, hC4term, hRL]

set_option maxHeartbeats 2000000 in
/-- Low-regime theorem for `p_1 ≥ 2`, non-concentrated profiles. -/
theorem depth5_general_p1ge2_low (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hp1 : 2 ≤ S.p 1) (hst : 1 ≤ S.p 2 + S.p 3) (hlow : 2 * S.rho ≤ S.mult) :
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
  have hstQ : (1 : ℚ) ≤ (s : ℚ) + (t : ℚ) := by exact_mod_cast hst'
  have hksQ : (k : ℚ) + (s : ℚ) + (t : ℚ) = (n : ℚ) := by
    have := congrArg (fun z : ℕ => (z : ℚ)) hn
    push_cast at this
    linarith
  have hksn : (k : ℚ) + (s : ℚ) ≤ (n : ℚ) := by
    have ht0 : (0 : ℚ) ≤ (t : ℚ) := by positivity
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
  set z : ℚ := ((max 0 (S.rho - 2) : ℕ) : ℚ)
  set μ : ℚ := muLow n k s
  have hExp : (S.W0 : ℚ) - Depth5P4.phi n =
      LowExp (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
        (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
    rw [hG']
    exact low_identity_LowExp (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) (a : ℚ) (b : ℚ)
      (x : ℚ) (y : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ)
      (S.rho : ℚ) z μ hn3Q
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
  have hC4cap_nat := p1ge2_C4_low_cap (S := S) hq hp4 hlow
  have hC4cap : f + g ≤ (k + 2).choose 4 + s * (k + 1).choose 3 + max 0 (S.rho - 2) := by
    simpa [k,s,f,g] using hC4cap_nat
  have hC4r : 0 ≤ C4k (k : ℚ) (s : ℚ) + z - (f : ℚ) - (g : ℚ) := by
    rw [C4k_cast_eq_nat k s (by omega : 1 ≤ k)]
    have hcast : ((f + g : ℕ) : ℚ) ≤
        (((k + 2).choose 4 + s * (k + 1).choose 3 + max 0 (S.rho - 2) : ℕ) : ℚ) := by
      exact_mod_cast hC4cap
    push_cast at hcast
    dsimp [z]
    push_cast
    linarith
  obtain ⟨hmu1, hmule⟩ := muLow_bounds (n := n) (k := k) (s := s) hn3 hksn
  have hmu1' : 1 ≤ μ := by dsimp [μ]; exact hmu1
  have hmule' : μ ≤ 5 / 4 := by dsimp [μ]; exact hmule
  have hmuub : μ ≤ (n : ℚ) * ((n : ℚ) + 4) /
      (((n : ℚ) + 1) * ((k : ℚ) + (s : ℚ) + 2)) := by
    dsimp [μ, muLow]
    exact min_le_right _ _
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hrhoz : -2 ≤ (S.rho : ℚ) - 2 - z := by
    dsimp [z]
    exact rho_sub_two_sub_z_ge S.rho
  have hRL := RL_nonneg (n := (n : ℚ)) (k := (k : ℚ)) (s := (s : ℚ)) (t := (t : ℚ))
    (mu := μ) (a := (a : ℚ)) (b := (b : ℚ)) (c := (c : ℚ)) (d := (d : ℚ))
    (f := (f : ℚ)) (z := z) hn3Q hk2Q (by positivity) (by positivity)
    hksQ hstQ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hz0 hmu1' hmuub
  -- nonnegativity of individual RHS summands
  have hhalf14 : 0 ≤ (1 / 2 : ℚ) * T14 (k : ℚ) (c : ℚ) (f : ℚ) :=
    mul_nonneg (by norm_num) hT14
  have h23_33 : 0 ≤ (n : ℚ) / ((n : ℚ) + 1) *
      (T23 (k : ℚ) (s : ℚ) (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) +
        T33 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)) := by
    apply mul_nonneg
    · positivity
    · linarith [hT23, hT33]
  have h24 : 0 ≤ μ * T24 (k : ℚ) (s : ℚ) (c : ℚ) (d : ℚ) (f : ℚ) (g : ℚ) :=
    mul_nonneg (by linarith [hmu1']) hT24
  have h2term : 0 ≤ 5 * T2 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) :=
    mul_nonneg (by norm_num) hT2
  have hC4term : 0 ≤ (5 - 4 * μ) * (C4k (k : ℚ) (s : ℚ) + z - (f : ℚ) - (g : ℚ)) :=
    mul_nonneg (by linarith [hmule']) hC4r
  have hMLval : Depth5GeneralP1Ge2.ML (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) μ
      (C4k (k : ℚ) (s : ℚ)) = Depth5GeneralP1Ge2.MLq n k s t := by
    dsimp [μ, muLow]
    exact (MLq_eq_ML n k s t (by omega : 1 ≤ k)).symm
  have hcore := LowExp_ge_core (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) (a : ℚ) (b : ℚ)
    (x : ℚ) (y : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ)
    (S.rho : ℚ) z μ hhalf14 hT15 h23_33 h24 h2term hC4term hRL
  obtain hMLor := MLq_ge_two_or_exception n k s t hn3 hk2 hn.symm hst'
  rcases hMLor with hML2 | hexc
  · -- generic case ML ≥ 2
    have hMLterm : 2 ≤ Depth5GeneralP1Ge2.ML (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) μ
        (C4k (k : ℚ) (s : ℚ)) := by rw [hMLval]; exact hML2
    have hT3prod : 0 ≤ ((2 * (n : ℚ) + 5) / ((n : ℚ) + 1)) *
        T3 (n : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
      apply mul_nonneg
      · positivity
      · exact hT3
    have hgoal : 0 ≤ (S.W0 : ℚ) - Depth5P4.phi n := by
      rw [hExp]
      linarith [hcore, hMLterm, hrhoz, hT3prod]
    exact le_of_sub_nonneg hgoal
  · -- exceptional profiles
    have hval3201 := MLq_exception_values.1
    have hval3210 := MLq_exception_values.2.1
    have hval402 := MLq_exception_values.2.2.1
    have hval411 := MLq_exception_values.2.2.2.1
    have hval503 := MLq_exception_values.2.2.2.2
    rcases hexc with ⟨hn', hk', hs', ht'⟩ | ⟨hn', hk', hs', ht'⟩ |
      ⟨hn', hk', hs', ht'⟩ | ⟨hn', hk', hs', ht'⟩ | ⟨hn', hk', hs', ht'⟩
    · -- (3,2,0,1)
      have hp1e : S.p 1 = 2 := by simpa [k] using hk'
      have hp2e : S.p 2 = 0 := by simpa [s] using hs'
      have hp3e : S.p 3 = 1 := by simpa [t] using ht'
      have hcap := triple_cap_p1eq2_p2zero (S := S) hq hp4 hp1e hp2e
      rw [hp3e] at hcap
      have hcapQ : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤ 2 := by exact_mod_cast hcap
      have hT3strong : (2 : ℚ) ≤ T3 (3 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
        unfold T3; norm_num; linarith
      simp only [hn', hk', hs', ht', Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hcore hMLval hExp hT3
      have hcore' : (0 : ℚ) + ((S.rho : ℚ) - 2 - z) +
          ((2 * (3 : ℚ) + 5) / ((3 : ℚ) + 1)) * T3 (3 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)
          ≤ LowExp (3 : ℚ) (2 : ℚ) (0 : ℚ) (1 : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
            (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
        rw [hMLval, hval3201] at hcore
        exact hcore
      have hgoal : 0 ≤ (S.W0 : ℚ) - Depth5P4.phi 3 := by
        rw [hExp]
        have hcoef : 0 ≤ ((2 * (3 : ℚ) + 5) / ((3 : ℚ) + 1)) := by norm_num
        have hT3term : ((2 * (3 : ℚ) + 5) / ((3 : ℚ) + 1)) * 2 ≤
            ((2 * (3 : ℚ) + 5) / ((3 : ℚ) + 1)) * T3 (3 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) :=
          mul_le_mul_of_nonneg_left hT3strong hcoef
        linarith [hcore', hrhoz, hT3term]
      exact le_of_sub_nonneg (by simpa [hn'] using hgoal)
    · -- (3,2,1,0)
      simp only [hn', hk', hs', ht', Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hcore hMLval hExp hT3
      have hcore' : (7 / 5 : ℚ) + ((S.rho : ℚ) - 2 - z) +
          ((2 * (3 : ℚ) + 5) / ((3 : ℚ) + 1)) * T3 (3 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)
          ≤ LowExp (3 : ℚ) (2 : ℚ) (1 : ℚ) (0 : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
            (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
        rw [hMLval, hval3210] at hcore
        exact hcore
      have hlowexp : (-3 / 5 : ℚ) ≤ LowExp (3 : ℚ) (2 : ℚ) (1 : ℚ) (0 : ℚ)
          (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ)
          (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
        have hcoef : 0 ≤ ((2 * (3 : ℚ) + 5) / ((3 : ℚ) + 1)) := by norm_num
        have hT3term := mul_nonneg hcoef hT3
        linarith [hcore', hrhoz, hT3term]
      have hGle : (-3 / 5 : ℚ) ≤ (S.W0 : ℚ) - Depth5P4.phi 3 := by
        rw [hExp]; exact hlowexp
      obtain ⟨q, hq⟩ := phi_int_cast 3
      have hZeq : (S.W0 : ℚ) - Depth5P4.phi 3 = ((S.W0 - q : ℤ) : ℚ) := by
        rw [hq]; push_cast; ring
      have hZnonneg : 0 ≤ (S.W0 - q : ℤ) := by
        by_contra hneg
        have hle : (S.W0 - q : ℤ) ≤ -1 := by omega
        have hleQ : ((S.W0 - q : ℤ) : ℚ) ≤ -1 := by exact_mod_cast hle
        linarith [hGle, hZeq, hleQ]
      have hgoal : 0 ≤ (S.W0 : ℚ) - Depth5P4.phi 3 := by
        rw [hZeq]
        exact_mod_cast hZnonneg
      exact le_of_sub_nonneg (by simpa [hn'] using hgoal)
    · -- (4,2,0,2)
      have hp1e : S.p 1 = 2 := by simpa [k] using hk'
      have hp2e : S.p 2 = 0 := by simpa [s] using hs'
      have hp3e : S.p 3 = 2 := by simpa [t] using ht'
      have hcap := triple_cap_p1eq2_p2zero (S := S) hq hp4 hp1e hp2e
      rw [hp3e] at hcap
      have hcapQ : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤ 3 := by exact_mod_cast hcap
      have hT3strong : (7 : ℚ) ≤ T3 (4 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
        unfold T3; norm_num; linarith
      simp only [hn', hk', hs', ht', Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hcore hMLval hExp hT3
      have hcore' : (-3 : ℚ) + ((S.rho : ℚ) - 2 - z) +
          ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) * T3 (4 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)
          ≤ LowExp (4 : ℚ) (2 : ℚ) (0 : ℚ) (2 : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
            (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
        rw [hMLval, hval402] at hcore
        exact hcore
      have hgoal : 0 ≤ (S.W0 : ℚ) - Depth5P4.phi 4 := by
        rw [hExp]
        have hcoef : 0 ≤ ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) := by norm_num
        have hT3term : ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) * 7 ≤
            ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) * T3 (4 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) :=
          mul_le_mul_of_nonneg_left hT3strong hcoef
        linarith [hcore', hrhoz, hT3term]
      exact le_of_sub_nonneg (by simpa [hn'] using hgoal)
    · -- (4,2,1,1)
      have hp1e : S.p 1 = 2 := by simpa [k] using hk'
      have hp2e : S.p 2 = 1 := by simpa [s] using hs'
      have hp3e : S.p 3 = 1 := by simpa [t] using ht'
      have hcap := triple_cap_p1eq2_p2eq1_p3eq1 (S := S) hq hp4 hp1e hp2e hp3e hlow
      have hcapQ : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤ 6 := by exact_mod_cast hcap
      have hT3strong : (4 : ℚ) ≤ T3 (4 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
        unfold T3; norm_num; linarith
      simp only [hn', hk', hs', ht', Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hcore hMLval hExp hT3
      have hcore' : (1 : ℚ) + ((S.rho : ℚ) - 2 - z) +
          ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) * T3 (4 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)
          ≤ LowExp (4 : ℚ) (2 : ℚ) (1 : ℚ) (1 : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
            (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
        rw [hMLval, hval411] at hcore
        exact hcore
      have hgoal : 0 ≤ (S.W0 : ℚ) - Depth5P4.phi 4 := by
        rw [hExp]
        have hcoef : 0 ≤ ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) := by norm_num
        have hT3term : ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) * 4 ≤
            ((2 * (4 : ℚ) + 5) / ((4 : ℚ) + 1)) * T3 (4 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) :=
          mul_le_mul_of_nonneg_left hT3strong hcoef
        linarith [hcore', hrhoz, hT3term]
      exact le_of_sub_nonneg (by simpa [hn'] using hgoal)
    · -- (5,2,0,3)
      have hp1e : S.p 1 = 2 := by simpa [k] using hk'
      have hp2e : S.p 2 = 0 := by simpa [s] using hs'
      have hp3e : S.p 3 = 3 := by simpa [t] using ht'
      have hcap := triple_cap_p1eq2_p2zero (S := S) hq hp4 hp1e hp2e
      rw [hp3e] at hcap
      have hcapQ : (c : ℚ) + (d : ℚ) + (e : ℚ) ≤ 4 := by exact_mod_cast hcap
      have hT3strong : (16 : ℚ) ≤ T3 (5 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
        unfold T3; norm_num; linarith
      simp only [hn', hk', hs', ht', Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hcore hMLval hExp hT3
      have hcore' : (-3 : ℚ) + ((S.rho : ℚ) - 2 - z) +
          ((2 * (5 : ℚ) + 5) / ((5 : ℚ) + 1)) * T3 (5 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ)
          ≤ LowExp (5 : ℚ) (2 : ℚ) (0 : ℚ) (3 : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
            (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z μ := by
        rw [hMLval, hval503] at hcore
        exact hcore
      have hgoal : 0 ≤ (S.W0 : ℚ) - Depth5P4.phi 5 := by
        rw [hExp]
        have hcoef : 0 ≤ ((2 * (5 : ℚ) + 5) / ((5 : ℚ) + 1)) := by norm_num
        have hT3term : ((2 * (5 : ℚ) + 5) / ((5 : ℚ) + 1)) * 16 ≤
            ((2 * (5 : ℚ) + 5) / ((5 : ℚ) + 1)) * T3 (5 : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) :=
          mul_le_mul_of_nonneg_left hT3strong hcoef
        linarith [hcore', hrhoz, hT3term]
      exact le_of_sub_nonneg (by simpa [hn'] using hgoal)

end

end Depth5Gen
end NumericalSemigroup
