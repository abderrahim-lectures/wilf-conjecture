import NumericalSemigroup.Depth5GenLowCap

/-!
# Depth-five `p_1 ≥ 2` arithmetic layer

The identities and slack nonnegativity arguments of Section 4 of
`results/depth5-phi5-general.md`.
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Section5

noncomputable section

variable {S : NS}

/-- `W_0 - Φ_5(n)` in the `p_1 ≥ 2`, `p_4 = 0` stratum variables (eq. (4.1)). -/
lemma W0_sub_phi_eq_KObj (hq : S.q = 5) (hp4 : S.p 4 = 0)
    {k s t a b x y c d e f g h : ℕ}
    (hk : S.p 1 = k) (hs : S.p 2 = s) (ht : S.p 3 = t)
    (hk1 : 1 ≤ k)
    (hα1 : S.alpha 1 = k - 1)
    (hα2 : S.alpha 2 = s + a) (hα3 : S.alpha 3 = t + b + c)
    (hα4 : S.alpha 4 = x + d + f) (hα5 : S.alpha 5 = y + e + g + h)
    (hn : S.Pleft.card = k + s + t) :
    (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card =
      Depth5GeneralP1Ge2.K (S.Pleft.card : ℚ) -
        (S.Pleft.card : ℚ) * (s : ℚ) - 2 * (S.Pleft.card : ℚ) * (t : ℚ) +
        (S.rho : ℚ) +
        Depth5GeneralP1Ge2.Obj (S.Pleft.card : ℚ) (a : ℚ) (b : ℚ) (x : ℚ)
          (y : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) := by
  have hdq := q5_dq S hq
  have hL := q5_L_card S hq
  have hdqQ : (S.dq : ℚ) =
      1 + (S.alpha 1 : ℚ) + (S.alpha 2 : ℚ) + (S.alpha 3 : ℚ) +
        (S.alpha 4 : ℚ) + (S.alpha 5 : ℚ) := by exact_mod_cast hdq
  have hLQ : (S.L.card : ℚ) =
      5 + 4 * (S.alpha 1 : ℚ) + 3 * (S.alpha 2 : ℚ) +
        2 * (S.alpha 3 : ℚ) + (S.alpha 4 : ℚ) := by exact_mod_cast hL
  have hW0 : (S.W0 : ℚ) =
      (S.Pleft.card : ℚ) * (S.L.card : ℚ) - 5 * (S.dq : ℚ) + (S.rho : ℚ) := by
    unfold NS.W0
    rw [hq]
    push_cast
    ring
  have hphi : Depth5P4.phi S.Pleft.card =
      -((S.Pleft.card.choose 4 : ℚ)) -
        (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) ^ 2 / 2 := rfl
  have hchoose := Depth5Bands.cast_choose_four S.Pleft.card
  have hk1' : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk1]; simp
  rw [hW0, hdqQ, hLQ, hα1, hα2, hα3, hα4, hα5, hphi, hchoose, hk1', hn]
  unfold Depth5GeneralP1Ge2.K Depth5GeneralP1Ge2.Obj
  push_cast
  field_simp
  ring

lemma T14_nonneg {k c f : ℕ} (h : 4 * f ≤ (k + 2) * c) :
    0 ≤ Depth5GeneralP1Ge2.T14 (k : ℚ) (c : ℚ) (f : ℚ) := by
  unfold Depth5GeneralP1Ge2.T14
  have h' : ((4 * f : ℕ) : ℚ) ≤ (((k + 2) * c : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h'
  linarith

lemma T15_nonneg {k f hh : ℕ} (h : 5 * hh ≤ (k + 3) * f) :
    0 ≤ Depth5GeneralP1Ge2.T15 (k : ℚ) (f : ℚ) (hh : ℚ) := by
  unfold Depth5GeneralP1Ge2.T15
  have h' : ((5 * hh : ℕ) : ℚ) ≤ (((k + 3) * f : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h'
  linarith

lemma T23_nonneg {k s a b c d : ℕ} (h : 3 * (c + d) ≤ (k + s + 1) * (a + b)) :
    0 ≤ Depth5GeneralP1Ge2.T23 (k : ℚ) (s : ℚ) (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) := by
  unfold Depth5GeneralP1Ge2.T23
  have h' : ((3 * (c + d) : ℕ) : ℚ) ≤ (((k + s + 1) * (a + b) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma T24_nonneg {k s c d f g : ℕ}
    (h : 4 * (f + g) ≤ (k + s + 2) * (c + d)) :
    0 ≤ Depth5GeneralP1Ge2.T24 (k : ℚ) (s : ℚ) (c : ℚ) (d : ℚ) (f : ℚ) (g : ℚ) := by
  unfold Depth5GeneralP1Ge2.T24
  have h' : ((4 * (f + g) : ℕ) : ℚ) ≤ (((k + s + 2) * (c + d) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma T33_nonneg {n a b x c d e : ℕ}
    (h : 3 * (c + d + e) ≤ (n + 1) * (a + b + x)) :
    0 ≤ Depth5GeneralP1Ge2.T33 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (c : ℚ) (d : ℚ)
      (e : ℚ) := by
  unfold Depth5GeneralP1Ge2.T33
  have h' : ((3 * (c + d + e) : ℕ) : ℚ) ≤ (((n + 1) * (a + b + x) : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

lemma T2_nonneg_ge2 {n a b x y : ℕ} (h : a + b + x + y ≤ n.choose 2) :
    0 ≤ Depth5GeneralP1Ge2.T2 (n : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) := by
  unfold Depth5GeneralP1Ge2.T2
  have h' : ((a + b + x + y : ℕ) : ℚ) ≤ ((n.choose 2 : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [Nat.cast_choose_two] at h'
  push_cast at h' ⊢
  linarith

lemma T3_nonneg_ge2 {n c d e : ℕ} (hn : 1 ≤ n)
    (h : c + d + e ≤ (n + 1).choose 3) :
    0 ≤ Depth5GeneralP1Ge2.T3 (n : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) := by
  unfold Depth5GeneralP1Ge2.T3
  have h' : ((c + d + e : ℕ) : ℚ) ≤ (((n + 1).choose 3 : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [Depth5Bands.cast_choose_three n hn] at h'
  push_cast at h'
  linarith

lemma C4H_fg_nonneg {k s f g : ℕ}
    (h : f + g ≤ (k + s + 2).choose 4) :
    0 ≤ (k + s + 2 : ℚ) * (k + s + 1 : ℚ) * (k + s : ℚ) *
          (k + s - 1 : ℚ) / 24 - (f : ℚ) - (g : ℚ) := by
  have h' : ((f + g : ℕ) : ℚ) ≤ (((k + s + 2).choose 4 : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [Depth5Bands.cast_choose_four (k + s + 2)] at h'
  push_cast at h'
  have h24 : ((k : ℚ) + (s : ℚ) + 2) * ((k : ℚ) + (s : ℚ) + 2 - 1) *
      ((k : ℚ) + (s : ℚ) + 2 - 2) * ((k : ℚ) + (s : ℚ) + 2 - 3) / 24 =
      ((k : ℚ) + (s : ℚ) + 2) * ((k : ℚ) + (s : ℚ) + 1) *
        ((k : ℚ) + (s : ℚ)) * ((k : ℚ) + (s : ℚ) - 1) / 24 := by ring
  rw [h24] at h'
  push_cast at h' ⊢
  linarith


end

end Depth5Gen
end NumericalSemigroup
