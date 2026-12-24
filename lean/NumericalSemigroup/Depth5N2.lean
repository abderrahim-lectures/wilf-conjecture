import NumericalSemigroup.P1Ge2Final

/-!
# Depth-five, `n = 2`, `p_1 = 1`, `p_4 = 0`
-/

namespace NumericalSemigroup
namespace Depth5Gen

open scoped BigOperators
open Depth5GeneralP1Ge2
open Section5

noncomputable section

variable {S : NS}


/-- Low identity at `n = 2` (the general lemma requires `3 ≤ n` only for positivity). -/
lemma low_identity_two (z b u v d e rho : ℚ) :
    Depth5General.G 2 z b u v d e 0 rho =
      Depth5General.R0 2 - 2 * z + Depth5General.lam0 2 * Depth5General.Q 2 z
      + 2 * b + (2 - 1 / 2) * d + 5 * Depth5General.T2 2 b u v
      + Depth5General.lam0 2 * Depth5General.T3 2 z d e
      + (2 / (2 + 1)) * Depth5General.M33 2 b u d e
      + (1 / 2) * (2 * rho - e) := by
  unfold Depth5General.G Depth5General.H Depth5General.R0 Depth5General.lam0
    Depth5General.Q Depth5General.T2 Depth5General.T3 Depth5General.C3 Depth5General.M33
  norm_num
  ring

/-- High identity at `n = 2`. -/
lemma high_identity_two (z b u v d e g rho p5 : ℚ) :
    Depth5General.G 2 z b u v d e g rho =
      Depth5General.R1 2 - 2 * z + Depth5General.lam1 2 * Depth5General.Q 2 z
      + ((2 - 2) / 3) * b + (2 / 3) * p5
      + (13 / 3) * Depth5General.T2 2 b u v
      + Depth5General.lam1 2 * Depth5General.T3 2 z d e
      + (1 / 3) * (3 * rho - 2 * (2 + b + u + v + d + e + g + p5) - g)
      + (2 / 3) * Depth5General.M23 2 b d
      + Depth5General.M24 2 d g
      + (2 / (2 + 1)) * Depth5General.M33 2 b u d e := by
  unfold Depth5General.G Depth5General.H Depth5General.R1 Depth5General.lam1
    Depth5General.Q Depth5General.T2 Depth5General.T3 Depth5General.C3
    Depth5General.M23 Depth5General.M24 Depth5General.M33
  norm_num
  ring

/-- For `p_1 = 1`, `p_4 = 0` and `|Pleft| = 2`, the corrected bound holds. -/
theorem depth5_general_p1one_n2 (hq : S.q = 5) (hp1 : S.p 1 = 1) (hp4 : S.p 4 = 0)
    (hn2 : S.Pleft.card = 2) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  classical
  set a := S.p 2
  set z := S.p 3
  set b := gbeta S S.Pleft 3 2
  set u := gbeta S S.Pleft 4 2
  set v := gbeta S S.Pleft 5 2
  set d := gbeta S S.Pleft 4 3
  set e := gbeta S S.Pleft 5 3
  set g := gbeta S S.Pleft 5 4
  have hn : S.Pleft.card = 1 + a + z := by
    have h := Pleft_card_eq_profile hq hp4
    rw [hp1] at h
    simp only [a, z]
    omega
  have haz : a + z = 1 := by omega
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := p1one_alpha_eqs (S := S) hq hp1 hp4
  have hp2 : S.p 2 = a := rfl
  have hp3 : S.p 3 = z := rfl
  have hα2' : S.alpha 2 = a := hα2
  have hα3' : S.alpha 3 = z + b := by rw [hα3]
  have hα4' : S.alpha 4 = u + d := by rw [hα4]
  have hα5' : S.alpha 5 = v + e + g := by rw [hα5]
  have hG := W0_sub_phi_eq_G (S := S) hq hp1 (a := a) (z := z) (b := b)
    (u := u) (v := v) (d := d) (e := e) (g := g) hp2 hp3 hα1 hα2' hα3' hα4' hα5' (by simpa [a,z] using hn)
  -- combinatorial inputs as in p1one
  have hT2cap := p1one_T2 (S := S) hq hp1 hp4
  have hT3cap := p1one_T3_cap (S := S) hq hp1 hp4
  have hT3cap' : d + e ≤ (a + 2).choose 3 + z * (a + 1).choose 2 := by
    simpa [a, z, d, e] using hT3cap
  have hT2cap' : b + u + v ≤ S.Pleft.card.choose 2 := by
    simpa [b, u, v] using hT2cap
  have hband := p1one_band_ineqs (S := S) hq hp1 hp4
  obtain ⟨hb1, hb2, hb3⟩ := hband
  have hb1' : 3 * d ≤ (a + 2) * b := by simpa [a, b, d] using hb1
  have hb2' : 4 * g ≤ (a + 3) * d := by simpa [a, d, g] using hb2
  have hb3' : 3 * (d + e) ≤ (S.Pleft.card + 1) * (b + u) := by
    simpa [b, u, d, e] using hb3
  have he_le := gbeta_five_three_le_two_rho (S := S) hq hp1 hp4
  -- `a + z = 1`
  have hz01 : z = 0 ∨ z = 1 := by omega
  have hT2cap2 : b + u + v ≤ (2 : ℕ).choose 2 := by
    have := hT2cap'
    rwa [hn2] at this
  have hT2 : 0 ≤ Depth5General.T2 2 (b : ℚ) (u : ℚ) (v : ℚ) := T2_nonneg_nat hT2cap2
  have hT3 : 0 ≤ Depth5General.T3 2 (z : ℚ) (d : ℚ) (e : ℚ) :=
    T3_nonneg (n := 2) (a := a) (z := z) (d := d) (e := e) (by omega)
      (by simpa [a,z] using hT3cap')
  have hb3'' : 3 * (d + e) ≤ (2 + 1) * (b + u) := by
    simpa [hn2] using hb3'
  have hM33 : 0 ≤ Depth5General.M33 2 (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) :=
    M33_nonneg_nat hb3''
  have hhe : (e : ℚ) ≤ 2 * (S.rho : ℚ) := by exact_mod_cast he_le
  have hGint : ∃ q : ℤ, (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card = (q : ℚ) := by
    obtain ⟨q, hq'⟩ := phi_int_cast S.Pleft.card
    exact ⟨S.W0 - q, by rw [hq']; push_cast; ring⟩
  have hgoal_of_ge : (-1 / 2 : ℚ) ≤ (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card →
      Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
    intro hge
    obtain ⟨q, hq'⟩ := hGint
    have hZ : (-1 / 2 : ℚ) ≤ (q : ℚ) := by linarith [hge, hq']
    have hqnonneg : 0 ≤ q := by
      by_contra hneg
      have hle : q ≤ -1 := by omega
      have hleQ : (q : ℚ) ≤ -1 := by exact_mod_cast hle
      linarith
    have : (0 : ℚ) ≤ (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card := by
      rw [hq']; exact_mod_cast hqnonneg
    linarith
  by_cases hlow : 3 * S.rho ≤ 2 * S.mult
  · -- low regime
    have hg0 := gbeta_five_four_eq_zero_low (S := S) hq hp1 hp4 hlow
    have hgQ : (g : ℚ) = 0 := by exact_mod_cast hg0
    apply hgoal_of_ge
    rw [hG]
    rw [show S.Pleft.card = 2 from hn2,
      show ((2 : ℕ) : ℚ) = (2 : ℚ) by norm_num, hgQ]
    rw [low_identity_two (z : ℚ) (b : ℚ) (u : ℚ) (v : ℚ) (d : ℚ) (e : ℚ) (S.rho : ℚ)]
    rcases hz01 with hz0 | hz1
    · rw [hz0]
      simp only [Nat.cast_zero]
      have hQ0 : Depth5General.Q 2 0 = 0 := by unfold Depth5General.Q; norm_num
      have hR0 : Depth5General.R0 2 = -1 / 2 := by unfold Depth5General.R0; norm_num
      have hlam0 : 0 ≤ Depth5General.lam0 2 := by unfold Depth5General.lam0; norm_num
      have hTerm : 0 ≤ Depth5General.lam0 2 * Depth5General.Q 2 0 := by rw [hQ0]; ring_nf; exact le_rfl
      have hhalf : 0 ≤ (1 / 2 : ℚ) * (2 * (S.rho : ℚ) - (e : ℚ)) := by linarith
      have hdcoef : 0 ≤ (2 - 1 / 2 : ℚ) * (d : ℚ) := by positivity
      have hbcoef : 0 ≤ (2 : ℚ) * (b : ℚ) := by positivity
      have hT2' : 0 ≤ 5 * Depth5General.T2 2 (b : ℚ) (u : ℚ) (v : ℚ) := mul_nonneg (by norm_num) hT2
      have hT3' : 0 ≤ Depth5General.lam0 2 * Depth5General.T3 2 (0 : ℚ) (d : ℚ) (e : ℚ) :=
        mul_nonneg hlam0 (by simpa [hz0] using hT3)
      have hM33' : 0 ≤ (2 / (2 + 1) : ℚ) * Depth5General.M33 2 (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) := by
        apply mul_nonneg (by norm_num) hM33
      rw [hR0]
      linarith [hTerm, hbcoef, hdcoef, hT2', hT3', hM33', hhalf]
    · rw [hz1]
      simp only [Nat.cast_one]
      have hQ1 : Depth5General.Q 2 1 = 1 := by unfold Depth5General.Q; norm_num
      have hR0 : Depth5General.R0 2 = -1 / 2 := by unfold Depth5General.R0; norm_num
      have hlam0 : Depth5General.lam0 2 = 5 / 2 := by unfold Depth5General.lam0; norm_num
      have hcomb : Depth5General.R0 2 - 2 * (1 : ℚ) + Depth5General.lam0 2 * Depth5General.Q 2 1 = 0 := by
        rw [hR0, hQ1, hlam0]; norm_num
      have hhalf : 0 ≤ (1 / 2 : ℚ) * (2 * (S.rho : ℚ) - (e : ℚ)) := by linarith
      have hdcoef : 0 ≤ (2 - 1 / 2 : ℚ) * (d : ℚ) := by positivity
      have hbcoef : 0 ≤ (2 : ℚ) * (b : ℚ) := by positivity
      have hT2' : 0 ≤ 5 * Depth5General.T2 2 (b : ℚ) (u : ℚ) (v : ℚ) := mul_nonneg (by norm_num) hT2
      have hT3' : 0 ≤ Depth5General.lam0 2 * Depth5General.T3 2 (1 : ℚ) (d : ℚ) (e : ℚ) :=
        mul_nonneg (by rw [hlam0]; norm_num) (by simpa [hz1] using hT3)
      have hM33' : 0 ≤ (2 / (2 + 1) : ℚ) * Depth5General.M33 2 (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) := by
        apply mul_nonneg (by norm_num) hM33
      linarith [hcomb, hbcoef, hdcoef, hT2', hT3', hM33', hhalf]
  · -- high regime
    have hgt : 2 * S.mult < 3 * S.rho := by omega
    have hg_high := gbeta_five_four_le_high (S := S) hq hp1 hp4 hgt
    have hm := p1one_mult_eq (S := S) hq hp1 hp4
    have hmQ : (S.mult : ℚ) = (S.Pleft.card : ℚ) + (b : ℚ) + (u : ℚ) +
        (v : ℚ) + (d : ℚ) + (e : ℚ) + (g : ℚ) + (S.p 5 : ℚ) := by
      have hm' := congrArg (fun x : ℕ => (x : ℚ)) hm
      push_cast at hm'
      simpa [b, u, v, d, e, g] using hm'
    have hmg : (g : ℚ) ≤ 3 * (S.rho : ℚ) -
        2 * ((S.Pleft.card : ℚ) + (b : ℚ) + (u : ℚ) + (v : ℚ) + (d : ℚ) +
          (e : ℚ) + (g : ℚ) + (S.p 5 : ℚ)) := by
      have hgold : (g : ℚ) ≤ 3 * (S.rho : ℚ) - 2 * (S.mult : ℚ) := by
        have hcast : (g : ℚ) ≤ ((3 * S.rho - 2 * S.mult : ℕ) : ℚ) := by
          exact_mod_cast hg_high
        rw [Nat.cast_sub (by omega : 2 * S.mult ≤ 3 * S.rho)] at hcast
        push_cast at hcast
        linarith
      rw [hmQ] at hgold
      exact hgold
    have hM23 : 0 ≤ Depth5General.M23 2 (b : ℚ) (d : ℚ) := by
      apply M23_nonneg_nat
      have hle : a + 2 ≤ 2 + 1 := by omega
      calc 3 * d ≤ (a + 2) * b := hb1'
        _ ≤ (2 + 1) * b := Nat.mul_le_mul_right b hle
    have hM24 : 0 ≤ Depth5General.M24 2 (d : ℚ) (g : ℚ) := by
      apply M24_nonneg_nat
      have hle : a + 3 ≤ 2 + 2 := by omega
      calc 4 * g ≤ (a + 3) * d := hb2'
        _ ≤ (2 + 2) * d := Nat.mul_le_mul_right d hle
    have hT3' : 0 ≤ Depth5General.T3 2 (z : ℚ) (d : ℚ) (e : ℚ) := hT3
    have hM33' : 0 ≤ Depth5General.M33 2 (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) := hM33
    rw [← sub_nonneg, hG]
    rw [show S.Pleft.card = 2 from hn2,
      show ((2 : ℕ) : ℚ) = (2 : ℚ) by norm_num]
    rw [high_identity_two (z : ℚ) (b : ℚ) (u : ℚ) (v : ℚ) (d : ℚ) (e : ℚ)
      (g : ℚ) (S.rho : ℚ) (S.p 5 : ℚ)]
    rcases hz01 with hz0 | hz1
    · rw [hz0]
      simp only [Nat.cast_zero]
      have hQ0 : Depth5General.Q 2 0 = 0 := by unfold Depth5General.Q; norm_num
      have hR1 : Depth5General.R1 2 = 5 / 3 := by unfold Depth5General.R1; norm_num
      have hTerm : 0 ≤ Depth5General.lam1 2 * Depth5General.Q 2 0 := by rw [hQ0]; ring_nf; exact le_rfl
      have hb : 0 ≤ ((2 : ℚ) - 2) / 3 * (b : ℚ) := by norm_num
      have hp5 : 0 ≤ (2 / 3 : ℚ) * (S.p 5 : ℚ) := by positivity
      have hT2' : 0 ≤ (13 / 3 : ℚ) * Depth5General.T2 2 (b : ℚ) (u : ℚ) (v : ℚ) := by
        apply mul_nonneg (by norm_num) hT2
      have hT3'' : 0 ≤ Depth5General.lam1 2 * Depth5General.T3 2 (0 : ℚ) (d : ℚ) (e : ℚ) := by
        apply mul_nonneg
        · unfold Depth5General.lam1; norm_num
        · simpa [hz0] using hT3'
      have hGm : 0 ≤ (1 / 3 : ℚ) * (3 * (S.rho : ℚ) - 2 * (S.mult : ℚ) - (g : ℚ)) := by
        have : 0 ≤ 3 * (S.rho : ℚ) - 2 * (S.mult : ℚ) - (g : ℚ) := by
          rw [← hmQ] at hmg
          linarith [hmg, hn2]
        positivity
      have hM23' : 0 ≤ (2 / 3 : ℚ) * Depth5General.M23 2 (b : ℚ) (d : ℚ) := by
        apply mul_nonneg (by norm_num) hM23
      have hM24' : 0 ≤ Depth5General.M24 2 (d : ℚ) (g : ℚ) := hM24
      have hM33'' : 0 ≤ (2 / (2 + 1) : ℚ) * Depth5General.M33 2 (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) := by
        apply mul_nonneg (by norm_num) hM33'
      rw [hR1]
      linarith [hTerm, hb, hp5, hT2', hT3'', hGm, hM23', hM24', hM33'']
    · rw [hz1]
      simp only [Nat.cast_one]
      have hQ1 : Depth5General.Q 2 1 = 1 := by unfold Depth5General.Q; norm_num
      have hR1 : Depth5General.R1 2 = 5 / 3 := by unfold Depth5General.R1; norm_num
      have hlam1 : Depth5General.lam1 2 = 7 / 3 := by unfold Depth5General.lam1; norm_num
      have hcomb : Depth5General.R1 2 - 2 * (1 : ℚ) + Depth5General.lam1 2 * Depth5General.Q 2 1 = 2 := by
        unfold Depth5General.R1 Depth5General.lam1 Depth5General.Q
        norm_num
      have hb : 0 ≤ ((2 : ℚ) - 2) / 3 * (b : ℚ) := by norm_num
      have hp5 : 0 ≤ (2 / 3 : ℚ) * (S.p 5 : ℚ) := by positivity
      have hT2' : 0 ≤ (13 / 3 : ℚ) * Depth5General.T2 2 (b : ℚ) (u : ℚ) (v : ℚ) := by
        apply mul_nonneg (by norm_num) hT2
      have hT3'' : 0 ≤ Depth5General.lam1 2 * Depth5General.T3 2 (1 : ℚ) (d : ℚ) (e : ℚ) := by
        apply mul_nonneg
        · unfold Depth5General.lam1; norm_num
        · simpa [hz1] using hT3'
      have hGm : 0 ≤ (1 / 3 : ℚ) * (3 * (S.rho : ℚ) - 2 * (S.mult : ℚ) - (g : ℚ)) := by
        have : 0 ≤ 3 * (S.rho : ℚ) - 2 * (S.mult : ℚ) - (g : ℚ) := by
          rw [← hmQ] at hmg
          linarith [hmg, hn2]
        positivity
      have hM23' : 0 ≤ (2 / 3 : ℚ) * Depth5General.M23 2 (b : ℚ) (d : ℚ) := by
        apply mul_nonneg (by norm_num) hM23
      have hM24' : 0 ≤ Depth5General.M24 2 (d : ℚ) (g : ℚ) := hM24
      have hM33'' : 0 ≤ (2 / (2 + 1) : ℚ) * Depth5General.M33 2 (b : ℚ) (u : ℚ) (d : ℚ) (e : ℚ) := by
        apply mul_nonneg (by norm_num) hM33'
      linarith [hcomb, hb, hp5, hT2', hT3'', hGm, hM23', hM24', hM33'']

end

end Depth5Gen
end NumericalSemigroup
