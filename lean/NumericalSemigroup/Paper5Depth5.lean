import NumericalSemigroup.P4Elim
import NumericalSemigroup.Depth5Formal

/-!
# Paper 5 (`wilf-general-profiles`): depth-five paper-facing declarations

This file exposes the statements of Section 3 of
`papers/wilf-general-profiles.tex` on top of the already formalized
depth-five all-profile proof in `Depth5Gen*`, `P1Ge2*`, `Depth5Assembly`
and `P4Elim`.  Every declaration below has the paper's exact hypotheses and
conclusions (for `Φ_5` we use `Depth5P4.phi`, whose value is
`-C(n,4) - n(n-1)^2/2 = -C(n,3) - C(n+2,4) = n^2 - C(n+3,4)`).
-/

namespace NumericalSemigroup
namespace Paper5Depth5

open scoped BigOperators
open NumericalSemigroup.Section5

noncomputable section

variable {S : NS}

/-- `H_0 = C(n,4) + n(n-1)(n+5)/2` from Lemma `lem:d5p1eq`, written with
`Depth5General.H`. -/
lemma H_eq_paper (n : ℕ) :
    Depth5General.H (n : ℚ) =
      ((n.choose 4 : ℕ) : ℚ) + (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) + 5) / 2 := by
  have h4 : ((n.choose 4 : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 :=
    Depth5Bands.cast_choose_four n
  unfold Depth5General.H
  rw [h4]

/-- If `p_4 = 0` and the profile is not concentrated, then some primitive
lies in level `2` or `3`. -/
lemma p2_add_p3_pos_of_not_concentrated (hq : S.q = 5) (hp4 : S.p 4 = 0)
    (hconc : S.Pleft ≠ firstLevelPrims S) : 1 ≤ S.p 2 + S.p 3 := by
  by_contra hnot
  push Not at hnot
  have h2 : S.p 2 = 0 := by omega
  have h3 : S.p 3 = 0 := by omega
  have hP2 : S.Plevel 2 = ∅ := Finset.card_eq_zero.mp h2
  have hP3 : S.Plevel 3 = ∅ := Finset.card_eq_zero.mp h3
  apply hconc
  calc S.Pleft = S.Plevel 1 ∪ S.Plevel 2 ∪ S.Plevel 3 :=
        Depth5Gen.Pleft_eq_levels_123 hq hp4
    _ = S.Plevel 1 := by rw [hP2, hP3]; simp
    _ = insert S.mult (S.Xlevel 1) := Depth5Gen.Plevel_one_eq (by omega : 2 ≤ S.q)
    _ = firstLevelPrims S := rfl

/-- Concentrated profiles at `q = 5` satisfy the weak bound `W_0 ≥ Φ_5(n)`
because the concentrated theorem gives the stronger `W_0 - ρ ≥ Φ_5(n)`. -/
lemma depth5_concentrated_W0 (hq : S.q = 5)
    (hconc : S.Pleft = firstLevelPrims S) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  have h := Q5Bands.depth5_concentrated_NS (S := S) hq hconc
  have hrho : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
  linarith

/-- **Lemma `lem:d5p1eq`** (exact identities in the `p_1 = 1` case). -/
theorem lem_d5p1eq (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : S.p 1 = 1)
    (hst : 0 < S.p 2 + S.p 3) :
    S.alpha 2 = S.p 2 ∧
      S.alpha 3 = S.p 3 + Depth5Gen.gbeta S S.Pleft 3 2 ∧
      S.alpha 4 = Depth5Gen.gbeta S S.Pleft 4 2 + Depth5Gen.gbeta S S.Pleft 4 3 ∧
      S.alpha 5 = Depth5Gen.gbeta S S.Pleft 5 2 +
        Depth5Gen.gbeta S S.Pleft 5 3 + Depth5Gen.gbeta S S.Pleft 5 4 ∧
      S.p 2 + S.p 3 = S.Pleft.card - 1 ∧
      (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card =
        Depth5General.H (S.Pleft.card : ℚ) -
          (S.Pleft.card : ℚ) * (S.p 3 : ℚ) +
          (2 * (S.Pleft.card : ℚ) - 5) * (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ) +
          ((S.Pleft.card : ℚ) - 5) *
            ((Depth5Gen.gbeta S S.Pleft 4 2 : ℚ) + (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)) -
          5 * ((Depth5Gen.gbeta S S.Pleft 5 2 : ℚ) +
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ) + (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ)) +
          (S.rho : ℚ) := by
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ :=
    Depth5Gen.p1one_alpha_eqs (S := S) hq hp1 hp4
  have hn : S.Pleft.card = 1 + S.p 2 + S.p 3 := by
    have h := Depth5Gen.Pleft_card_eq_profile (S := S) hq hp4
    rw [hp1] at h
    omega
  have haz : S.p 2 + S.p 3 = S.Pleft.card - 1 := by omega
  set a := S.p 2
  set z := S.p 3
  set b := Depth5Gen.gbeta S S.Pleft 3 2
  set u := Depth5Gen.gbeta S S.Pleft 4 2
  set v := Depth5Gen.gbeta S S.Pleft 5 2
  set d := Depth5Gen.gbeta S S.Pleft 4 3
  set e := Depth5Gen.gbeta S S.Pleft 5 3
  set g := Depth5Gen.gbeta S S.Pleft 5 4
  have hG := Depth5Gen.W0_sub_phi_eq_G (S := S) hq hp1
    (a := a) (z := z) (b := b) (u := u) (v := v) (d := d) (e := e) (g := g)
    (by dsimp [a]) (by dsimp [z])
    (by simpa [a] using hα1) (by simpa [a] using hα2)
    (by simpa [z, b] using hα3) (by simpa [u, d] using hα4)
    (by simpa [v, e, g] using hα5) (by simpa [a, z] using hn)
  refine ⟨hα2, hα3, hα4, hα5, haz, ?_⟩
  have hG' := hG
  simpa [Depth5General.G, a, z, b, u, v, d, e, g] using hG'

/-- **Lemma `lem:d5p1`**: the depth-five bound when `p_1 = 1`, `p_4 = 0`
and the profile is not concentrated. -/
theorem lem_d5p1 (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : S.p 1 = 1)
    (hst : 0 < S.p 2 + S.p 3) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  have hn : S.Pleft.card = 1 + S.p 2 + S.p 3 := by
    have h := Depth5Gen.Pleft_card_eq_profile (S := S) hq hp4
    rw [hp1] at h
    omega
  have hn2 : 2 ≤ S.Pleft.card := by omega
  by_cases hcard : S.Pleft.card = 2
  · exact Depth5Gen.depth5_general_p1one_n2 (S := S) hq hp1 hp4 hcard
  · have hn3 : 3 ≤ S.Pleft.card := by omega
    exact Depth5Gen.depth5_general_p1one (S := S) hq hp1 hp4 hn3

/-- **Lemma `lem:d5p1ge2eq`**: the exact `W_0 - Φ_5` identity in the
`p_1 ≥ 2, p_4 = 0` variables. -/
theorem lem_d5p1ge2eq (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1) :
    S.alpha 1 = S.p 1 - 1 ∧
      S.alpha 2 = S.p 2 + Depth5Gen.gbeta S S.Pleft 2 2 ∧
      S.alpha 3 = S.p 3 + Depth5Gen.gbeta S S.Pleft 3 2 +
        Depth5Gen.gbeta S S.Pleft 3 3 ∧
      S.alpha 4 = Depth5Gen.gbeta S S.Pleft 4 2 +
        Depth5Gen.gbeta S S.Pleft 4 3 + Depth5Gen.gbeta S S.Pleft 4 4 ∧
      S.alpha 5 = Depth5Gen.gbeta S S.Pleft 5 2 +
        Depth5Gen.gbeta S S.Pleft 5 3 + Depth5Gen.gbeta S S.Pleft 5 4 +
        Depth5Gen.gbeta S S.Pleft 5 5 ∧
      S.Pleft.card = S.p 1 + S.p 2 + S.p 3 ∧
      (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card =
        Depth5GeneralP1Ge2.K (S.Pleft.card : ℚ) -
          (S.Pleft.card : ℚ) * (S.p 2 : ℚ) -
          2 * (S.Pleft.card : ℚ) * (S.p 3 : ℚ) + (S.rho : ℚ) +
          Depth5GeneralP1Ge2.Obj (S.Pleft.card : ℚ)
            (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 5 : ℚ) := by
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := Depth5Gen.p1ge2_alpha_eqs (S := S) hq hp4
  have hn : S.Pleft.card = S.p 1 + S.p 2 + S.p 3 :=
    Depth5Gen.Pleft_card_eq_profile (S := S) hq hp4
  set k := S.p 1
  set s := S.p 2
  set t := S.p 3
  set a := Depth5Gen.gbeta S S.Pleft 2 2
  set b := Depth5Gen.gbeta S S.Pleft 3 2
  set x := Depth5Gen.gbeta S S.Pleft 4 2
  set y := Depth5Gen.gbeta S S.Pleft 5 2
  set c := Depth5Gen.gbeta S S.Pleft 3 3
  set d := Depth5Gen.gbeta S S.Pleft 4 3
  set e := Depth5Gen.gbeta S S.Pleft 5 3
  set f := Depth5Gen.gbeta S S.Pleft 4 4
  set g := Depth5Gen.gbeta S S.Pleft 5 4
  set h := Depth5Gen.gbeta S S.Pleft 5 5
  have hG := Depth5Gen.W0_sub_phi_eq_KObj (S := S) hq hp4
    (k := k) (s := s) (t := t) (a := a) (b := b) (x := x) (y := y)
    (c := c) (d := d) (e := e) (f := f) (g := g) (h := h)
    (by dsimp [k]) (by dsimp [s]) (by dsimp [t])
    (by omega)
    (by simpa [k] using hα1) (by simpa [s, a] using hα2)
    (by simpa [t, b, c] using hα3) (by simpa [x, d, f] using hα4)
    (by simpa [y, e, g, h] using hα5) (by simpa [k, s, t] using hn)
  refine ⟨hα1, hα2, hα3, hα4, hα5, hn, ?_⟩
  have hG' := hG
  simpa [k, s, t, a, b, x, y, c, d, e, f, g, h] using hG'

/-- **Lemma `lem:d5highreg`**: the high regime `2ρ > m` for `p_1 ≥ 2`,
including the concentrated profile case. -/
theorem lem_d5highreg (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1)
    (hhigh : S.mult < 2 * S.rho) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  by_cases hconc : S.Pleft = firstLevelPrims S
  · exact depth5_concentrated_W0 (S := S) hq hconc
  · have hst := p2_add_p3_pos_of_not_concentrated (S := S) hq hp4 hconc
    exact Depth5Gen.depth5_general_p1ge2_high (S := S) hq hp4 hp1 hst hhigh

/-- **Lemma `lem:d5fourfold`**: the fourfold cap in the low regime. -/
theorem lem_d5fourfold (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1)
    (hlow : 2 * S.rho ≤ S.mult) :
    Depth5Gen.gbeta S S.Pleft 4 4 + Depth5Gen.gbeta S S.Pleft 5 4 ≤
      (S.p 1 + 2).choose 4 + S.p 2 * (S.p 1 + 1).choose 3 +
        max 0 (S.rho - 2) :=
  Depth5Gen.p1ge2_C4_low_cap (S := S) hq hp4 hlow

/-- Paper form of the arithmetic constant `ML` of Lemma `lem:d5ML`, with
the paper's binomial expression for `C_4`. -/
def MLPaper (n k s t : ℕ) : ℚ :=
  let N : ℚ := n
  let mu0 : ℚ := N * (N + 4) / ((N + 1) * ((k : ℚ) + (s : ℚ) + 2))
  let mu : ℚ := min (5 / 4 : ℚ) mu0
  let zeta : ℚ := 5 - 4 * mu
  let C4 : ℚ := (((k + 2).choose 4 : ℕ) : ℚ) +
    (s : ℚ) * (((k + 1).choose 3 : ℕ) : ℚ)
  Depth5GeneralP1Ge2.K N - N * (s : ℚ) - 2 * N * (t : ℚ) -
    5 * (N * (N - 1) / 2) - (2 * N + 5) / (N + 1) *
      (((n + 1).choose 3 : ℕ) : ℚ) - zeta * C4 + 2

/-- `MLPaper` agrees with the project's `MLq`. -/
lemma MLPaper_eq_MLq (n k s t : ℕ) (hk : 1 ≤ k) :
    MLPaper n k s t = Depth5GeneralP1Ge2.MLq n k s t := by
  rw [Depth5Gen.MLq_eq_ML n k s t hk]
  unfold MLPaper Depth5GeneralP1Ge2.ML
  have hC4 : Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) =
      (((k + 2).choose 4 : ℕ) : ℚ) + (s : ℚ) * (((k + 1).choose 3 : ℕ) : ℚ) :=
    Depth5Gen.C4k_cast_eq_nat k s hk
  have hn3 : (((n + 1).choose 3 : ℕ) : ℚ) =
      ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) / 6 := by
    by_cases hn : 1 ≤ n
    · exact Depth5Bands.cast_choose_three n hn
    · have hn0 : n = 0 := by omega
      subst hn0
      have hnat : (0 + 1).choose 3 = 0 := by decide
      simp [hnat]
  dsimp only
  rw [hC4, hn3]

/-- **Lemma `lem:d5ML`** (paper form): the arithmetic bound `ML ≥ 2` for
`n ≥ 6`, and the five exceptional triples for `n ≤ 5` with their exact
values. -/
theorem lem_d5ML :
    (∀ n k s t : ℕ, 6 ≤ n → 2 ≤ k → k + s + t = n → 1 ≤ s + t →
      2 ≤ MLPaper n k s t) ∧
    (∀ n k s t : ℕ, 3 ≤ n → n ≤ 5 → 2 ≤ k → k + s + t = n → 1 ≤ s + t →
      2 ≤ MLPaper n k s t ∨
        (n = 3 ∧ k = 2 ∧ s = 0 ∧ t = 1) ∨
        (n = 3 ∧ k = 2 ∧ s = 1 ∧ t = 0) ∨
        (n = 4 ∧ k = 2 ∧ s = 0 ∧ t = 2) ∨
        (n = 4 ∧ k = 2 ∧ s = 1 ∧ t = 1) ∨
        (n = 5 ∧ k = 2 ∧ s = 0 ∧ t = 3)) ∧
    MLPaper 3 2 0 1 = 0 ∧ MLPaper 3 2 1 0 = 7 / 5 ∧
    MLPaper 4 2 0 2 = -3 ∧ MLPaper 4 2 1 1 = 1 ∧
    MLPaper 5 2 0 3 = -3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k s t hn hk hsum hst
    rw [MLPaper_eq_MLq n k s t (by omega : 1 ≤ k)]
    rcases Depth5Gen.MLq_ge_two_or_exception n k s t (by omega) hk hsum hst with
      h | h
    · exact h
    · rcases h with h | h | h | h | h <;> omega
  · intro n k s t hn hn5 hk hsum hst
    rw [MLPaper_eq_MLq n k s t (by omega : 1 ≤ k)]
    exact Depth5Gen.MLq_ge_two_or_exception n k s t hn hk hsum hst
  · simpa [MLPaper_eq_MLq 3 2 0 1 (by norm_num)] using
      Depth5Gen.MLq_exception_values.1
  · simpa [MLPaper_eq_MLq 3 2 1 0 (by norm_num)] using
      Depth5Gen.MLq_exception_values.2.1
  · simpa [MLPaper_eq_MLq 4 2 0 2 (by norm_num)] using
      Depth5Gen.MLq_exception_values.2.2.1
  · simpa [MLPaper_eq_MLq 4 2 1 1 (by norm_num)] using
      Depth5Gen.MLq_exception_values.2.2.2.1
  · simpa [MLPaper_eq_MLq 5 2 0 3 (by norm_num)] using
      Depth5Gen.MLq_exception_values.2.2.2.2

/-- Paper form of the low-rho remainder `R_L` of Lemma `lem:d5lowrho`. -/
def RLPaper (n k s t a b c d f z mu : ℚ) : ℚ :=
  n * (2 * n - (k + s) + 1) / (n + 1) * a +
    n * (n - (k + s)) / (n + 1) * b -
    (k * (n + 1) + 2 * mu * (n + 1) * (k + s + 2) - 4 * n ^ 2 - 8 * n + 2) /
      (2 * (n + 1)) * c +
    (n * (n + 4) - mu * (k + s + 2) * (n + 1)) / (n + 1) * d +
    (n - k - 1) * f + (1 - (5 - 4 * mu)) * z

/-- The algebraic identity behind `lem:d5lowrho`, valid for every `n`
with `n + 1 ≠ 0` (the positivity proof of `low_identity` only needs this). -/
lemma low_identity_LowExp_all (n k s t a b x y c d e f g h rho z mu : ℚ)
    (hn1 : n + 1 ≠ 0) :
    Depth5GeneralP1Ge2.K n - n * s - 2 * n * t + rho +
        Depth5GeneralP1Ge2.Obj n a b x y c d e f g h =
      Depth5Gen.LowExp n k s t a b x y c d e f g h rho z mu := by
  unfold Depth5Gen.LowExp
  unfold Depth5GeneralP1Ge2.ML Depth5GeneralP1Ge2.C4k
  unfold Depth5GeneralP1Ge2.T14 Depth5GeneralP1Ge2.T15
  unfold Depth5GeneralP1Ge2.T23 Depth5GeneralP1Ge2.T24
  unfold Depth5GeneralP1Ge2.T33 Depth5GeneralP1Ge2.T2 Depth5GeneralP1Ge2.T3
  unfold Depth5GeneralP1Ge2.K Depth5GeneralP1Ge2.Obj
  field_simp [hn1]
  ring

/-- **Lemma `lem:d5lowrho`**: the exact low-rho identity (eq. (4.8)) with
`μ = muLow`, `ζ = 5 - 4μ`, `ML` of `lem:d5ML`, `C_4` of `lem:d5fourfold`
and `z = max 0 (ρ - 2)`. -/
theorem lem_d5lowrho (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1)
    (hlow : 2 * S.rho ≤ S.mult) :
    (S.W0 : ℚ) - Depth5P4.phi S.Pleft.card =
      Depth5GeneralP1Ge2.ML (S.Pleft.card : ℚ) (S.p 1 : ℚ) (S.p 2 : ℚ) (S.p 3 : ℚ)
        (Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2))
        ((((S.p 1 + 2).choose 4 : ℕ) : ℚ) +
          (S.p 2 : ℚ) * (((S.p 1 + 1).choose 3 : ℕ) : ℚ)) +
        ((S.rho : ℚ) - 2 - ((max 0 (S.rho - 2) : ℕ) : ℚ)) +
        (1 / 2) * Depth5GeneralP1Ge2.T14 (S.p 1 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ) (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ) +
        Depth5GeneralP1Ge2.T15 (S.p 1 : ℚ) (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 5 5 : ℚ) +
        ((S.Pleft.card : ℚ) / ((S.Pleft.card : ℚ) + 1)) *
          (Depth5GeneralP1Ge2.T23 (S.p 1 : ℚ) (S.p 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ) (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ) (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ) +
            Depth5GeneralP1Ge2.T33 (S.Pleft.card : ℚ)
            (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ) (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 2 : ℚ) (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ) (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ)) +
        Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2) *
          Depth5GeneralP1Ge2.T24 (S.p 1 : ℚ) (S.p 2 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ) (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ) (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ) +
        5 * Depth5GeneralP1Ge2.T2 (S.Pleft.card : ℚ)
          (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ) (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 2 : ℚ) (Depth5Gen.gbeta S S.Pleft 5 2 : ℚ) +
        ((2 * (S.Pleft.card : ℚ) + 5) / ((S.Pleft.card : ℚ) + 1)) *
          Depth5GeneralP1Ge2.T3 (S.Pleft.card : ℚ)
            (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ) (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
            (Depth5Gen.gbeta S S.Pleft 5 3 : ℚ) +
        (5 - 4 * Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2)) *
          ((((S.p 1 + 2).choose 4 : ℕ) : ℚ) +
            (S.p 2 : ℚ) * (((S.p 1 + 1).choose 3 : ℕ) : ℚ) +
            ((max 0 (S.rho - 2) : ℕ) : ℚ) -
            (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ) -
            (Depth5Gen.gbeta S S.Pleft 5 4 : ℚ)) +
        RLPaper (S.Pleft.card : ℚ) (S.p 1 : ℚ) (S.p 2 : ℚ) (S.p 3 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 2 2 : ℚ) (Depth5Gen.gbeta S S.Pleft 3 2 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 3 3 : ℚ) (Depth5Gen.gbeta S S.Pleft 4 3 : ℚ)
          (Depth5Gen.gbeta S S.Pleft 4 4 : ℚ)
          ((max 0 (S.rho - 2) : ℕ) : ℚ)
          (Depth5Gen.muLow S.Pleft.card (S.p 1) (S.p 2)) := by
  classical
  set n := S.Pleft.card
  set k := S.p 1
  set s := S.p 2
  set t := S.p 3
  set a := Depth5Gen.gbeta S S.Pleft 2 2
  set b := Depth5Gen.gbeta S S.Pleft 3 2
  set x := Depth5Gen.gbeta S S.Pleft 4 2
  set y := Depth5Gen.gbeta S S.Pleft 5 2
  set c := Depth5Gen.gbeta S S.Pleft 3 3
  set d := Depth5Gen.gbeta S S.Pleft 4 3
  set e := Depth5Gen.gbeta S S.Pleft 5 3
  set f := Depth5Gen.gbeta S S.Pleft 4 4
  set g := Depth5Gen.gbeta S S.Pleft 5 4
  set h := Depth5Gen.gbeta S S.Pleft 5 5
  set z : ℚ := ((max 0 (S.rho - 2) : ℕ) : ℚ)
  set mu := Depth5Gen.muLow n (S.p 1) (S.p 2)
  set C4 : ℚ := (((k + 2).choose 4 : ℕ) : ℚ) +
    (s : ℚ) * (((k + 1).choose 3 : ℕ) : ℚ)
  have hn : n = k + s + t := Depth5Gen.Pleft_card_eq_profile (S := S) hq hp4
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk2 : 2 ≤ k := by dsimp [k]; exact hp1
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := Depth5Gen.p1ge2_alpha_eqs (S := S) hq hp4
  have hG := Depth5Gen.W0_sub_phi_eq_KObj (S := S) hq hp4
    (k := k) (s := s) (t := t) (a := a) (b := b) (x := x) (y := y)
    (c := c) (d := d) (e := e) (f := f) (g := g) (h := h)
    (by dsimp [k]) (by dsimp [s]) (by dsimp [t]) hk1
    (by simpa [k] using hα1) (by simpa [s, a] using hα2)
    (by simpa [t, b, c] using hα3) (by simpa [x, d, f] using hα4)
    (by simpa [y, e, g, h] using hα5) (by simpa [k, s, t] using hn)
  have hLow := low_identity_LowExp_all
    (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ)
    (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ) (S.rho : ℚ) z mu
    (by positivity : (n : ℚ) + 1 ≠ 0)
  have hC4eq : Depth5GeneralP1Ge2.C4k (k : ℚ) (s : ℚ) = C4 := by
    dsimp [C4]
    exact Depth5Gen.C4k_cast_eq_nat k s hk1
  have hExp : (S.W0 : ℚ) - Depth5P4.phi n =
      Depth5Gen.LowExp (n : ℚ) (k : ℚ) (s : ℚ) (t : ℚ) (a : ℚ) (b : ℚ)
        (x : ℚ) (y : ℚ) (c : ℚ) (d : ℚ) (e : ℚ) (f : ℚ) (g : ℚ) (h : ℚ)
        (S.rho : ℚ) z mu := by
    have hW0 := hG
    rw [show (S.Pleft.card : ℚ) = (n : ℚ) by rfl] at hW0
    rw [hW0]
    exact hLow
  rw [hExp]
  unfold Depth5Gen.LowExp
  rw [hC4eq]
  simp only [RLPaper]

/-- **Lemma `lem:d5five`**: the five exceptional profiles are still
nonnegative. -/
theorem lem_d5five (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1)
    (hlow : 2 * S.rho ≤ S.mult) (hn5 : S.Pleft.card ≤ 5) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) := by
  by_cases hconc : S.Pleft = firstLevelPrims S
  · exact depth5_concentrated_W0 (S := S) hq hconc
  · have hst := p2_add_p3_pos_of_not_concentrated (S := S) hq hp4 hconc
    exact Depth5Gen.depth5_general_p1ge2_low (S := S) hq hp4 hp1 hst hlow

/-- **Lemma `lem:d5p1ge2`**: depth five when `p_1 ≥ 2` and `p_4 = 0`. -/
theorem lem_d5p1ge2 (hq : S.q = 5) (hp4 : S.p 4 = 0) (hp1 : 2 ≤ S.p 1) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) :=
  Depth5Gen.depth5_general_p1ge2 (S := S) hq hp4 hp1

/-- **Theorem `thm:depth5`**: every numerical semigroup of depth five
satisfies `W_0(S) ≥ Φ_5(n)` with `n = |P ∩ L|`. -/
theorem thm_depth5 (hq : S.q = 5) :
    Depth5P4.phi S.Pleft.card ≤ (S.W0 : ℚ) :=
  Depth5Gen.depth5_general_NS (S := S) hq

/-- Bridge between `Depth5P4.phi` and the paper's general `Phi_5`. -/
lemma phi5_eq_FinalConditional (n : ℕ) :
    Depth5P4.phi n = (FinalConditional.Phi 5 n : ℚ) := by
  rw [Depth5Formal.Phi5Int_eq_FinalConditional,
    Depth5Formal.phi_eq_Phi5Int_cast]

/-- **Theorem `thm:depth5`** in the integer `Phi_5` normalization used by
the rest of Paper 5. -/
theorem thm_depth5_Phi (hq : S.q = 5) :
    FinalConditional.Phi 5 S.Pleft.card ≤ S.W0 := by
  have h := thm_depth5 (S := S) hq
  have hQ : ((FinalConditional.Phi 5 S.Pleft.card : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
    rw [← phi5_eq_FinalConditional]
    exact h
  exact_mod_cast hQ

end

end Paper5Depth5
end NumericalSemigroup
