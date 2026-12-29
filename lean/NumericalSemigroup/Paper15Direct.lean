import NumericalSemigroup.Paper9Inequality

/-!
# Paper 15: direct Kunz-search boxes

The finite content of the direct searches is represented by
`DirectCellFiniteCheck q m`: every numerical semigroup in the finite Kunz cell
`(q,m)` has nonnegative Wilf number. This is an explicit hypothesis, not an axiom.
-/

open NumericalSemigroup
open NumericalSemigroup.GeneralTruncation

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-- The paper's local minimal-depth notion `W(S)<0≤W(T)`. -/
def IsMinimalDepthCounterexample (S : NS) : Prop :=
  S.W < 0 ∧ ∃ hq : 4 ≤ S.q, 0 ≤ (truncNS S hq).W

lemma IsMinimalDepthCounterexample.W_neg {S : NS}
    (h : IsMinimalDepthCounterexample S) : S.W < 0 := h.1

lemma IsMinimalDepthCounterexample.q_ge_four {S : NS}
    (h : IsMinimalDepthCounterexample S) : 4 ≤ S.q := h.2.choose

lemma IsMinimalDepthCounterexample.trunc_W_nonneg {S : NS}
    (h : IsMinimalDepthCounterexample S) :
    0 ≤ (truncNS S h.q_ge_four).W := by
  exact h.2.choose_spec

/-- Lower frontier for local minimal-depth counterexamples at one depth. -/
def MinimalDepthFrontier (q lower : ℕ) : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = q → lower ≤ S.L.card

/-- Semantic finite-cell output of the direct Kunz enumeration and exact search. -/
def DirectCellFiniteCheck (q m : ℕ) : Prop :=
  ∀ S : NS, S.q = q → S.mult = m → 0 ≤ S.W

/-- All direct-search cells with `7≤q≤Q`, `20≤m≤B q`. -/
def DirectSearchFiniteCheck (Q : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ q m : ℕ, 7 ≤ q → q ≤ Q → 20 ≤ m → m ≤ B q →
    DirectCellFiniteCheck q m

/-- Accepted depth-four type-dichotomy input used by the original `m≤31`
argument. It is not the weaker Paper 14 bound on `W₀`. -/
def DepthFourTypeDichotomy31 : Prop :=
  ∀ S : NS, S.q = 4 → S.mult ≤ 31 → 0 ≤ S.W

/-- Repeated conductor truncation finds a local minimal-depth counterexample,
preserving multiplicity and not increasing depth. -/
theorem exists_minimalDepth_descendant (h3 : Paper7.RecQ3W0Nonneg)
    (S : NS) (hW : S.W < 0) :
    ∃ T : NS, IsMinimalDepthCounterexample T ∧ T.mult = S.mult ∧ T.q ≤ S.q := by
  suffices H : ∀ n : ℕ, ∀ R : NS, R.q = n → R.W < 0 →
      ∃ T : NS, IsMinimalDepthCounterexample T ∧ T.mult = R.mult ∧ T.q ≤ R.q by
    exact H S.q S rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro R hRq hRW
      have hq4 : 4 ≤ R.q := Paper7.depth_ge_four_of_W_neg h3 R hRW
      let T := truncNS R hq4
      by_cases hTW : 0 ≤ T.W
      · exact ⟨R, ⟨hRW, hq4, hTW⟩, rfl, le_rfl⟩
      · have hTWneg : T.W < 0 := lt_of_not_ge hTW
        have hTq : T.q = R.q - 1 := truncNS_q R hq4
        have hTlt : T.q < n := by rw [hTq, hRq]; omega
        obtain ⟨U, hU, hUm, hUq⟩ := ih T.q hTlt T rfl hTWneg
        refine ⟨U, hU, hUm.trans (truncNS_mult R hq4), ?_⟩
        rw [hTq, hRq] at hUq
        omega

lemma DirectCellFiniteCheck.apply {q m : ℕ} (h : DirectCellFiniteCheck q m)
    (S : NS) (hq : S.q = q) (hm : S.mult = m) : 0 ≤ S.W := h S hq hm

/-- General assembly for a direct-search box at depths at least seven. -/
theorem wilf_high_of_directSearchFiniteCheck (hK : Paper31.RecKliem)
    {Q : ℕ} {B : ℕ → ℕ} (hcheck : DirectSearchFiniteCheck Q B)
    (S : NS) (hq7 : 7 ≤ S.q) (hqQ : S.q ≤ Q) (hmB : S.mult ≤ B S.q) :
    0 ≤ S.W := by
  by_contra hnonneg
  have hW : S.W < 0 := lt_of_not_ge hnonneg
  have hm20 : 20 ≤ S.mult := hK.mult_ge_twenty hW
  exact hnonneg (hcheck S.q S.mult hq7 hqQ hm20 hmB S rfl rfl)

/-- **Theorem `thm:directsearch`.** -/
theorem thm_directsearch (h3 : Paper7.RecQ3W0Nonneg)
    (hK : Paper31.RecKliem) (hS : Paper31.RecSvoray)
    (h4 : DepthFourTypeDichotomy31)
    (h5 : MinimalDepthFrontier 5 40) (h6 : MinimalDepthFrontier 6 43)
    (hcheck : DirectSearchFiniteCheck 10 (fun _ => 31))
    (S : NS) (hq : S.q ≤ 10) (hm : S.mult ≤ 31) : 0 ≤ S.W := by
  by_contra hnonneg
  have hW : S.W < 0 := lt_of_not_ge hnonneg
  obtain ⟨T, hT, hTm, hTqle⟩ := exists_minimalDepth_descendant h3 S hW
  have hTneg : T.W < 0 := hT.W_neg
  have hT4 : 4 ≤ T.q := hT.q_ge_four
  have hTm31 : T.mult ≤ 31 := by rwa [hTm]
  have hTm20 : 20 ≤ T.mult := hK.mult_ge_twenty hTneg
  have hTq10 : T.q ≤ 10 := le_trans hTqle hq
  have hn5 : 5 ≤ T.Pleft.card := hS.five_le_n hTneg
  have he5 : 5 ≤ T.embeddingDim := by
    have he := T.embeddingDim_eq_Pleft_add_pq
    omega
  have hupper := Paper9.W_neg_upper T hTneg
  by_cases hTq4 : T.q = 4
  · exact (not_le_of_gt hTneg) (h4 T hTq4 hTm31)
  by_cases hTq5 : T.q = 5
  · have hL : 40 ≤ T.L.card := h5 T hT hTq5
    have hLZ : (40 : ℤ) ≤ (T.L.card : ℤ) := by exact_mod_cast hL
    have heZ : (5 : ℤ) ≤ (T.embeddingDim : ℤ) := by exact_mod_cast he5
    have hprod : (5 : ℤ) * 40 ≤
        (T.embeddingDim : ℤ) * (T.L.card : ℤ) :=
      mul_le_mul heZ hLZ (by positivity) (by positivity)
    have hmZ : (T.mult : ℤ) ≤ 31 := by exact_mod_cast hTm31
    rw [hTq5] at hupper
    norm_num at hupper
    nlinarith
  by_cases hTq6 : T.q = 6
  · have hL : 43 ≤ T.L.card := h6 T hT hTq6
    have hLZ : (43 : ℤ) ≤ (T.L.card : ℤ) := by exact_mod_cast hL
    have heZ : (5 : ℤ) ≤ (T.embeddingDim : ℤ) := by exact_mod_cast he5
    have hprod : (5 : ℤ) * 43 ≤
        (T.embeddingDim : ℤ) * (T.L.card : ℤ) :=
      mul_le_mul heZ hLZ (by positivity) (by positivity)
    have hmZ : (T.mult : ℤ) ≤ 31 := by exact_mod_cast hTm31
    rw [hTq6] at hupper
    norm_num at hupper
    nlinarith
  · have hTq7 : 7 ≤ T.q := by omega
    have hnon := hcheck T.q T.mult hTq7 hTq10 hTm20 (by simpa using hTm31)
      T rfl rfl
    omega

/-- **Theorem `thm:directsearch32`.** -/
theorem thm_directsearch32 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 9 (fun _ => 32))
    (S : NS) (hq7 : 7 ≤ S.q) (hq9 : S.q ≤ 9) (hm : S.mult = 32) :
    0 ≤ S.W :=
  wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 hq9 (by omega)

/-- **Theorem `thm:directsearch33`.** -/
theorem thm_directsearch33 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 10 (fun _ => 33))
    (S : NS) (hq7 : 7 ≤ S.q) (hq10 : S.q ≤ 10) (hm : S.mult ≤ 33) :
    0 ≤ S.W :=
  wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 hq10 (by simpa using hm)

/-- Multiplicity profile for `thm:directsearch35`. -/
def Bound35 (q : ℕ) : ℕ := if q ≤ 9 then 36 else 35

/-- **Theorem `thm:directsearch35`.** -/
theorem thm_directsearch35 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 10 Bound35)
    (S : NS)
    (h : (7 ≤ S.q ∧ S.q ≤ 10 ∧ S.mult ≤ 35) ∨
      (7 ≤ S.q ∧ S.q ≤ 9 ∧ S.mult = 36)) : 0 ≤ S.W := by
  rcases h with ⟨hq7, hq10, hm⟩ | ⟨hq7, hq9, hm⟩
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 hq10
      (by by_cases h9 : S.q ≤ 9 <;> simp [Bound35, h9] <;> omega)
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 (by omega)
      (by simp [Bound35, hq9, hm])

/-- Multiplicity profile for `thm:directsearch37`. -/
def Bound37 (q : ℕ) : ℕ := if q ≤ 9 then 37 else 36

/-- **Theorem `thm:directsearch37`.** -/
theorem thm_directsearch37 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 10 Bound37)
    (S : NS)
    (h : (7 ≤ S.q ∧ S.q ≤ 10 ∧ S.mult ≤ 36) ∨
      (7 ≤ S.q ∧ S.q ≤ 9 ∧ S.mult ≤ 37)) : 0 ≤ S.W := by
  rcases h with ⟨hq7, hq10, hm⟩ | ⟨hq7, hq9, hm⟩
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 hq10
      (by by_cases h9 : S.q ≤ 9 <;> simp [Bound37, h9] <;> omega)
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 (by omega)
      (by simp [Bound37, hq9, hm])

/-- Multiplicity profile for `thm:directsearch38` and `thm:directsearch1037`. -/
def Bound38 (q : ℕ) : ℕ := if q ≤ 9 then 38 else 37

/-- **Theorem `thm:directsearch38`.** -/
theorem thm_directsearch38 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 9 (fun _ => 38))
    (S : NS) (hq7 : 7 ≤ S.q) (hq9 : S.q ≤ 9) (hm : S.mult ≤ 38) :
    0 ≤ S.W :=
  wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 hq9 (by simpa using hm)

/-- **Theorem `thm:directsearch1037`.** -/
theorem thm_directsearch1037 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 10 Bound38)
    (S : NS)
    (h : (7 ≤ S.q ∧ S.q ≤ 9 ∧ S.mult ≤ 38) ∨
      (S.q = 10 ∧ S.mult ≤ 37)) : 0 ≤ S.W := by
  rcases h with ⟨hq7, hq9, hm⟩ | ⟨hq10, hm⟩
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 (by omega)
      (by simp [Bound38, hq9, hm])
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S (by omega) (by omega)
      (by simp [Bound38, hq10, hm])

/-- Multiplicity profile for `thm:directsearch39`. -/
def Bound39 (q : ℕ) : ℕ := if q ≤ 8 then 39 else if q = 9 then 38 else 37

/-- **Theorem `thm:directsearch39`.** -/
theorem thm_directsearch39 (hK : Paper31.RecKliem)
    (hcheck : DirectSearchFiniteCheck 10 Bound39)
    (S : NS)
    (h : (7 ≤ S.q ∧ S.q ≤ 8 ∧ S.mult ≤ 39) ∨
      (7 ≤ S.q ∧ S.q ≤ 9 ∧ S.mult ≤ 38) ∨
      (S.q = 10 ∧ S.mult ≤ 37)) : 0 ≤ S.W := by
  rcases h with ⟨hq7, hq8, hm⟩ | ⟨hq7, hq9, hm⟩ | ⟨hq10, hm⟩
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 (by omega)
      (by simp [Bound39, hq8, hm])
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S hq7 (by omega)
      (by
        by_cases h8 : S.q ≤ 8
        · simp [Bound39, h8]
          omega
        · have hq9eq : S.q = 9 := by omega
          simp [Bound39, h8, hq9eq, hm])
  · exact wilf_high_of_directSearchFiniteCheck hK hcheck S (by omega) (by omega)
      (by simp [Bound39, hq10, hm])

end

end Paper15
end NumericalSemigroup
