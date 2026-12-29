import NumericalSemigroup.Paper12BoolTable

namespace Paper12Boolean

open Filter Asymptotics Topology

/-- The elementary strict step `(1+1/j)^j < (1+1/(j+1))^(j+1)`.
It follows from strict two-term weighted AM--GM. -/
lemma one_add_div_pow_lt_succ (j : ℕ) (hj : 1 ≤ j) :
    (1 + 1 / (j : ℝ)) ^ j <
      (1 + 1 / ((j + 1 : ℕ) : ℝ)) ^ (j + 1) := by
  have hx : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hx1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  let w₁ : ℝ := (j : ℝ) / ((j : ℝ) + 1)
  let w₂ : ℝ := 1 / ((j : ℝ) + 1)
  let p₁ : ℝ := 1 + 1 / (j : ℝ)
  let p₂ : ℝ := 1
  have hw₁ : 0 < w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0 < w₂ := by dsimp [w₂]; positivity
  have hp₁ : 0 ≤ p₁ := by dsimp [p₁]; positivity
  have hp₂ : 0 ≤ p₂ := by dsimp [p₂]; norm_num
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp
  have hpne : p₁ ≠ p₂ := by
    dsimp [p₁, p₂]
    have hinv : (1 : ℝ) / (j : ℝ) ≠ 0 := by positivity
    intro heq
    have hz : (1 : ℝ) / (j : ℝ) = 0 := by linarith
    exact hinv hz
  have h := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos
    hw₁ hw₂ hp₁ hp₂ hw).2 hpne
  have harith : w₁ * p₁ + w₂ * p₂ = 1 + 1 / ((j : ℝ) + 1) := by
    dsimp [w₁, w₂, p₁, p₂]
    field_simp
  have hp2pow : p₂ ^ w₂ = (1 : ℝ) := by dsimp [p₂]; simp
  rw [hp2pow, mul_one, harith] at h
  have hpow := Real.rpow_lt_rpow
    (show (0 : ℝ) ≤ p₁ ^ w₁ by positivity) h
    (show (0 : ℝ) < (j : ℝ) + 1 by positivity)
  have hnested : ((p₁ ^ w₁) ^ ((j : ℝ) + 1)) =
      p₁ ^ (w₁ * ((j : ℝ) + 1)) := by
    rw [Real.rpow_mul hp₁]
  rw [hnested] at hpow
  have hwprod : w₁ * ((j : ℝ) + 1) = (j : ℝ) := by
    dsimp [w₁]
    field_simp
  rw [hwprod] at hpow
  have hs : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by norm_num
  rw [hs, Real.rpow_natCast, Real.rpow_natCast] at hpow
  simpa [p₁] using hpow

/-- The two factors whose quotient is `R_n`. -/
noncomputable def boolAsymptoticFactor (j : ℕ) : ℝ :=
  (1 + 1 / (j : ℝ)) ^ j

lemma boolAsymptoticFactor_pos (j : ℕ) (hj : 1 ≤ j) :
    0 < boolAsymptoticFactor j := by
  unfold boolAsymptoticFactor
  have hx : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  positivity

lemma boolAsymptoticFactor_lt_succ (j : ℕ) (hj : 1 ≤ j) :
    boolAsymptoticFactor j < boolAsymptoticFactor (j + 1) := by
  exact one_add_div_pow_lt_succ j hj

/-- Algebraic form of the limiting ratio as `a_(n-2)/a_(n-1)`. -/
lemma boolAsymptoticRatio_eq_factor_div {n : ℕ} (hn : 3 ≤ n) :
    boolAsymptoticRatio n =
      boolAsymptoticFactor (n - 2) / boolAsymptoticFactor (n - 1) := by
  unfold boolAsymptoticRatio boolAsymptoticFactor
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn20 : (0 : ℝ) < (n - 2 : ℕ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn10 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hns : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hexp : 2 * n - 3 = (n - 1) + (n - 2) := by omega
  rw [hexp, pow_add]
  have harg1 : 1 + 1 / ((n - 2 : ℕ) : ℝ) =
      ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) := by
    have h1 : ((n - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn20
    have h2 : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
      ring
    rw [h2]
    field_simp
  have harg2 : 1 + 1 / ((n - 1 : ℕ) : ℝ) =
      (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn10
    have h2 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [h2]
    field_simp
  rw [harg1, harg2]
  simp only [div_pow]
  field_simp

/-- The ratio bound in `thm:boolasymp`, proved independently of the
asymptotic maximum estimates. -/
theorem boolAsymptoticRatio_lt_one {n : ℕ} (hn : 3 ≤ n) :
    boolAsymptoticRatio n < 1 := by
  rw [boolAsymptoticRatio_eq_factor_div hn]
  have hpos := boolAsymptoticFactor_pos (n - 1) (by omega)
  have hlt := boolAsymptoticFactor_lt_succ (n - 2) (by omega)
  have hns : n - 2 + 1 = n - 1 := by omega
  rw [hns] at hlt
  exact (div_lt_one hpos).2 hlt


/-- The quotient of the two leading coefficients is exactly `R_n`. -/
theorem boolCoefficient_div_eq_ratio {n : ℕ} (hn : 3 ≤ n) :
    boolSlackCoefficient n / boolMaxFCoefficient n = boolAsymptoticRatio n := by
  have hf : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
  have hexp : 2 * n - 3 = (n - 1) + (n - 2) := by omega
  unfold boolSlackCoefficient boolMaxFCoefficient boolAsymptoticRatio
  rw [hf, hexp, pow_add]
  push_cast
  have hn20 : (0 : ℝ) < (n - 2 : ℕ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn10 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hns : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfact : (0 : ℝ) < (Nat.factorial (n - 2) : ℝ) := by positivity
  field_simp
  rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  ring

lemma noB_lt_maxF {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) :
    noB q n < maxF q n := by
  have hFq : Fk q n q = -(Nat.choose (n + q - 3) (q - 1) : ℤ) := by
    rw [Fk_eq_FkS q n q (by omega) (by omega)]
    unfold FkS
    simp
  have hnoB : noB q n < Fk q n q := by
    rw [hFq]
    unfold noB
    have hn1Z : (1 : ℤ) < (n : ℤ) := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℤ) < (n : ℤ) - 1 := by linarith
    have hn1 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 < ((n : ℤ) - 1) * (n : ℤ) := mul_pos hn0 hn1
    linarith
  exact hnoB.trans_le (le_maxF_of_mem q n q (by omega) le_rfl)

/-- The limit of `Slack/maxF` follows from the two asymptotic formulas. -/
theorem tendsto_boolRatio_of_isEquivalent {n : ℕ} (hn : 3 ≤ n)
    (hS : (fun q : ℕ => (Slack q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolSlackCoefficient n * (q : ℝ) ^ (n - 1)))
    (hM : (fun q : ℕ => (maxF q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolMaxFCoefficient n * (q : ℝ) ^ (n - 1))) :
    Tendsto (fun q : ℕ => (Slack q n : ℝ) / (maxF q n : ℝ)) atTop
      (𝓝 (boolAsymptoticRatio n)) := by
  have hn20 : (0 : ℝ) < (n - 2 : ℕ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn10 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hMcoeff : 0 < boolMaxFCoefficient n := by
    unfold boolMaxFCoefficient
    positivity
  have hq : (fun q : ℕ =>
      (boolSlackCoefficient n * (q : ℝ) ^ (n - 1)) /
        (boolMaxFCoefficient n * (q : ℝ) ^ (n - 1))) =ᶠ[atTop]
      (fun _ : ℕ => boolSlackCoefficient n / boolMaxFCoefficient n) := by
    filter_upwards [eventually_ge_atTop 1] with q hq1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp
  have heq := (hS.div hM).congr_right hq
  rw [boolCoefficient_div_eq_ratio hn] at heq
  exact heq.tendsto_const

/-- Eventual failure follows from the two asymptotic formulas. -/
theorem eventually_boolFailure_of_isEquivalent {n : ℕ} (hn : 3 ≤ n)
    (hS : (fun q : ℕ => (Slack q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolSlackCoefficient n * (q : ℝ) ^ (n - 1)))
    (hM : (fun q : ℕ => (maxF q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolMaxFCoefficient n * (q : ℝ) ^ (n - 1))) :
    ∀ᶠ q : ℕ in atTop, ¬ BoolCondition q n := by
  have hlim := tendsto_boolRatio_of_isEquivalent hn hS hM
  have hlt := hlim.eventually_lt_const (boolAsymptoticRatio_lt_one hn)
  have hn20 : (0 : ℝ) < (n - 2 : ℕ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hn10 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hMcoeff : 0 < boolMaxFCoefficient n := by
    unfold boolMaxFCoefficient
    positivity
  have htarget : ∀ᶠ q : ℕ in atTop,
      0 < boolMaxFCoefficient n * (q : ℝ) ^ (n - 1) := by
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hpos := hM.eventually_pos htarget
  filter_upwards [hpos, hlt, eventually_ge_atTop 4] with q hqpos hratio hq
  have hreal : (Slack q n : ℝ) < (maxF q n : ℝ) := by
    exact (div_lt_one hqpos).mp hratio
  have hint : Slack q n < maxF q n := by exact_mod_cast hreal
  rw [BoolCondition, max_eq_left (noB_lt_maxF hq (by omega)).le]
  exact not_le_of_gt hint

/-- Precise reduction of `thm:boolasymp`: only the two displayed asymptotic
equivalences remain as hypotheses; the ratio, its limit, `R_n<1`, and the
eventual failure are proved. -/
theorem boolAsympStatement_of_isEquivalent {n : ℕ} (hn : 3 ≤ n)
    (hS : (fun q : ℕ => (Slack q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolSlackCoefficient n * (q : ℝ) ^ (n - 1)))
    (hM : (fun q : ℕ => (maxF q n : ℝ)) ~[atTop]
      (fun q : ℕ => boolMaxFCoefficient n * (q : ℝ) ^ (n - 1))) :
    BoolAsympStatement n := by
  exact ⟨hS, hM, tendsto_boolRatio_of_isEquivalent hn hS hM,
    boolAsymptoticRatio_lt_one hn,
    eventually_boolFailure_of_isEquivalent hn hS hM⟩

#print axioms Paper12Boolean.boolCoefficient_div_eq_ratio
#print axioms Paper12Boolean.tendsto_boolRatio_of_isEquivalent
#print axioms Paper12Boolean.eventually_boolFailure_of_isEquivalent
#print axioms Paper12Boolean.boolAsympStatement_of_isEquivalent
#print axioms Paper12Boolean.one_add_div_pow_lt_succ
#print axioms Paper12Boolean.boolAsymptoticRatio_eq_factor_div
#print axioms Paper12Boolean.boolAsymptoticRatio_lt_one

end Paper12Boolean
