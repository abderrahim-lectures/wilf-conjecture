-- Adapted from the Ultramath swarm member m2 (smY9xs9ve) algebra/partner development.
import NumericalSemigroup.Paper20Recalled

/-!
# Paper 21 v14: algebraic core

This development uses the existing `NS` API and the proved Paper 9/13/20
lemmas. In particular, no recalled proposition is used for the deficit,
self-pair, involution, or arithmetic estimates below.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21M2

noncomputable section

/-! ## Carry-charging arithmetic -/

/-- The charge coefficient `r(s-r)/(r+1)`. -/
def carryCoefficient (s r : ℕ) : ℚ :=
  (r : ℚ) * ((s : ℚ) - (r : ℚ)) / ((r : ℚ) + 1)

/-- `M(s)`, with the empty range assigned the harmless value zero. -/
def carryM (s : ℕ) : ℚ :=
  (List.range s).foldr
    (fun r z => if 1 ≤ r then max (carryCoefficient s r) z else z) 0

lemma carryM_four : carryM 4 = 3 / 2 := by
  norm_num [carryM, carryCoefficient, List.range, List.range.loop]

lemma carryM_five : carryM 5 = 2 := by
  norm_num [carryM, carryCoefficient, List.range, List.range.loop]

/-- The nine thresholds printed in `cor:carrysmall`, at `n = 5, …, 13`. -/
lemma carrysmall_thresholds :
    ⌈carryM (5 - 1)⌉ = 2 ∧ ⌈carryM (6 - 1)⌉ = 2 ∧
    ⌈carryM (7 - 1)⌉ = 3 ∧ ⌈carryM (8 - 1)⌉ = 4 ∧
    ⌈carryM (9 - 1)⌉ = 4 ∧ ⌈carryM (10 - 1)⌉ = 5 ∧
    ⌈carryM (11 - 1)⌉ = 6 ∧ ⌈carryM (12 - 1)⌉ = 6 ∧
    ⌈carryM (13 - 1)⌉ = 7 := by
  norm_num [carryM, carryCoefficient, List.range, List.range.loop] <;> decide

/-! ## Deficit identity, self-pair, and involution -/

/-- The signed carry in `(eq:defeq)`. -/
def deficitEta (S : NS) (u v r eps : ℕ) : ℤ :=
  (eps : ℤ) + (Paper9.deltaBit S r : ℤ) -
    (Paper9.deltaBit S u : ℤ) - (Paper9.deltaBit S v : ℤ)

/-- **Lemma `lem:deficitidentity`.** The carry lies in `{-1,0,1}` and every
Apéry decomposition has source-deficit sum at least `q-1`. -/
theorem lem_deficitidentity (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : Paper9.aperyW S u + Paper9.aperyW S v = Paper9.aperyW S r) :
    let eps : ℕ := if S.mult ≤ u + v then 1 else 0
    (deficitEta S u v r eps = -1 ∨ deficitEta S u v r eps = 0 ∨
      deficitEta S u v r eps = 1) ∧
      S.q - 1 ≤ Paper9.deficit S u + Paper9.deficit S v := by
  dsimp only
  have h := Paper9.lem_deficit S hu1 hum hv1 hvm hr1 hrm hsum
  dsimp only at h
  have hmain := h.2.1.1
  have hrange := h.2.1.2
  have hbound := Paper13.lem_pairsumbound S hu1 hum hv1 hvm hr1 hrm hsum
  refine ⟨?_, hbound⟩
  unfold deficitEta
  rcases hrange with hlow | hmid | hhigh
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- **Lemma `lem:selfpair`.** This is a direct specialization of the proved
Paper 13 residue lemma, with the same truncated-natural subtraction as v14. -/
theorem lem_selfpair (S : NS) {i A : ℕ}
    (hi1 : 1 ≤ i) (him : i < S.mult) (hA : 1 ≤ A)
    (hdi : Paper9.deficit S i = S.q - A)
    (h2i : 2 * i % S.mult ≠ 0) :
    S.q - (2 * A + 2) ≤ Paper9.deficit S (2 * i % S.mult) :=
  Paper13.lem_selfpair S hi1 him hA hdi h2i

/-- **Lemma `lem:involution`.** The target set is exactly the existing
`selfPairCount`: decomposable targets having a witness through `u`. -/
theorem lem_involution (S : NS) {u : ℕ}
    (hu1 : 1 ≤ u) (hm : S.mult = 2 * u) :
    Paper13.selfPairCount S u ≤ S.mult / 2 - 1 :=
  Paper13.lem_cycle S hu1 hm

/-- Even-multiplicity form of `lem:involution`, using `u = m/2`. -/
theorem lem_involution_even (S : NS) (hm : 2 ∣ S.mult) (hm4 : 4 ≤ S.mult) :
    Paper13.selfPairCount S (S.mult / 2) ≤ S.mult / 2 - 1 := by
  apply lem_involution S (u := S.mult / 2)
  · omega
  · omega

/-! ## Pure arithmetic in the partner bound -/

/-- The cross-pair contribution attached to `A_u`. -/
def crossCharge (sigma A : ℕ) : ℕ :=
  if A = 1 then sigma else sigma / (A - 1)

/-- **The `k = 2` part of `lem:casebound`.** The finite loop through `600`
in the printed proof is unnecessary: for `A₁ ≥ 6`, both quotients are at
most three. -/
lemma casebound_k2 (A₁ A₂ R : ℕ)
    (hA₁ : 1 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) (hdom : A₂ ≤ 2 * A₁ + 2)
    (hR : R ≤ A₁ + A₂ - 1) :
    3 + crossCharge R A₁ + crossCharge R A₂ ≤ 11 := by
  by_cases hsmall : A₁ < 6
  · have hcases : A₁ = 1 ∨ A₁ = 2 ∨ A₁ = 3 ∨ A₁ = 4 ∨ A₁ = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
  · have hA6 : 6 ≤ A₁ := by omega
    have hR' : R ≤ 3 * A₁ + 1 := by omega
    have hfirst : crossCharge R A₁ ≤ 3 := by
      rw [crossCharge, if_neg (by omega)]
      apply (Nat.div_le_iff_le_mul (by omega : 0 < A₁ - 1)).2
      omega
    have hsecond : crossCharge R A₂ ≤ 3 := by
      rw [crossCharge, if_neg (by omega)]
      apply (Nat.div_le_iff_le_mul (by omega : 0 < A₂ - 1)).2
      omega
    omega

/-- **The `k = 2` part of `lem:extension`.** For `A₁ ≥ 4`, both
quotients are at most five; the remaining cases are finite. -/
lemma extension_k2 (A₁ A₂ R : ℕ)
    (hA₁ : 1 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) (hdom : A₂ ≤ 2 * A₁ + 2)
    (hR : R ≤ 1 + A₁ + A₂) :
    3 + crossCharge R A₁ + crossCharge R A₂ ≤ 13 := by
  by_cases hsmall : A₁ < 4
  · have hcases : A₁ = 1 ∨ A₁ = 2 ∨ A₁ = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
    · interval_cases A₂ <;> norm_num [crossCharge] at * <;> omega
  · have hA4 : 4 ≤ A₁ := by omega
    have hR' : R ≤ 3 * A₁ + 3 := by omega
    have hfirst : crossCharge R A₁ ≤ 5 := by
      rw [crossCharge, if_neg (by omega)]
      apply (Nat.div_le_iff_le_mul (by omega : 0 < A₁ - 1)).2
      omega
    have hsecond : crossCharge R A₂ ≤ 5 := by
      rw [crossCharge, if_neg (by omega)]
      apply (Nat.div_le_iff_le_mul (by omega : 0 < A₂ - 1)).2
      omega
    omega

/-- Sharp formal example at the next layer in `cor:domcor`. -/
lemma domcor_formal_sharpness :
    3 + crossCharge 6 2 + crossCharge 6 2 = 15 := by
  norm_num [crossCharge]

end

end Paper21M2
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21M2

noncomputable section

/-- The `k = 3` arithmetic branch of `lem:casebound`.  The hypothesis
`q+1+R ≤ A₁+A₂+A₃` is the paper's lower bound on `S₀`, without truncated
subtraction. -/
lemma casebound_k3 (q A₁ A₂ A₃ R : ℕ) (hq : 41 ≤ q)
    (hA₁ : 1 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) (hA₂₃ : A₂ ≤ A₃)
    (hA₃ : 2 * A₃ ≤ q + 1) (hdom : A₂ ≤ 2 * A₁ + 2)
    (hlower : q + 1 + R ≤ A₁ + A₂ + A₃) :
    6 + crossCharge R A₁ + crossCharge R A₂ + crossCharge R A₃ ≤ 12 := by
  by_cases hone : A₁ = 1
  · subst A₁
    omega
  · let t := A₁ - 1
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hAt : A₁ = t + 1 := by dsimp [t]; omega
    have hR : R ≤ 3 * t - 1 := by omega
    have hc : ∀ A : ℕ, A₁ ≤ A → crossCharge R A ≤ 2 := by
      intro A hA
      rw [crossCharge, if_neg (by omega)]
      apply (Nat.div_le_iff_le_mul (by omega : 0 < A - 1)).2
      omega
    have h1 := hc A₁ le_rfl
    have h2 := hc A₂ hA₁₂
    have h3 := hc A₃ (hA₁₂.trans hA₂₃)
    omega

/-- The `k = 4` arithmetic branch of `lem:casebound`. -/
lemma casebound_k4 (q A₁ A₂ A₃ A₄ R : ℕ) (hq : 41 ≤ q)
    (hA₁₂ : A₁ ≤ A₂) (hA₂₃ : A₂ ≤ A₃) (hA₃₄ : A₃ ≤ A₄)
    (hA₁up : 2 * A₁ ≤ q + 1) (hA₂up : 2 * A₂ ≤ q + 1)
    (hA₃up : 2 * A₃ ≤ q + 1) (hA₄up : 2 * A₄ ≤ q + 1)
    (hlower : 2 * q + 1 + R ≤ A₁ + A₂ + A₃ + A₄) :
    10 + crossCharge R A₁ + crossCharge R A₂ + crossCharge R A₃ +
      crossCharge R A₄ ≤ 12 := by
  have hR : R ≤ 1 := by omega
  have hA₁ : 20 ≤ A₁ := by omega
  have hz : ∀ A : ℕ, A₁ ≤ A → crossCharge R A = 0 := by
    intro A hA
    rw [crossCharge, if_neg (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hz A₁ le_rfl, hz A₂ hA₁₂, hz A₃ (hA₁₂.trans hA₂₃),
    hz A₄ ((hA₁₂.trans hA₂₃).trans hA₃₄)]
  omega

/-- The `k = 3` arithmetic branch of `lem:extension`. -/
lemma extension_k3 (q A₁ A₂ A₃ R : ℕ) (hq : 41 ≤ q)
    (hA₁ : 1 ≤ A₁) (hA₁₂ : A₁ ≤ A₂) (hA₂₃ : A₂ ≤ A₃)
    (hA₃ : 2 * A₃ ≤ q + 1) (hdom : A₂ ≤ 2 * A₁ + 2)
    (hlower : q - 1 + R ≤ A₁ + A₂ + A₃) :
    6 + crossCharge R A₁ + crossCharge R A₂ + crossCharge R A₃ ≤ 13 := by
  by_cases hone : A₁ = 1
  · subst A₁
    omega
  · let t := A₁ - 1
    have ht : 1 ≤ t := by dsimp [t]; omega
    have hAt : A₁ = t + 1 := by dsimp [t]; omega
    have hR : R ≤ 3 * t - 1 := by omega
    have hc : ∀ A : ℕ, A₁ ≤ A → crossCharge R A ≤ 2 := by
      intro A hA
      rw [crossCharge, if_neg (by omega)]
      apply (Nat.div_le_iff_le_mul (by omega : 0 < A - 1)).2
      omega
    have h1 := hc A₁ le_rfl
    have h2 := hc A₂ hA₁₂
    have h3 := hc A₃ (hA₁₂.trans hA₂₃)
    omega

/-- The `k = 4` arithmetic branch of `lem:extension`. -/
lemma extension_k4 (q A₁ A₂ A₃ A₄ R : ℕ) (hq : 41 ≤ q)
    (hA₁₂ : A₁ ≤ A₂) (hA₂₃ : A₂ ≤ A₃) (hA₃₄ : A₃ ≤ A₄)
    (hA₁up : 2 * A₁ ≤ q + 1) (hA₂up : 2 * A₂ ≤ q + 1)
    (hA₃up : 2 * A₃ ≤ q + 1) (hA₄up : 2 * A₄ ≤ q + 1)
    (hlower : 2 * q - 1 + R ≤ A₁ + A₂ + A₃ + A₄) :
    10 + crossCharge R A₁ + crossCharge R A₂ + crossCharge R A₃ +
      crossCharge R A₄ ≤ 13 := by
  have hR : R ≤ 3 := by omega
  have hA₁ : 18 ≤ A₁ := by omega
  have hz : ∀ A : ℕ, A₁ ≤ A → crossCharge R A = 0 := by
    intro A hA
    rw [crossCharge, if_neg (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hz A₁ le_rfl, hz A₂ hA₁₂, hz A₃ (hA₁₂.trans hA₂₃),
    hz A₄ ((hA₁₂.trans hA₂₃).trans hA₃₄)]
  omega

/-- Eliahou's recalled embedding-dimension theorem turns a decomposable-target
bound `D ≤ 13` and `m ≥ 20` into Wilf nonnegativity. -/
theorem W_nonneg_of_D_le_thirteen (hE : Paper31.RecEliahou) (S : NS)
    (hm : 20 ≤ S.mult) (hD : Paper20.D S ≤ 13) : 0 ≤ S.W := by
  by_contra hW
  have hlt : S.W < 0 := lt_of_not_ge hW
  have he : 3 * S.embeddingDim < S.mult := by
    by_contra hnot
    have hnonneg : 0 ≤ S.W := hE S (by omega)
    omega
  have hDeq : Paper20.D S = S.mult - S.embeddingDim := Paper20.D_eq_mult_sub_e S
  omega

/-- Strict form of the charging maximum used in `cor:carrynecessary`. -/
lemma carryM_lt (s : ℕ) (hs : 0 < s) : carryM s < (s : ℚ) := by
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hc : ∀ r : ℕ, 1 ≤ r → carryCoefficient s r < (s : ℚ) := by
    intro r hr
    have hrQ : (1 : ℚ) ≤ r := by exact_mod_cast hr
    unfold carryCoefficient
    apply (div_lt_iff₀ (by linarith : (0 : ℚ) < (r : ℚ) + 1)).2
    nlinarith [sq_nonneg (r : ℚ)]
  unfold carryM
  generalize List.range s = l
  induction l with
  | nil => simpa using hsQ
  | cons a l ih =>
      simp only [List.foldr_cons]
      split_ifs with ha
      · exact max_lt (hc a ha) ih
      · exact ih

end
end Paper21M2
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21M2

noncomputable section

/-- The two elementary source-pair estimates from `lem:sourcepair`, already
established for the actual semigroup deficit partition in Paper 20. -/
theorem lem_sourcepair_bound (S : NS) (hq : 2 ≤ S.q) :
    Paper20.D S ≤ Paper20.B3lam S.q (Paper20.lam S) S.mult :=
  Paper20.D_le_B3lam S hq

/-- Integer objective minimized in the second half of `lem:sourcepair`.
On the stated domain `h+1 ≤ m`, its second minimum argument is exactly the
integer cast of `Ppos + (m-1-h)`. -/
def sourcePairObjective (q Delta h Pany Ppos m : ℕ) : ℤ :=
  (m : ℤ) * (Delta : ℤ) -
    min (Pany : ℤ) ((Ppos : ℤ) + (m : ℤ) - 1 - (h : ℤ)) *
      ((q : ℤ) + (Delta : ℤ))

/-- The printed crossover/multiplicity lower-bound expression. -/
def sourcePairMinimizer (h Pany Ppos : ℕ) : ℕ :=
  max 20 (h + 1 + Pany - Ppos)

/-- **Minimizer in `lem:sourcepair`.**  The minimum over all integers
`m ≥ max(20,h+1)` is attained at `sourcePairMinimizer`. -/
theorem lem_sourcepair_minimizer (q Delta h Pany Ppos m : ℕ)
    (hP : Ppos ≤ Pany) (hm : max 20 (h + 1) ≤ m) :
    sourcePairObjective q Delta h Pany Ppos
        (sourcePairMinimizer h Pany Ppos) ≤
      sourcePairObjective q Delta h Pany Ppos m := by
  let T := h + 1 + Pany - Ppos
  let m₀ := sourcePairMinimizer h Pany Ppos
  change sourcePairObjective q Delta h Pany Ppos m₀ ≤
    sourcePairObjective q Delta h Pany Ppos m
  have hm₀ : m₀ = max 20 T := rfl
  have hTm₀ : T ≤ m₀ := by rw [hm₀]; exact le_max_right _ _
  have h20m₀ : 20 ≤ m₀ := by rw [hm₀]; exact le_max_left _ _
  have hhm₀ : h + 1 ≤ m₀ := by
    rw [hm₀]
    apply le_trans (b := T)
    · dsimp [T]; omega
    · exact le_max_right _ _
  have hTm₀Z : (T : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hTm₀
  have hPcast : (Ppos : ℤ) ≤ (Pany : ℤ) := by exact_mod_cast hP
  have hTexpr : (T : ℤ) = (h : ℤ) + 1 + (Pany : ℤ) - (Ppos : ℤ) := by
    dsimp [T]
    rw [Nat.cast_sub (by omega : Ppos ≤ h + 1 + Pany)]
    push_cast
    ring
  have hmin₀_any : min (Pany : ℤ) ((Ppos : ℤ) + (m₀ : ℤ) - 1 - (h : ℤ)) =
      (Pany : ℤ) := by
    apply min_eq_left
    omega
  have hmin₀ : min (Pany : ℤ) ((Ppos : ℤ) + (m₀ : ℤ) - 1 - (h : ℤ)) =
      if m₀ ≤ T then (Ppos : ℤ) + (m₀ : ℤ) - 1 - (h : ℤ) else (Pany : ℤ) := by
    split_ifs with h
    · apply min_eq_right
      have hm₀nat : m₀ ≤ T := h
      omega
    · apply min_eq_left
      have hTle : T ≤ m₀ := by omega
      omega
  by_cases hle : m ≤ m₀
  · by_cases hT : 20 < T
    · have hm₀T : m₀ = T := by rw [hm₀, max_eq_right (by omega)]
      have hmT : m ≤ T := by omega
      have hminm : min (Pany : ℤ) ((Ppos : ℤ) + (m : ℤ) - 1 - (h : ℤ)) =
          (Ppos : ℤ) + (m : ℤ) - 1 - (h : ℤ) := by
        apply min_eq_right
        have hmh : h + 1 ≤ m := by omega
        omega
      rw [sourcePairObjective, sourcePairObjective, hmin₀, if_pos (by omega),
        hminm, hm₀T]
      have hq : (0 : ℤ) ≤ q := by positivity
      have hmTZ : (m : ℤ) ≤ (T : ℤ) := by exact_mod_cast hmT
      nlinarith
    · have hT20 : T ≤ 20 := by omega
      have hm₀20 : m₀ = 20 := by rw [hm₀, max_eq_left hT20]
      have hm20 : m = 20 := by omega
      rw [hm₀20, hm20]
  · have hm₀m : m₀ ≤ m := by omega
    have hTm : T ≤ m := hTm₀.trans hm₀m
    have hminm : min (Pany : ℤ) ((Ppos : ℤ) + (m : ℤ) - 1 - (h : ℤ)) =
        (Pany : ℤ) := by
      apply min_eq_left
      have hmh : h + 1 ≤ m := by omega
      have hTmZ : (T : ℤ) ≤ (m : ℤ) := by exact_mod_cast hTm
      omega
    rw [sourcePairObjective, sourcePairObjective, hmin₀_any, hminm]
    have hDelta : (0 : ℤ) ≤ Delta := by positivity
    have hm₀mZ : (m₀ : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm₀m
    nlinarith

end
end Paper21M2
end NumericalSemigroup
