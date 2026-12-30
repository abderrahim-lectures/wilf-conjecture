import NumericalSemigroup.Paper12Farey
import NumericalSemigroup.Paper11Strict

/-!
# Paper 18: the beta-line and Farey minima

The rational parameter is represented by a pair `(a,b)`, meaning `β = a/b`.
All finite table inputs are explicit propositions.  No finite certificate is
asserted in this module.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup.Paper18.Farey

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-- A pair representing a rational `β ∈ [0,1)`. -/
def AdmissibleBeta (a b : ℕ) : Prop := 0 < b ∧ a < b

/-- `j(r) = 1 + floor((1+a/b)r)`, computed with natural division. -/
def j (a b r : ℕ) : ℕ := 1 + ((a + b) * r) / b

/-- One summand of equation `eq:gbeta`. -/
def summand (q n a b r : ℕ) : ℤ :=
  if j a b r ≤ q then
    ((n : ℤ) * ((q : ℤ) - (j a b r : ℤ)) - (q : ℤ)) *
      (Nat.choose (n + r - 2) r : ℤ)
  else 0

/-- The exact integer value `G_{a/b}(q,n)` in equation `eq:gbeta`. -/
def G (q n a b : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 2) +
    ∑ r ∈ Finset.Icc 2 q, summand q n a b r

/-- `h` is the minimum `H(q,n)` over all rational `β ∈ [0,1)`.
Unlike a midpoint-only definition, this quantifies over every numerator and
denominator, including all Farey breakpoints. -/
def IsH (q n : ℕ) (h : ℤ) : Prop :=
  (∃ a b : ℕ, AdmissibleBeta a b ∧ G q n a b = h) ∧
    ∀ a b : ℕ, AdmissibleBeta a b → h ≤ G q n a b

/-- The global lower-bound part of `IsH`. -/
def HLowerBound (q n : ℕ) (h : ℤ) : Prop :=
  ∀ a b : ℕ, AdmissibleBeta a b → h ≤ G q n a b

lemma isH_of_evaluation {q n a b : ℕ} {h : ℤ}
    (hβ : AdmissibleBeta a b) (heval : G q n a b = h)
    (hlower : HLowerBound q n h) : IsH q n h :=
  ⟨⟨a, b, hβ, heval⟩, hlower⟩

/-- The small-depth cells occurring in `thm:nonconcfarey`. -/
def SmallDepthRange (q n : ℕ) : Prop :=
  (q = 4 ∨ q = 5 ∨ q = 6) ∧ 2 ≤ n ∧ n ≤ q - 1

/-- The shifted Phi value occurring in `thm:nonconcfarey`. -/
def shiftedPhi (q n : ℕ) : ℤ :=
  FinalConditional.Phi q n - (n : ℤ) * ((n : ℤ) - 1)

/-- Exact finite identification of `H` at the nine small-depth cells. -/
def SmallDepthMinimaCertificate : Prop :=
  ∀ q n : ℕ, SmallDepthRange q n → IsH q n (shiftedPhi q n)

/-- The Family-A profile and exact value required by `thm:nonconcfarey`.
This is separate from the lower-bound certificate: attainment is additional
mathematical content. -/
def FamilyAAttainmentCertificate : Prop :=
  ∀ q n : ℕ, SmallDepthRange q n → ∃ S : NS,
    S.q = q ∧ S.Pleft.card = n ∧
    Paper12.Support.Profile S q 1 (n - 1) ∧
    Paper12.Farey.NonConcentrated S ∧
    S.W0 - (S.rho : ℤ) = shiftedPhi q n

/-- **Paper 18 `thm:nonconcfarey`.** -/
theorem thm_nonconcfarey
    (hmin : SmallDepthMinimaCertificate)
    (hdual : Paper12.Farey.SmallQCertificate)
    (hattain : FamilyAAttainmentCertificate) :
    (∀ S : NS, SmallDepthRange S.q S.Pleft.card →
      Paper12.Farey.NonConcentrated S →
      IsH S.q S.Pleft.card (shiftedPhi S.q S.Pleft.card) ∧
        shiftedPhi S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ)) ∧
      FamilyAAttainmentCertificate := by
  refine ⟨?_, hattain⟩
  intro S hq hn
  have hlo := hdual S hq.1 hq.2.1 hq.2.2 hn
  exact ⟨hmin S.q S.Pleft.card hq, hlo⟩

/-- **Paper 18 `thm:fareypartial`.** -/
theorem thm_fareypartial (h : Paper12.Farey.GridCertificate) :
    Paper12.Farey.GridCertificate ∧ 11658 = 11501 + 157 := by
  exact ⟨h, by norm_num⟩

/-- The finite 231-cell computation, including a genuine minimum over every
rational beta and the displayed comparison with `Bq`. -/
def FareyMinimaCertificate : Prop :=
  ∀ q n : ℕ, 10 ≤ q → q ≤ 30 → 2 ≤ n → n ≤ min 12 (q + 2) →
    ∃ h : ℤ, IsH q n h ∧
      ((n ≤ q - 1 → Bq q n + 1 - (n : ℤ) * ((n : ℤ) - 1) ≤ h) ∧
       (q ≤ n → Bq q n - (n : ℤ) * ((n : ℤ) - 1) ≤ h))

/-- **Paper 18 `thm:fareyminima`.** -/
theorem thm_fareyminima (h : FareyMinimaCertificate) :
    FareyMinimaCertificate ∧
      ((Finset.Icc 10 30).sum fun q =>
        (Finset.Icc 2 (min 12 (q + 2))).card) = 231 := by
  exact ⟨h, by decide⟩

/-- Determinant-one Farey neighbours in `[0,1]`, with denominators at most q. -/
def FareyInterval (q a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ b₁ ≤ q ∧ b₂ ≤ q ∧ a₁ < b₁ ∧ a₂ ≤ b₂ ∧
    a₁ * b₂ + 1 = a₂ * b₁

/-- An entire open Farey interval on which `G = h`. -/
def OptimalInterval (q n : ℕ) (h : ℤ) (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  IsH q n h ∧ FareyInterval q a₁ b₁ a₂ b₂ ∧
    ∀ a b : ℕ, AdmissibleBeta a b →
      a₁ * b < a * b₁ → a * b₂ < a₂ * b → G q n a b = h

/-- The closed Farey interval avoids zero and every unit fraction. -/
def IntervalAvoidsSpecial (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  0 < a₁ ∧ ∀ k : ℕ, 0 < k → ¬ (a₁ * k ≤ b₁ ∧ b₂ ≤ a₂ * k)

/-- Every optimal Farey interval of this cell avoids zero and unit fractions. -/
def NonUnitOptimalCell (q n : ℕ) : Prop :=
  ∃ h : ℤ, IsH q n h ∧ ∀ a₁ b₁ a₂ b₂ : ℕ,
    OptimalInterval q n h a₁ b₁ a₂ b₂ → IntervalAvoidsSpecial a₁ b₁ a₂ b₂

/-- The first optimal interval in increasing Farey order.  This records the
older program's tie convention explicitly instead of confusing it with a
mathematical universal or existential property. -/
def FirstOptimalInterval (q n : ℕ) (h : ℤ) (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  OptimalInterval q n h a₁ b₁ a₂ b₂ ∧ ∀ c₁ d₁ c₂ d₂ : ℕ,
    OptimalInterval q n h c₁ d₁ c₂ d₂ → a₁ * d₁ ≤ c₁ * b₁

/-- The cell has at least one special-free optimal Farey interval. -/
def HasNonUnitOptimalInterval (q n : ℕ) : Prop :=
  ∃ h a₁ b₁ a₂ b₂ : ℕ, OptimalInterval q n h a₁ b₁ a₂ b₂ ∧
    IntervalAvoidsSpecial a₁ b₁ a₂ b₂

/-- The first minimizing interval is special-free. -/
def FirstNonUnitOptimalCell (q n : ℕ) : Prop :=
  ∃ h a₁ b₁ a₂ b₂ : ℕ, FirstOptimalInterval q n h a₁ b₁ a₂ b₂ ∧
    IntervalAvoidsSpecial a₁ b₁ a₂ b₂

/-- Cells selected by an interval predicate in an extended depth range. -/
noncomputable def optimalCells (pred : ℕ → ℕ → Prop) (q₀ q₁ : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc q₀ q₁) ×ˢ (Finset.Icc 2 12)).filter
    (fun qn => pred qn.1 qn.2)

/-- The 1551-cell extended computation, the three printed first-minimizer
counts, and the corrected tie-aware counts.  The two notions differ at
`(31,3)` and `(87,3)`. -/
def FareyExtendedCertificate : Prop :=
  (∀ q n : ℕ, 10 ≤ q → q ≤ 150 → 2 ≤ n → n ≤ 12 → ∃ h : ℤ, IsH q n h) ∧
    (optimalCells FirstNonUnitOptimalCell 31 60).card = 192 ∧
    (optimalCells FirstNonUnitOptimalCell 61 100).card = 312 ∧
    (optimalCells FirstNonUnitOptimalCell 101 150).card = 446 ∧
    (optimalCells HasNonUnitOptimalInterval 31 60).card = 193 ∧
    (optimalCells HasNonUnitOptimalInterval 61 100).card = 313 ∧
    (optimalCells HasNonUnitOptimalInterval 101 150).card = 446 ∧
    (optimalCells NonUnitOptimalCell 31 60).card = 137 ∧
    (optimalCells NonUnitOptimalCell 61 100).card = 284 ∧
    (optimalCells NonUnitOptimalCell 101 150).card = 437

/-- The exact two ties overlooked by a first-minimizer-only table. -/
def FareyTieErratumCertificate : Prop :=
  (∃ h : ℤ, OptimalInterval 31 3 h 1 15 2 29 ∧
    OptimalInterval 31 3 h 2 19 3 28 ∧
    ¬ IntervalAvoidsSpecial 1 15 2 29 ∧ IntervalAvoidsSpecial 2 19 3 28) ∧
  (∃ h : ℤ, OptimalInterval 87 3 h 1 21 4 83 ∧
    OptimalInterval 87 3 h 2 33 5 82 ∧
    ¬ IntervalAvoidsSpecial 1 21 4 83 ∧ IntervalAvoidsSpecial 2 33 5 82)

/-- **Paper 18 `thm:fareyextended`.** -/
theorem thm_fareyextended (h : FareyExtendedCertificate) :
    FareyExtendedCertificate ∧
      ((Finset.Icc 10 150).sum fun q => (Finset.Icc 2 12).card) = 1551 := by
  exact ⟨h, by decide⟩

/-- **Erratum to the tie-ambiguous reading of `thm:fareyextended`.** -/
theorem thm_fareyextended_tie_erratum (h : FareyTieErratumCertificate) :
    FareyTieErratumCertificate := h

/-- The exact eleven-cell classification and the two displayed optimal intervals. -/
def FareyCellsCertificate : Prop :=
  (∀ q n : ℕ, 10 ≤ q → q ≤ 30 → 2 ≤ n → n ≤ min 12 (q + 2) →
    (NonUnitOptimalCell q n ↔
      ((q = 22 ∧ (n = 3 ∨ n = 4 ∨ n = 5)) ∨ (q = 28 ∧ 3 ≤ n ∧ n ≤ 10)))) ∧
  ((∀ n : ℕ, n = 3 ∨ n = 4 ∨ n = 5 → ∃ h : ℤ,
      OptimalInterval 22 n h 2 13 3 19) ∧
   (∀ n : ℕ, 3 ≤ n → n ≤ 10 → ∃ h : ℤ,
      OptimalInterval 28 n h 2 17 3 25))

/-- **Paper 18 `prop:fareycells`.** -/
theorem prop_fareycells (h : FareyCellsCertificate) : FareyCellsCertificate := h

/-- **Paper 18 `prop:betaequal`.** -/
theorem prop_betaequal
    (h28 : HLowerBound 28 10 (-136680908))
    (h22 : HLowerBound 22 3 (-270)) :
    IsH 28 10 (-136680908) ∧ IsH 22 3 (-270) := by
  apply And.intro
  · apply isH_of_evaluation (a := 101) (b := 850) (by norm_num [AdmissibleBeta])
    · norm_num [G, summand, j, Finset.sum_Icc_succ_top, Nat.choose]
    · exact h28
  · apply isH_of_evaluation (a := 5) (b := 32) (by norm_num [AdmissibleBeta])
    · norm_num [G, summand, j, Finset.sum_Icc_succ_top, Nat.choose]
    · exact h22

/-- **Paper 18 `rem:equalitycorrection`, strict-range part.** -/
theorem rem_equalitycorrection_strict (S : NS)
    (hq : 7 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hnq : S.Pleft.card ≤ S.q - 1)
    (hW : S.W0 = Bq S.q S.Pleft.card) :
    (S.rho : ℤ) ≤ (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - 1 ∧
      (Paper11.strictDelta S = 1 →
        (S.rho : ℤ) = (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - 1) := by
  have h := Paper11.cor_equality S hq hn hnq hW
  refine ⟨h.2.2.2.1, ?_⟩
  intro hd
  have heq := h.2.1
  omega

/-- The explicit depth-four counterexample to extending the equality conclusion
outside the strict range. -/
theorem rem_equalitycorrection_witness :
    ∃ S : NS, S.q = 4 ∧ S.Pleft.card = 2 ∧ S.rho = 0 ∧
      GeneralProfileBands.Lp S = 1 ∧ S.L.card = 6 ∧ S.dq = 3 ∧
      S.W0 = Bq 4 2 ∧ (S.rho : ℤ) ≠
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - 1 := by
  let S := Paper12.Support.Witnesses.farey_q4n2.data.NS
  have hp := Paper12.Support.Witnesses.farey_q4n2.profile_and_n
  have hp3 : S.p 3 = 0 := hp.1.2.2.2 3 (by norm_num) (by norm_num)
  have hLp : GeneralProfileBands.Lp S = 1 := by
    unfold GeneralProfileBands.Lp
    rw [Paper12.Support.Witnesses.farey_q4n2.q]
    norm_num [Finset.sum_Icc_succ_top]
    rw [hp.1.2.2.1, hp3]
  refine ⟨S, Paper12.Support.Witnesses.farey_q4n2.q, hp.2,
    Paper12.Support.Witnesses.farey_q4n2.rho, hLp,
    Paper12.Support.Witnesses.farey_q4n2.L_card,
    Paper12.Support.Witnesses.farey_q4n2.dq, ?_, ?_⟩
  · rw [Paper12.Support.Witnesses.farey_q4n2.W0,
      Paper12.Farey.Bq4_two]
  · rw [Paper12.Support.Witnesses.farey_q4n2.rho, hp.2, hLp]
    norm_num

end NumericalSemigroup.Paper18.Farey

#print axioms NumericalSemigroup.Paper18.Farey.thm_nonconcfarey
#print axioms NumericalSemigroup.Paper18.Farey.thm_fareypartial
#print axioms NumericalSemigroup.Paper18.Farey.thm_fareyminima
#print axioms NumericalSemigroup.Paper18.Farey.thm_fareyextended
#print axioms NumericalSemigroup.Paper18.Farey.thm_fareyextended_tie_erratum
#print axioms NumericalSemigroup.Paper18.Farey.prop_fareycells
#print axioms NumericalSemigroup.Paper18.Farey.prop_betaequal
#print axioms NumericalSemigroup.Paper18.Farey.rem_equalitycorrection_strict
#print axioms NumericalSemigroup.Paper18.Farey.rem_equalitycorrection_witness
