import NumericalSemigroup.Paper15SharpCap
import NumericalSemigroup.Paper15Recalled
import NumericalSemigroup.Paper14Core

/-!
# Paper 18: divisor screening, sharp capacity, and the residual correction

The Kneser input is kept as the explicit proposition `Paper15.RecKneserScreen`:
no new axiom is introduced.  The sharp-capacity statement is proved from the
existing interval argument in `Paper15SharpCap`.  The finite row-count claim is
an ordinary `Prop` certificate; `verify_certificates.py` checks the supplied
lists with standalone exact integer arithmetic.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper18

noncomputable section

/-- **Corollary `cor:kneserscreen`.**  If every admissible divisor violates
the displayed lower bound, no numerical semigroup has the proposed depth,
multiplicity, remainder, and level counts.  The universal Kneser implication
is an explicit hypothesis, as required for this recalled result. -/
theorem cor_kneserscreen (hrec : Paper15.RecKneserScreen)
    (q m rho k : ℕ) (a : Fin k → ℕ) (alpha : ℕ → ℕ)
    (hq : 4 ≤ q) (hk : 1 ≤ k) (ha : ∀ t, 1 ≤ a t)
    (hr : (∑ t : Fin k, a t) + k - 1 ≤ q - 1)
    (hineq : ∀ d : ℕ, d ∣ m → d < m → ¬ (m / d) ∣ (m - 1 - rho) →
      (1 + ∑ j ∈ Finset.Icc 1 ((∑ t : Fin k, a t) + k - 1), alpha j) <
        d * ((∑ t : Fin k,
          ((1 + ∑ j ∈ Finset.Icc 1 (a t), alpha j) + d - 1) / d) - (k - 1))) :
    ¬ ∃ S : NS, S.q = q ∧ S.mult = m ∧ S.rho = rho ∧
      ∀ j, j ≤ (∑ t : Fin k, a t) + k - 1 → S.alpha j = alpha j :=
  Paper15.lem_kneserscreen hrec q m rho k a alpha hq hk ha hr hineq

namespace SharpCapacity

open Paper15.SharpCap

/-- All multisets of `r` levels in `{1, ..., q-1}`, without the optional
level-window filter.  This is the indexing set in the printed `r ∈ [2,q]`
form of the sharp-capacity proposition. -/
noncomputable def levelMultisets (S : NS) (r : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact ((Finset.Icc 1 (S.q - 1)).sym r).image
    (fun s : Sym ℕ r => s.toMultiset)

lemma levelWindow_subset_levelMultisets (S : NS) (j r : ℕ) :
    Paper9.levelWindow S j r ⊆ levelMultisets S r := by
  classical
  intro lambda hlambda
  unfold Paper9.levelWindow at hlambda
  unfold levelMultisets
  exact (Finset.mem_filter.mp hlambda).1

/-- The exact wide capacity sum printed in Paper 18: representation lengths
range over `2 ≤ r ≤ q`, and the interval cardinality itself removes types
outside the level window. -/
noncomputable def paperBound (S : NS) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 S.q, ∑ lambda ∈ levelMultisets S r,
    Paper15.SharpCap.sharpWeight S j lambda

/-- The already-proved `r ≤ j` bound implies the printed `r ≤ q` bound. -/
lemma sharpCapacityBound_le_paperBound (S : NS) {j : ℕ} (hjq : j ≤ S.q) :
    Paper15.SharpCap.sharpCapacityBound S j ≤ paperBound S j := by
  classical
  unfold Paper15.SharpCap.sharpCapacityBound paperBound
  calc
    (∑ r ∈ Finset.Icc 2 j, ∑ lambda ∈ Paper9.levelWindow S j r,
        Paper15.SharpCap.sharpWeight S j lambda) ≤
      ∑ r ∈ Finset.Icc 2 j, ∑ lambda ∈ levelMultisets S r,
        Paper15.SharpCap.sharpWeight S j lambda := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.sum_le_sum_of_subset (levelWindow_subset_levelMultisets S j r)
    _ ≤ ∑ r ∈ Finset.Icc 2 S.q, ∑ lambda ∈ levelMultisets S r,
        Paper15.SharpCap.sharpWeight S j lambda :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hjq)

/-- **Lemma `prop:sharpcapacity`.**  For `2 ≤ j ≤ q`, the decomposable count
`η_j` is at most the sum over all level multisets of lengths `2,...,q` of the
minimum of symmetric-power capacity and the exact integer interval length. -/
theorem prop_sharpcapacity (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    Paper9.eta S j ≤ paperBound S j :=
  (Paper15.SharpCap.prop_sharpcap S hq hj2 hjq).trans
    (sharpCapacityBound_le_paperBound S hjq)

/-- Interior-level form `η_j = α_j - p_j`, for `2 ≤ j ≤ q-1`. -/
theorem prop_sharpcapacity_interior (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) :
    S.alpha j - S.p j ≤ paperBound S j := by
  have h := prop_sharpcapacity S hq hj2 (by omega)
  unfold Paper9.eta at h
  rw [ite_eq_right (by omega : j ≠ S.q)] at h
  exact h

/-- Top-level form `η_q = α_q`. -/
theorem prop_sharpcapacity_top (S : NS) (hq : 2 ≤ S.q) :
    S.alpha S.q ≤ paperBound S S.q := by
  have h := prop_sharpcapacity S hq (by omega) (le_refl S.q)
  unfold Paper9.eta at h
  rw [ite_eq_left rfl] at h
  exact h

end SharpCapacity

/-! ## Type-I arithmetic behind the depth-four correction -/

/-- In type I (`W = -1`) at depth four, the Wilf decomposition gives the
printed formula `W₀ = -1 - p₄(|L|-4)`. -/
lemma typeI_W0 (S : NS) (hq : S.q = 4) (hW : S.W = -1) :
    S.W0 = -1 - (S.p 4 : ℤ) * ((S.L.card : ℤ) - 4) := by
  have h := S.wilf_eq_pq_add_W0
  rw [hq, hW] at h
  norm_num only [Nat.cast_ofNat] at h ⊢
  linarith

/-- The exact necessary inequality used to repair the residual screen:
`p₄(|L|-4) ≤ C(n,3)-1`. -/
theorem typeI_pq_mul_le_choose_sub_one (S : NS)
    (hq : S.q = 4) (hW : S.W = -1) :
    (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) ≤
      ((S.Pleft.card.choose 3 : ℕ) : ℤ) - 1 := by
  have hb := Paper14.thm_q4all S hq
  rw [Paper14.nLeft_eq_Pleft_card, typeI_W0 S hq hW] at hb
  rw [hq]
  norm_num only [Nat.cast_ofNat] at hb ⊢
  linarith

/-- At `n = 8` the previous inequality is precisely `p₄(|L|-4) ≤ 55`. -/
theorem typeI_q4_n8_pq_mul_le_55 (S : NS)
    (hq : S.q = 4) (hW : S.W = -1) (hn : S.Pleft.card = 8) :
    (S.p 4 : ℤ) * ((S.L.card : ℤ) - 4) ≤ 55 := by
  have h := typeI_pq_mul_le_choose_sub_one S hq hW
  rw [hq, hn] at h
  norm_num [Nat.choose] at h
  exact h

/-- The two exceptional row types both give `W₀ = -57`. -/
lemma typeI_W0_eq_neg_57_of_two_thirtytwo (S : NS)
    (hq : S.q = 4) (hW : S.W = -1)
    (hp : S.p 4 = 2) (hL : S.L.card = 32) : S.W0 = -57 := by
  rw [typeI_W0 S hq hW, hp, hL]
  norm_num

lemma typeI_W0_eq_neg_57_of_four_eighteen (S : NS)
    (hq : S.q = 4) (hW : S.W = -1)
    (hp : S.p 4 = 4) (hL : S.L.card = 18) : S.W0 = -57 := by
  rw [typeI_W0 S hq hW, hp, hL]
  norm_num

/-! ## Explicit finite certificate for `prop:correction` -/

/-- The three fields needed to test a residual type-I row. -/
structure DepthFourRow where
  n : ℕ
  p4 : ℕ
  L : ℕ
  deriving DecidableEq, Repr

namespace DepthFourRow

/-- Type-I value attached to the row. -/
def w0 (r : DepthFourRow) : ℤ :=
  -1 - (r.p4 : ℤ) * ((r.L : ℤ) - 4)

/-- The row violates the proved bound `W₀ ≥ -C(n,3)`. -/
def violates (r : DepthFourRow) : Prop :=
  r.w0 < -((r.n.choose 3 : ℕ) : ℤ)

/-- The 3,670 exceptional rows of type `(p₄,|L|) = (2,32)`. -/
def categoryA (r : DepthFourRow) : Prop := r.p4 = 2 ∧ r.L = 32

/-- The 202 exceptional rows of type `(p₄,|L|) = (4,18)`. -/
def categoryB (r : DepthFourRow) : Prop := r.p4 = 4 ∧ r.L = 18

/-- Semigroup-to-row translation at depth four. -/
def ofNS (S : NS) : DepthFourRow := ⟨S.Pleft.card, S.p 4, S.L.card⟩

lemma w0_ofNS (S : NS) (hq : S.q = 4) (hW : S.W = -1) :
    (ofNS S).w0 = S.W0 := by
  exact (typeI_W0 S hq hW).symm

/-- No actual type-I depth-four semigroup can translate to a violating row. -/
theorem not_violates_ofNS (S : NS) (hq : S.q = 4) (hW : S.W = -1) :
    ¬ violates (ofNS S) := by
  intro hv
  have hb := Paper14.thm_q4all S hq
  rw [Paper14.nLeft_eq_Pleft_card] at hb
  unfold violates at hv
  rw [w0_ofNS S hq hW] at hv
  exact (not_lt_of_ge hb) hv

lemma w0_eq_neg_57_of_category (r : DepthFourRow)
    (h : r.categoryA ∨ r.categoryB) : r.w0 = -57 := by
  rcases h with ⟨hp, hL⟩ | ⟨hp, hL⟩ <;>
    norm_num [w0, hp, hL]

lemma violates_of_category (r : DepthFourRow) (hn : r.n = 8)
    (h : r.categoryA ∨ r.categoryB) : r.violates := by
  rw [violates, w0_eq_neg_57_of_category r h, hn]
  norm_num [Nat.choose]

end DepthFourRow

/-- Number of rows violating the strict depth-four bound. -/
def invalidCount (rows : List DepthFourRow) : ℕ := by
  classical
  exact rows.countP (fun r => decide r.violates)

/-- Number of rows remaining after the strict depth-four cut. -/
def residualCount (rows : List DepthFourRow) : ℕ := by
  classical
  exact rows.countP (fun r => !decide r.violates)

/-- Number of rows in the first exceptional family. -/
def categoryACount (rows : List DepthFourRow) : ℕ := by
  classical
  exact rows.countP (fun r => decide r.categoryA)

/-- Number of rows in the second exceptional family. -/
def categoryBCount (rows : List DepthFourRow) : ℕ := by
  classical
  exact rows.countP (fun r => decide r.categoryB)

/-- Exact finite claim behind the corrected depth-four residual list.  This
is a named `Prop`, not an axiom; an external checker can establish it for a
concrete list and pass the resulting proof to the theorem below. -/
def DepthFourCorrectionCertificate (rows : List DepthFourRow) : Prop :=
  rows.length = 28405 ∧
  invalidCount rows = 3872 ∧
  residualCount rows = 24533 ∧
  categoryACount rows = 3670 ∧
  categoryBCount rows = 202 ∧
  ∀ r ∈ rows, r.n = 8 ∧
    (r.violates ↔ r.categoryA ∨ r.categoryB) ∧
    (r.violates → r.w0 = -57)

/-- **Lemma `prop:correction`.**  The supplied 28,405-row list has exactly
3,872 violating rows and 24,533 strict residual rows, split into the two
printed exceptional families. -/
theorem prop_correction (rows : List DepthFourRow)
    (hcert : DepthFourCorrectionCertificate rows) :
    rows.length = 28405 ∧
    invalidCount rows = 3872 ∧
    residualCount rows = 24533 ∧
    categoryACount rows = 3670 ∧
    categoryBCount rows = 202 ∧
    (∀ r ∈ rows, r.n = 8) ∧
    (∀ r ∈ rows, r.violates → r.w0 = -57) := by
  rcases hcert with ⟨hlen, hinv, hres, hca, hcb, hrows⟩
  refine ⟨hlen, hinv, hres, hca, hcb, ?_, ?_⟩
  · intro r hr
    exact (hrows r hr).1
  · intro r hr hv
    exact (hrows r hr).2.2 hv

end
end Paper18
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper18.cor_kneserscreen
#print axioms NumericalSemigroup.Paper18.SharpCapacity.prop_sharpcapacity
#print axioms NumericalSemigroup.Paper18.typeI_q4_n8_pq_mul_le_55
#print axioms NumericalSemigroup.Paper18.prop_correction
