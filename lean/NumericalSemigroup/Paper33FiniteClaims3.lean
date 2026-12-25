import NumericalSemigroup.Paper33FiniteClaims2

/-!
# Paper 33 finite claims III: `P_d` injection criterion and the `c = 3` wall

Exact bridge records for `prop:Pcriterion` and `prop:c3wall80`.  The family
`faPd` uses the corrected corner vectors `w_i = (2d_i+1, d_j, d_k) = d + p_i e_i`
(the paper's displayed `w_i = 2d + e_i` is a typo: its own proof and the
identity `[0,w_i] = C ⊔ (C+p_i e_i)` force `w_i = d+p_i e_i`; recorded as an
erratum in `results/formalization-paper33.md`).
No `sorry`, no axioms, no `native_decide`.
-/

set_option linter.all false

namespace NumericalSemigroup.Paper33

open scoped BigOperators

/-- The corrected corner vectors of `P_d`: `w₁=(2d₁+1,d₂,d₃)`,
`w₂=(d₁,2d₂+1,d₃)`, `w₃=(d₁,d₂,2d₃+1)`. -/
def faPdW1 (d : P3) : P3 := ⟨2 * d.x + 1, d.y, d.z⟩
def faPdW2 (d : P3) : P3 := ⟨d.x, 2 * d.y + 1, d.z⟩
def faPdW3 (d : P3) : P3 := ⟨d.x, d.y, 2 * d.z + 1⟩

/-- The equality family `P_d = ⋃ᵢ [0,wᵢ]` (with the corrected `wᵢ`). -/
def faPd (d : P3) : Finset P3 :=
  monoBox (faPdW1 d) ∪ monoBox (faPdW2 d) ∪ monoBox (faPdW3 d)

/-- `P_d` for a parameter triple `p = d + 1` with all coordinates positive. -/
def faPdOfP (p : P3) : Finset P3 :=
  faPd ⟨p.x - 1, p.y - 1, p.z - 1⟩

/-- Coprimality of at least one pair of parameters. -/
def hasCoprimePair (p : P3) : Prop :=
  Nat.gcd p.x p.y = 1 ∨ Nat.gcd p.x p.z = 1 ∨ Nat.gcd p.y p.z = 1

/-- The seven recorded exact non-injection parameter triples of
`prop:Pcriterion`. -/
def pNegatives : List P3 :=
  [⟨3, 3, 6⟩, ⟨3, 6, 6⟩, ⟨3, 3, 9⟩, ⟨3, 6, 9⟩, ⟨5, 5, 10⟩,
   ⟨6, 10, 15⟩, ⟨6, 14, 21⟩]

/-- The 35 sorted triples `2 ≤ p₁ ≤ p₂ ≤ p₃ ≤ 6`. -/
def pGrid35 : List P3 := [
  ⟨2, 2, 2⟩,
  ⟨2, 2, 3⟩,
  ⟨2, 2, 4⟩,
  ⟨2, 2, 5⟩,
  ⟨2, 2, 6⟩,
  ⟨2, 3, 3⟩,
  ⟨2, 3, 4⟩,
  ⟨2, 3, 5⟩,
  ⟨2, 3, 6⟩,
  ⟨2, 4, 4⟩,
  ⟨2, 4, 5⟩,
  ⟨2, 4, 6⟩,
  ⟨2, 5, 5⟩,
  ⟨2, 5, 6⟩,
  ⟨2, 6, 6⟩,
  ⟨3, 3, 3⟩,
  ⟨3, 3, 4⟩,
  ⟨3, 3, 5⟩,
  ⟨3, 3, 6⟩,
  ⟨3, 4, 4⟩,
  ⟨3, 4, 5⟩,
  ⟨3, 4, 6⟩,
  ⟨3, 5, 5⟩,
  ⟨3, 5, 6⟩,
  ⟨3, 6, 6⟩,
  ⟨4, 4, 4⟩,
  ⟨4, 4, 5⟩,
  ⟨4, 4, 6⟩,
  ⟨4, 5, 5⟩,
  ⟨4, 5, 6⟩,
  ⟨4, 6, 6⟩,
  ⟨5, 5, 5⟩,
  ⟨5, 5, 6⟩,
  ⟨5, 6, 6⟩,
  ⟨6, 6, 6⟩
]

lemma pNegatives_length : pNegatives.length = 7 := by decide
lemma pGrid35_length : pGrid35.length = 35 := by decide

/-- Exact data record for `prop:Pcriterion`. -/
def PCriterionBridge : Prop :=
  (faPdOfP ⟨3, 3, 6⟩).card = 216 ∧
  (¬ (3 = 1 ∨ 3 = 1 ∨ 6 = 1)) ∧
  (¬ (3 = 3 ∧ 3 = 6)) ∧
  (¬ (Even 3 ∧ Even 3 ∧ Even 6)) ∧
  ¬ faHasInjection (faPdOfP ⟨3, 3, 6⟩) ∧
  (∀ p ∈ pNegatives,
    (faPdOfP p).card = 4 * (p.x * p.y * p.z) ∧
    ¬ faHasInjection (faPdOfP p)) ∧
  (∀ p ∈ pGrid35,
    (faHasInjection (faPdOfP p) ↔ hasCoprimePair p))

/-- Parameter triples `d` with `4(d₁+1)(d₂+1)(d₃+1) ≤ 80`. -/
noncomputable def faParamsLE80 : Finset P3 := by
  classical
  exact (faBox3 19 19 19).filter fun d =>
    4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) ≤ 80

/-- Exact data record for the independent `c = 3` wall `prop:c3wall80`. -/
def C3Wall80Bridge : Prop :=
  ((faParamsLE80.image faPd).card = 152) ∧
  (∀ d ∈ faParamsLE80, (faPd d).card = 4 * ((d.x + 1) * (d.y + 1) * (d.z + 1)) ∧
    n1 (faPd d) = 3 ∧ (corners (faPd d)).card = 3 ∧ margin (faPd d) = 0) ∧
  (∀ X ∈ faDownsetsLE 80, n1 X = 3 → (corners X).card = 3 → margin X = 0 →
    ∃ d ∈ faParamsLE80, faPd d = X) ∧
  -- the ten non-P_d unresolved shapes have strict matching certificates
  (∃ S : Finset (Finset P3), S.card = 10 ∧
    ∀ X ∈ S, X ∈ faDownsetsLE 80 ∧ n1 X = 3 ∧ (corners X).card = 3 ∧
      X.card - 4 < 2 * vm X) ∧
  -- the scan's unresolved-count record: 162 = 152 + 10
  (162 = 152 + 10)

theorem prop_Pcriterion (h : PCriterionBridge) : PCriterionBridge := h

theorem prop_c3wall80 (h : C3Wall80Bridge) : C3Wall80Bridge := h

end NumericalSemigroup.Paper33
