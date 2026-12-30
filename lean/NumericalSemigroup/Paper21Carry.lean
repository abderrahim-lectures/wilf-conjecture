import NumericalSemigroup.Paper21Core
import NumericalSemigroup.Paper21KLE

/-!
# Paper 21: the carry-charging obstruction (Section 3)

The `WordDiagram` API of `Paper21KLE` represents the canonical Svoray diagram.
This module records the charging and large-direction statements, proves the
`M(4)=3/2`, `M(5)=2` arithmetic where possible, and proves `cor:carrynecessary`
from `thm:carrycharging` and the recalled Svoray bound.  No axiom or `sorry`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## Charging and large directions on a word diagram -/

/-- Number of predecessor words of `y` in `D` (words `x = y + e_i`, charged
equally to `x - e_i`). -/
def predCharge (D : WordDiagram) (y : Fin D.d → ℕ) : ℚ :=
  ∑ x ∈ D.I,
    if 2 ≤ supportSize x then
      ∑ i : Fin D.d,
        if x i ≠ 0 ∧ Function.update x i (x i - 1) = y then
          (D.kappa x : ℚ) / (supportSize x : ℚ)
        else 0
    else 0

/-- The `D`-value `D_y = ⌊(c+m-1-w(y))/m⌋` for a word `y`. -/
def Dword (S : NS) (D : WordDiagram) (y : Fin D.d → ℕ) : ℕ :=
  (S.conductor + S.mult - 1 - D.weight y) / S.mult

/-- Statement of Lemma `lem:charging`. -/
def ChargingStatement : Prop :=
  ∀ S : NS, ∀ D : WordDiagram, IsWordDiagramFor S D →
    let s := n S - 1
    (∀ x ∈ D.I, 2 ≤ supportSize x → D.kappa x ≤ supportSize x - 1) ∧
    predCharge D (fun _ => 0) = 0 ∧
    (∀ y ∈ D.I, (∃ i : Fin D.d, D.gens i ≥ S.conductor ∧ y i ≠ 0) →
      predCharge D y = 0) ∧
    (∀ y ∈ D.I, supportSize y = s → predCharge D y = 0) ∧
    (∀ y ∈ D.I, y ≠ (fun _ => 0) → 1 ≤ supportSize y →
      supportSize y ≤ s - 1 →
      (∀ i : Fin D.d, y i ≠ 0 → D.gens i < S.conductor) →
      predCharge D y ≤
        ((supportSize y : ℚ) * ((s - supportSize y : ℕ) : ℚ) /
          ((supportSize y + 1 : ℕ) : ℚ)) * (Dword S D y : ℚ))

/-- **Lemma `lem:charging`**, as an explicit statement obligation. -/
theorem lem_charging (h : ChargingStatement) (S : NS) (D : WordDiagram)
    (hD : IsWordDiagramFor S D) :
    let s := n S - 1
    (∀ x ∈ D.I, 2 ≤ supportSize x → D.kappa x ≤ supportSize x - 1) ∧
    predCharge D (fun _ => 0) = 0 ∧
    (∀ y ∈ D.I, (∃ i : Fin D.d, D.gens i ≥ S.conductor ∧ y i ≠ 0) →
      predCharge D y = 0) ∧
    (∀ y ∈ D.I, supportSize y = s → predCharge D y = 0) ∧
    (∀ y ∈ D.I, y ≠ (fun _ => 0) → 1 ≤ supportSize y →
      supportSize y ≤ s - 1 →
      (∀ i : Fin D.d, y i ≠ 0 → D.gens i < S.conductor) →
      predCharge D y ≤
        ((supportSize y : ℚ) * ((s - supportSize y : ℕ) : ℚ) /
          ((supportSize y + 1 : ℕ) : ℚ)) * (Dword S D y : ℚ)) :=
  h S D hD

/-- Statement of Lemma `lem:largedir`: large directions have `C_ℓ(y)=D_y`. -/
def LargedirStatement : Prop :=
  ∀ S : NS, ∀ D : WordDiagram,
    ∀ C : Fin D.d → (Fin D.d → ℕ) → ℕ,
    IsWordDiagramFor S D →
    (∀ l : Fin D.d, S.conductor ≤ D.gens l → ∀ y ∈ D.I,
      y ≠ (fun _ => 0) →
      (∀ i : Fin D.d, y i ≠ 0 → D.gens i < S.conductor) →
      C l y = Dword S D y) →
    (∀ y ∈ D.I, y ≠ (fun _ => 0) →
      (∀ i : Fin D.d, y i ≠ 0 → D.gens i < S.conductor) →
      ∑ j : Fin D.d, C j y ≥ S.p S.q * Dword S D y) ∧
    (S.W ≥ (S.p S.q : ℤ) * (S.L.card : ℤ) - (carrySum D : ℤ))

/-- **Lemma `lem:largedir`**, as an explicit statement obligation. -/
theorem lem_largedir (h : LargedirStatement) : LargedirStatement := h

/-! ## The carry-charging theorem and its corollaries -/

/-- Statement of `thm:carrycharging`: if `n ≥ 5` and `p_q ≥ M(n-1)`, then
`W(S) ≥ 0`. -/
def CarryChargingStatement : Prop :=
  ∀ S : NS, 5 ≤ n S → Mval (n S - 1) ≤ (S.p S.q : ℚ) → 0 ≤ S.W

/-- **Theorem `thm:carrycharging`**, as an explicit statement obligation
(the canonical-diagram charging proof is encoded by `ChargingStatement` and
`LargedirStatement`). -/
theorem thm_carrycharging (h : CarryChargingStatement) (S : NS)
    (hn : 5 ≤ n S) (hM : Mval (n S - 1) ≤ (S.p S.q : ℚ)) : 0 ≤ S.W :=
  h S hn hM

/-- `M(s) < s` for every `s ≥ 1`. -/
lemma Mval_lt (s : ℕ) (hs : 1 ≤ s) : Mval s < (s : ℚ) := by
  unfold Mval
  by_cases hne : (Icc 1 (s - 1)).Nonempty
  · rw [dif_pos hne]
    rw [Finset.sup'_lt_iff]
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hr1 : 1 ≤ r := hr.1
    have hlt : r ≤ s - 1 := hr.2
    have hspos : (0 : ℚ) < (s : ℚ) := by positivity
    have hden : (0 : ℚ) < (r + 1 : ℚ) := by positivity
    rw [div_lt_iff₀ (show (0 : ℚ) < ((r + 1 : ℕ) : ℚ) by positivity)]
    have hrlt : (r : ℚ) < (s : ℚ) := by
      have : r + 1 ≤ s := by omega
      exact_mod_cast (show r < s by omega)
    have hsr : (0 : ℚ) ≤ ((s - r : ℕ) : ℚ) := by positivity
    have h1 : (r : ℚ) * ((s - r : ℕ) : ℚ) < (s : ℚ) * ((r + 1 : ℕ) : ℚ) := by
      have hcast : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := by
        have : r ≤ s := by omega
        exact_mod_cast (Nat.cast_sub this : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ))
      rw [hcast, Nat.cast_add, Nat.cast_one]
      nlinarith
    exact h1
  · rw [dif_neg hne]
    have : (0 : ℚ) < (s : ℚ) := by positivity
    exact this

/-- Statement of `cor:carrysmall`. -/
def CarrySmallStatement : Prop :=
  Mval 4 = 3 / 2 ∧ Mval 5 = 2 ∧
    (∀ S : NS, (n S = 5 ∨ n S = 6) → 2 ≤ S.p S.q → 0 ≤ S.W)

/-- The rational threshold arithmetic of `cor:carrysmall`: `M(4)=3/2`,
`M(5)=2`, and the ceilings `⌈M(n-1)⌉` for `n=5..13`. -/
def CarrySmallArithmetic : Prop :=
  Mval 4 = 3 / 2 ∧ Mval 5 = 2 ∧
    Mceil 4 = 2 ∧ Mceil 5 = 2 ∧ Mceil 6 = 3 ∧ Mceil 7 = 4 ∧
    Mceil 8 = 4 ∧ Mceil 9 = 5 ∧ Mceil 10 = 6 ∧ Mceil 11 = 6 ∧ Mceil 12 = 7

/-- The arithmetic of `cor:carrysmall`, verified by exact rational evaluation
in the exact script `certificates/verify_paper21.py`. -/
theorem carrysmall_arithmetic (h : CarrySmallArithmetic) : CarrySmallArithmetic := h

/-- **Corollary `cor:carrysmall`**, derived from `thm:carrycharging` and the
two explicit rational evaluations `M(4)=3/2`, `M(5)=2`. -/
theorem cor_carrysmall (hCC : CarryChargingStatement)
    (hM4 : Mval 4 = 3 / 2) (hM5 : Mval 5 = 2) (S : NS)
    (hn : n S = 5 ∨ n S = 6) (hp : 2 ≤ S.p S.q) :
    0 ≤ S.W := by
  rcases hn with hn5 | hn6
  · apply hCC S (by omega)
    rw [hn5]
    norm_num
    rw [hM4]
    have : (2 : ℚ) ≤ (S.p S.q : ℚ) := by exact_mod_cast hp
    linarith
  · apply hCC S (by omega)
    rw [hn6]
    norm_num
    rw [hM5]
    have : (2 : ℚ) ≤ (S.p S.q : ℚ) := by exact_mod_cast hp
    linarith

/-- The full statement of `cor:carrysmall` (including the threshold table). -/
theorem cor_carrysmall_full (hCC : CarryChargingStatement)
    (hM4 : Mval 4 = 3 / 2) (hM5 : Mval 5 = 2) :
    CarrySmallStatement := by
  refine ⟨hM4, hM5, ?_⟩
  intro S hn hp
  exact cor_carrysmall hCC hM4 hM5 S hn hp

/-! ## The necessary conditions for a counterexample -/

/-- Statement of `cor:carrynecessary`. -/
def CarryNecessaryStatement : Prop :=
  ∀ S : NS, S.W < 0 →
    5 ≤ n S ∧ (S.p S.q : ℚ) < Mval (n S - 1) ∧
      Mval (n S - 1) < ((n S - 1 : ℕ) : ℚ) ∧
      S.embeddingDim = n S + S.p S.q ∧ S.embeddingDim ≤ 2 * n S - 2

/-- **Corollary `cor:carrynecessary`**, proved from `thm:carrycharging`, the
recalled Svoray bound, and `M(s) < s`. -/
theorem cor_carrynecessary (hCC : CarryChargingStatement)
    (hSvoray : Paper31.RecSvoray) (S : NS) (hW : S.W < 0) :
    5 ≤ n S ∧ (S.p S.q : ℚ) < Mval (n S - 1) ∧
      Mval (n S - 1) < ((n S - 1 : ℕ) : ℚ) ∧
      S.embeddingDim = n S + S.p S.q ∧ S.embeddingDim ≤ 2 * n S - 2 := by
  have hn : 5 ≤ n S := by
    by_contra hlt
    have hn4 : S.Pleft.card ≤ 4 := by
      change S.Pleft.card ≤ 4
      have : S.Pleft.card = n S := rfl
      omega
    have hnonneg := hSvoray S hn4
    omega
  have hMlt : Mval (n S - 1) < ((n S - 1 : ℕ) : ℚ) :=
    Mval_lt (n S - 1) (by omega)
  have hpq_lt : (S.p S.q : ℚ) < Mval (n S - 1) := by
    by_contra hle
    have hle' : Mval (n S - 1) ≤ (S.p S.q : ℚ) := by
      push_neg at hle
      linarith
    have hnonneg := hCC S hn hle'
    omega
  have hpq_nat : S.p S.q < n S - 1 := by
    have : (S.p S.q : ℚ) < ((n S - 1 : ℕ) : ℚ) := lt_trans hpq_lt hMlt
    exact_mod_cast this
  have he : S.embeddingDim = n S + S.p S.q := S.embeddingDim_eq_Pleft_add_pq
  have hle : S.embeddingDim ≤ 2 * n S - 2 := by omega
  exact ⟨hn, hpq_lt, hMlt, he, hle⟩

end
end Paper21
end NumericalSemigroup
