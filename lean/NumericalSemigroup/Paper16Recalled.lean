import NumericalSemigroup.Paper16Core
import NumericalSemigroup.Paper16Poset
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.N2Paper4
import NumericalSemigroup.Paper32Core

/-!
# Paper 16: recalled results

This module wraps `prop:45`, `prop:22`, `prop:eliahou10`, and `prop:n2W0` from
existing project declarations, and records the recalled Marashdeh lemma
`lem:marashdeh` as an explicit `Prop` hypothesis `RecMarashdeh` (with the
standard pseudo-Frobenius set; see the statement note in the report about the
paper's displayed `PF(S) = {x∉S : x+m∈S}`).
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

/-! ## Pseudo-Frobenius elements and the type -/

/-- Standard pseudo-Frobenius elements: `x ∉ S` and `x + s ∈ S` for every
nonzero `s ∈ S`. -/
def PF (S : NS) : Finset ℕ := by
  classical
  exact S.gapsFinset.filter (fun x => ∀ s : ℕ, s ∈ S → 0 < s → x + s ∈ S)

lemma mem_PF {S : NS} {x : ℕ} :
    x ∈ PF S ↔ x ∉ S ∧ ∀ s : ℕ, s ∈ S → 0 < s → x + s ∈ S := by
  classical
  unfold PF
  rw [Finset.mem_filter, S.mem_gapsFinset]

/-- The type `t(S) = |PF(S)|`. -/
def type (S : NS) : ℕ := (PF S).card

/-! ## Recalled `prop:45` (Eliahou 2018, Proposition 4.5) -/

/-- **Recalled `prop:45`** (Eliahou 2018, Proposition 4.5), for `q ≥ 2`.
(The paper's `q = 1` edge case is recorded by `prop_45_dq_fails_q1`.) -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.dq = S.mult - S.p S.q ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
  have h := Paper7.prop_45 S hq
  have hm := S.p_q_add_dq
  exact ⟨h.1, by omega, h.2⟩

/-- The `q = 1` edge case: the displayed sum formula for `d_q` is false at
`q = 1` (already recorded in Paper 28). -/
lemma prop_45_dq_fails_q1 (S : NS) (hq : S.q = 1) :
    S.dq ≠ ∑ i ∈ Finset.range (S.q + 1), S.alpha i :=
  Paper28Section2.prop45_dq_fails_q1 S hq

/-! ## Recalled `prop:22` -/

/-- **Recalled `prop:22`**: `W(S) = W_0(S) + p_q(|L| - q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper7.prop_22 S

/-! ## Recalled `prop:eliahou10` -/

/-- The level sum `τ(X)` from Eliahou 2020, identified with `Paper32.tau`. -/
def tauX (S : NS) : ℕ := Paper32.tau S

/-- `X ∩ D`, the decomposable Apéry set, identified with `Paper32.XcapD`. -/
def XcapD (S : NS) : Finset ℕ := Paper32.XcapD S

/-- **Recalled `prop:eliahou10`** (Eliahou 2020, Proposition 10). -/
theorem prop_eliahou10 (S : NS) :
    S.L.card = S.q + tauX S ∧
    S.W = (S.embeddingDim : ℤ) * (tauX S : ℤ) -
      (S.q : ℤ) * ((XcapD S).card : ℤ) + (S.rho : ℤ) ∧
    S.W0 = (S.Pleft.card : ℤ) * (tauX S : ℤ) -
      (S.q : ℤ) * ((XcapD S).card : ℤ) + (S.rho : ℤ) := by
  have hL : S.L.card = S.q + tauX S := Paper32.L_card_eq_q_add_tau S
  have hW : S.W = (S.embeddingDim : ℤ) * (tauX S : ℤ) -
      (S.q : ℤ) * ((XcapD S).card : ℤ) + (S.rho : ℤ) :=
    Paper32.W_eq_tau_identity S
  have hrel := S.wilf_eq_pq_add_W0
  have he : S.embeddingDim = S.Pleft.card + S.p S.q :=
    S.embeddingDim_eq_Pleft_add_pq
  have hLz : (S.L.card : ℤ) = (S.q : ℤ) + (tauX S : ℤ) := by exact_mod_cast hL
  have hW0 : S.W0 = (S.Pleft.card : ℤ) * (tauX S : ℤ) -
      (S.q : ℤ) * ((XcapD S).card : ℤ) + (S.rho : ℤ) := by
    have hW' := hW
    have he' : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
      exact_mod_cast he
    rw [he'] at hW'
    -- From W = W0 + p_q(|L|-q) and W = (n+p_q)τ - qD + ρ
    rw [hrel, hLz, he'] at *
    ring_nf at hW' ⊢
    linarith
  exact ⟨hL, hW, hW0⟩

/-! ## Recalled `prop:n2W0` -/

/-- **Recalled `prop:n2W0`** (Paper 4, Theorem 1.1): if `q(S) ≥ 2` and
`|P ∩ L| = 2`, then `W₀(S) ≥ 0`. -/
theorem prop_n2W0 (S : NS) (hq : 2 ≤ S.q) (hL : S.Pleft.card = 2) : 0 ≤ S.W0 :=
  N2Paper4.theorem_n2 S hq hL

/-! ## Recalled `lem:marashdeh` as an explicit hypothesis -/

/-- The contents of Marashdeh 2026, Lemma 4.1, stated as an explicit
hypothesis (not an axiom): minimal elements of `Q(S)` are `P \ {m}`, maximal
elements are `PF(S) + m`, with the corresponding cardinalities. -/
def RecMarashdeh (S : NS) : Prop :=
  (∀ x : QType S,
      (∀ y : QType S, y ≤ x → y = x) ↔
        x.1 ∈ S.primitives ∧ x.1 ≠ S.mult) ∧
  (∀ x : QType S,
      (∀ y : QType S, x ≤ y → y = x) ↔
        ∃ p ∈ PF S, x.1 = p + S.mult) ∧
  Fintype.card (MinType (QType S)) = S.embeddingDim - 1 ∧
  Fintype.card (MaxType (QType S)) = type S

/-- **Recalled `lem:marashdeh`** (Marashdeh 2026, Lemma 4.1), taking the
explicit hypothesis `RecMarashdeh S`. -/
theorem lem_marashdeh (S : NS) (h : RecMarashdeh S) :
    (∀ x : QType S,
      (∀ y : QType S, y ≤ x → y = x) ↔
        x.1 ∈ S.primitives ∧ x.1 ≠ S.mult) ∧
    (∀ x : QType S,
      (∀ y : QType S, x ≤ y → y = x) ↔
        ∃ p ∈ PF S, x.1 = p + S.mult) ∧
    Fintype.card (MinType (QType S)) = S.embeddingDim - 1 ∧
    Fintype.card (MaxType (QType S)) = type S := h

end

end Paper16
end NumericalSemigroup
