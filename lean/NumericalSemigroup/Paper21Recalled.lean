import NumericalSemigroup.Paper21Core

/-!
# Paper 21: recalled labels of Sections 14 and 15 (`rec:*`)

Each recalled source result is recorded as an explicit `Prop` hypothesis and an
identity wrapper; none is an axiom.  No `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## Modulo-`m` source sets of Spirito's propositions -/

/-- `π(P)` as the set of residues modulo `m` (each in `range m`). -/
def primMod (S : NS) : Finset ℕ := by
  classical
  exact S.primitives.image (fun x : ℕ => x % S.mult)

/-- `π(P_i)` as the set of residues modulo `m`. -/
def levelMod (S : NS) (i : ℕ) : Finset ℕ := by
  classical
  exact (S.Plevel i).image (fun x : ℕ => x % S.mult)

/-- The sumset `A + B` modulo `m`. -/
def sumsetMod (m : ℕ) (A B : Finset ℕ) : Finset ℕ := by
  classical
  exact (A.product B).image (fun p => (p.1 + p.2) % m)

/-- Recalled `rec:spirito21` (Spirito 2017, Proposition 2.1). -/
def RecSpirito21 : Prop :=
  ∀ S : NS, 3 * secondPrimitive S > S.conductor + S.mult →
    Finset.range S.mult = primMod S ∪
      sumsetMod S.mult (levelMod S 1) (levelMod S 1) ∪
      sumsetMod S.mult (levelMod S 1) (levelMod S 2)

/-- Identity wrapper for `rec:spirito21`. -/
theorem rec_spirito21 (h : RecSpirito21) : RecSpirito21 := h

/-- Recalled `rec:spirito22b` (Spirito 2017, Proposition 2.2(b)). -/
def RecSpirito22b : Prop :=
  ∀ S : NS, 3 * secondPrimitive S > S.conductor + S.mult →
    S.mult ≤ S.embeddingDim * (S.embeddingDim + 1) / 2

/-- Identity wrapper for `rec:spirito22b`. -/
theorem rec_spirito22b (h : RecSpirito22b) : RecSpirito22b := h

/-- Recalled `rec:spirito46` (Spirito 2017, Proposition 4.6). -/
def RecSpirito46 : Prop :=
  ∀ S : NS, 10 ≤ S.embeddingDim →
    3 * secondPrimitive S > S.conductor + S.mult →
    100 * S.mult + 125 ≤ 32 * S.embeddingDim ^ 2 + 20 * S.embeddingDim →
    0 ≤ S.W

/-- Identity wrapper for `rec:spirito46`. -/
theorem rec_spirito46 (h : RecSpirito46) : RecSpirito46 := h

/-- Recalled `rec:spirito47` (Spirito 2017, Proposition 4.7). -/
def RecSpirito47 : Prop :=
  ∀ S : NS, 10 ≤ S.embeddingDim →
    3 * secondPrimitive S > S.conductor + S.mult →
    S.conductor % S.mult = 0 → 0 ≤ S.W

/-- Identity wrapper for `rec:spirito47`. -/
theorem rec_spirito47 (h : RecSpirito47) : RecSpirito47 := h

/-! ## Recalled AE2G source results -/

/-- `S' = S \ {a_e}` as a carrier relation. -/
def RemoveMaxGenCarrier (S S' : NS) : Prop :=
  ∀ x : ℕ, x ∈ S' ↔ x ∈ S ∧ x ≠ maxPrimitive S

/-- `T = S ∪ {F(S)}` as a carrier relation. -/
def AddFrobCarrier (S T : NS) : Prop :=
  ∀ x : ℕ, x ∈ T ↔ x ∈ S ∨ x = S.frob

/-- Recalled `rec:ae2g-max` (Hellus--Hübl--Rechenauer 2026, Lemma 2.1). -/
def RecAE2GMax : Prop :=
  ∀ S : NS, maxPrimitive S ≤ 2 * S.genus + 1

/-- Identity wrapper for `rec:ae2g-max`. -/
theorem rec_ae2g_max (h : RecAE2GMax) : RecAE2GMax := h

/-- Recalled `rec:ae2g-prop23` (Hellus--Hübl--Rechenauer 2026, Proposition 2.3). -/
def RecAE2GProp23 : Prop :=
  ∀ S S' : NS, RemoveMaxGenCarrier S S' →
    (HasExtremalMaxGen S ↔ IsSymmetric S') ∧
    (S.embeddingDim = 2 →
      S.mult = 2 ∧ S'.primitives = {2, maxPrimitive S + 2}) ∧
    (2 < S.embeddingDim →
      S'.primitives = S.primitives.erase (maxPrimitive S)) ∧
    S'.mult = S.mult

/-- Identity wrapper for `rec:ae2g-prop23`. -/
theorem rec_ae2g_prop23 (h : RecAE2GProp23) : RecAE2GProp23 := h

/-- Recalled `rec:ae2g-cor26` (Hellus--Hübl--Rechenauer 2026, Corollary 2.6). -/
def RecAE2GCor26 : Prop :=
  ∀ S : NS, HasExtremalMaxGen S → 2 ≤ S.embeddingDim →
    S.frob = maxPrimitive S - S.mult

/-- Identity wrapper for `rec:ae2g-cor26`. -/
theorem rec_ae2g_cor26 (h : RecAE2GCor26) : RecAE2GCor26 := h

/-- Recalled `rec:ae2g-lem52` (Hellus--Hübl--Rechenauer 2026, Lemma 5.2). -/
def RecAE2GLem52 : Prop :=
  ∀ S T : NS, HasExtremalMaxGen S → 2 * S.mult < maxPrimitive S →
    AddFrobCarrier S T →
    T.primitives = insert (maxPrimitive S - S.mult)
        (S.primitives.erase (maxPrimitive S)) ∧
      T.embeddingDim = S.embeddingDim

/-- Identity wrapper for `rec:ae2g-lem52`. -/
theorem rec_ae2g_lem52 (h : RecAE2GLem52) : RecAE2GLem52 := h

/-- Recalled `rec:ae2g-thm53` (Hellus--Hübl--Rechenauer 2026, Theorem 5.3). -/
def RecAE2GThm53 : Prop :=
  ∀ S T : NS, HasExtremalMaxGen S → AddFrobCarrier S T → 0 ≤ T.W

/-- Identity wrapper for `rec:ae2g-thm53`. -/
theorem rec_ae2g_thm53 (h : RecAE2GThm53) : RecAE2GThm53 := h

/-- Recalled `rec:ae2g-n2` (Paper 4, Theorem 1.1 / `WilfN2`). -/
def RecAE2GN2 : Prop :=
  ∀ S : NS, n S = 2 → 0 ≤ S.W0

/-- Identity wrapper for `rec:ae2g-n2`. -/
theorem rec_ae2g_n2 (h : RecAE2GN2) : RecAE2GN2 := h

end
end Paper21
end NumericalSemigroup
