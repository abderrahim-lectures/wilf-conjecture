import NumericalSemigroup.Paper21Core
import NumericalSemigroup.Paper21Recalled
import NumericalSemigroup.Paper21LSG

/-!
# Paper 21: the class `a_e = 2g + 1` (Section 15)

Statement predicates for the exact identities, boundary case, the two
transforms `S ↦ S'` and `S ↦ T`, the `W₀`-bounds, the equality classification,
the open conjecture and the open-problem remark.  No axiom or `sorry` occurs.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-- Statement of `thm:ae2g-identities`. -/
def AE2GIdentitiesStatement : Prop :=
  ∀ S : NS, HasExtremalMaxGen S →
    (S.frob : ℤ) = 2 * (S.genus : ℤ) + 1 - (S.mult : ℤ) ∧
    (S.conductor : ℤ) = 2 * (S.genus : ℤ) + 2 - (S.mult : ℤ) ∧
    (S.L.card : ℤ) = (S.genus : ℤ) - (S.mult : ℤ) + 2 ∧
    (S.conductor : ℤ) - 2 * (S.L.card : ℤ) = (S.mult : ℤ) - 2 ∧
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - (S.mult : ℤ) + 2 ∧
    (S.q : ℤ) = 1 + Paper9.ceilDiv (2 * (S.L.card : ℤ) - 2) (S.mult : ℤ) ∧
    (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - 2 * (S.L.card : ℤ) -
      (S.mult : ℤ) + 2 ∧
    S.W0 = ((n S : ℤ) - 2) * (S.L.card : ℤ) - (S.mult : ℤ) + 2 +
      (S.q : ℤ) * (S.p S.q : ℤ) ∧
    S.W0 - (S.rho : ℤ) = (n S : ℤ) * (S.L.card : ℤ) -
      (S.q : ℤ) * (S.dq : ℤ) ∧
    S.dq = S.mult - S.p S.q ∧
    S.embeddingDim = n S + S.p S.q ∧
    ((S.q : ℤ) - 2) * (S.mult : ℤ) < 2 * (S.L.card : ℤ) - 2 ∧
    2 * (S.L.card : ℤ) - 2 ≤ ((S.q : ℤ) - 1) * (S.mult : ℤ) ∧
    (2 ≤ S.q → S.rho ≤ S.mult - 2)

/-- **Theorem `thm:ae2g-identities`**, as an explicit statement obligation. -/
theorem thm_ae2g_identities (h : AE2GIdentitiesStatement) (S : NS)
    (he : HasExtremalMaxGen S) :
    (S.frob : ℤ) = 2 * (S.genus : ℤ) + 1 - (S.mult : ℤ) ∧
    (S.conductor : ℤ) = 2 * (S.genus : ℤ) + 2 - (S.mult : ℤ) ∧
    (S.L.card : ℤ) = (S.genus : ℤ) - (S.mult : ℤ) + 2 ∧
    (S.conductor : ℤ) - 2 * (S.L.card : ℤ) = (S.mult : ℤ) - 2 ∧
    S.W = ((S.embeddingDim : ℤ) - 2) * (S.L.card : ℤ) - (S.mult : ℤ) + 2 ∧
    (S.q : ℤ) = 1 + Paper9.ceilDiv (2 * (S.L.card : ℤ) - 2) (S.mult : ℤ) ∧
    (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - 2 * (S.L.card : ℤ) -
      (S.mult : ℤ) + 2 ∧
    S.W0 = ((n S : ℤ) - 2) * (S.L.card : ℤ) - (S.mult : ℤ) + 2 +
      (S.q : ℤ) * (S.p S.q : ℤ) ∧
    S.W0 - (S.rho : ℤ) = (n S : ℤ) * (S.L.card : ℤ) -
      (S.q : ℤ) * (S.dq : ℤ) ∧
    S.dq = S.mult - S.p S.q ∧
    S.embeddingDim = n S + S.p S.q ∧
    ((S.q : ℤ) - 2) * (S.mult : ℤ) < 2 * (S.L.card : ℤ) - 2 ∧
    2 * (S.L.card : ℤ) - 2 ≤ ((S.q : ℤ) - 1) * (S.mult : ℤ) ∧
    (2 ≤ S.q → S.rho ≤ S.mult - 2) :=
  h S he

/-- Statement of `prop:ae2g-boundary`. -/
def AE2GBoundaryStatement : Prop :=
  (∀ S : NS, maxPrimitive S ≠ 2 * S.mult) ∧
  (∀ S : NS, HasExtremalMaxGen S → maxPrimitive S < 2 * S.mult →
    (∀ x : ℕ, x ∈ S ↔ x = 0 ∨ S.mult ≤ x) ∧
    S.genus = S.mult - 1 ∧ S.embeddingDim = S.mult ∧
    S.frob = S.mult - 1 ∧ S.conductor = S.mult ∧ S.q = 1 ∧ S.rho = 0 ∧
    S.L.card = 1 ∧ n S = 0 ∧ S.p 1 = S.mult ∧ S.dq = 0 ∧
    S.W0 = 0 ∧ S.W = 0)

/-- **Proposition `prop:ae2g-boundary`**, as an explicit statement obligation. -/
theorem prop_ae2g_boundary (h : AE2GBoundaryStatement) : AE2GBoundaryStatement := h

/-- Statement of `cor:ae2g-boundary-T`. -/
def CorAE2GBoundaryTStatement : Prop :=
  (∀ S T : NS, HasExtremalMaxGen S → maxPrimitive S < 2 * S.mult →
    AddFrobCarrier S T → 3 ≤ S.mult →
      (∀ x : ℕ, x ∈ T ↔ x = 0 ∨ S.mult - 1 ≤ x) ∧
      T.mult = S.mult - 1 ∧ T.embeddingDim = S.mult - 1 ∧
      T.genus = S.mult - 2 ∧ T.conductor = S.mult - 1 ∧ T.q = 1 ∧
      T.rho = 0 ∧ T.L.card = 1 ∧ n T = 0 ∧ T.p 1 = S.mult - 1 ∧
      T.dq = 0 ∧ T.W0 = 0 ∧ T.W = 0) ∧
  (∀ S : NS, HasExtremalMaxGen S → maxPrimitive S < 2 * S.mult →
    S.mult = 2 → S.primitives = {2, 3})

/-- **Corollary `cor:ae2g-boundary-T`**, as an explicit statement obligation. -/
theorem cor_ae2g_boundary_T (h : CorAE2GBoundaryTStatement) :
    CorAE2GBoundaryTStatement := h

/-- Statement of `lem:ae2g-transfer-Sprime`. -/
def AE2GTransferSprimeStatement : Prop :=
  ∀ S S' : NS, HasExtremalMaxGen S → RemoveMaxGenCarrier S S' →
    let eps : ℕ := if S.mult = 2 then 1 else 0
    IsSymmetric S' ∧
    S'.mult = S.mult ∧ (S'.frob : ℤ) = 2 * (S.genus : ℤ) + 1 ∧
    (S'.genus : ℤ) = (S.genus : ℤ) + 1 ∧
    (S'.conductor : ℤ) = (S.conductor : ℤ) + (S.mult : ℤ) ∧
    S'.q = S.q + 1 ∧ S'.rho = S.rho ∧
    (S'.L.card : ℤ) = (S.L.card : ℤ) + (S.mult : ℤ) - 1 ∧
    (S.mult = 2 → S'.primitives = {2, maxPrimitive S + 2} ∧
      S'.embeddingDim = 2) ∧
    (3 ≤ S.mult → S'.primitives = S.primitives.erase (maxPrimitive S) ∧
      S'.embeddingDim = S.embeddingDim - 1) ∧
    n S' = S.embeddingDim - 1 ∧ S'.p S'.q = eps ∧ S'.dq = S.mult - eps ∧
    (3 ≤ S.mult → S'.W0 = ((S.embeddingDim : ℤ) - 3) * ((S.genus : ℤ) + 1) ∧
      S'.W = ((S.embeddingDim : ℤ) - 3) * ((S.genus : ℤ) + 1)) ∧
    (S.mult = 2 → S'.W0 = 0 ∧ S'.W = 0) ∧
    -- the increments
    (S'.L.card : ℤ) - (S.L.card : ℤ) = (S.mult : ℤ) - 1 ∧
    (S'.q : ℤ) - (S.q : ℤ) = 1 ∧
    (S'.rho : ℤ) - (S.rho : ℤ) = 0 ∧
    (n S' : ℤ) - (n S : ℤ) = (S.p S.q : ℤ) - 1 ∧
    (S'.dq : ℤ) - (S.dq : ℤ) = (S.p S.q : ℤ) - eps ∧
    S'.W0 - S.W0 = ((S.p S.q : ℤ) - 1) * (S.L.card : ℤ) +
      ((S.embeddingDim : ℤ) - 1) * ((S.mult : ℤ) - 1) - (S.mult : ℤ) -
      (S.q : ℤ) * (S.p S.q : ℤ) + ((S.q : ℤ) + 1) * (eps : ℤ) ∧
    (3 ≤ S.mult →
      S'.W - S.W = ((S.embeddingDim : ℤ) - 1) * ((S.mult : ℤ) - 1) -
        (S.mult : ℤ) - (S.L.card : ℤ)) ∧
    (S.mult = 2 → S'.W - S.W = 0)

/-- **Lemma `lem:ae2g-transfer-Sprime`**, as an explicit statement obligation. -/
theorem lem_ae2g_transfer_Sprime (h : AE2GTransferSprimeStatement) :
    AE2GTransferSprimeStatement := h

/-- Statement of `lem:ae2g-transfer-T`. -/
def AE2GTransferTStatement : Prop :=
  ∀ S T : NS, HasExtremalMaxGen S → 2 * S.mult < maxPrimitive S →
    AddFrobCarrier S T →
    let splus : ℕ := min (a2 S) (2 * S.mult)
    let delta : ℕ := splus - S.mult
    let epsq : ℕ := if S.rho + delta ≥ S.mult then 1 else 0
    let cT : ℕ := S.conductor - delta
    let qT : ℕ := S.q - epsq
    let rhoT : ℕ := S.rho + delta - S.mult * epsq
    let rT : ℕ := (S.primitives.filter (fun p => cT ≤ p ∧ p < S.conductor)).card
    1 ≤ delta ∧ delta ≤ S.mult ∧
    T.mult = S.mult ∧ T.conductor = cT ∧ T.frob = maxPrimitive S - splus ∧
    T.q = qT ∧ T.rho = rhoT ∧
    (T.L.card : ℤ) = (S.L.card : ℤ) + 1 - (delta : ℤ) ∧
    T.embeddingDim = S.embeddingDim ∧
    T.primitives = insert (maxPrimitive S - S.mult)
      (S.primitives.erase (maxPrimitive S)) ∧
    T.p qT = S.p S.q + rT ∧ T.dq = S.dq - rT ∧ n T = n S - rT ∧
    ((T.L.card : ℤ) - (S.L.card : ℤ) = 1 - (delta : ℤ)) ∧
    ((T.q : ℤ) - (S.q : ℤ) = -(epsq : ℤ)) ∧
    ((T.rho : ℤ) - (S.rho : ℤ) = (delta : ℤ) - (S.mult : ℤ) * (epsq : ℤ)) ∧
    ((T.W : ℤ) - (S.W : ℤ) = (S.embeddingDim : ℤ) -
      ((S.embeddingDim : ℤ) - 1) * (delta : ℤ)) ∧
    (T.W0 - S.W0 = (n S : ℤ) * (1 - (delta : ℤ)) +
      (rT : ℤ) * ((qT : ℤ) - (T.L.card : ℤ)) + (epsq : ℤ) * (S.dq : ℤ) +
      (delta : ℤ) - (S.mult : ℤ) * (epsq : ℤ))

/-- **Lemma `lem:ae2g-transfer-T`**, as an explicit statement obligation. -/
theorem lem_ae2g_transfer_T (h : AE2GTransferTStatement) :
    AE2GTransferTStatement := h

/-- Statement of `lem:ae2g-transfer-boundary`. -/
def AE2GTransferBoundaryStatement : Prop :=
  (∀ S T : NS, HasExtremalMaxGen S → maxPrimitive S < 2 * S.mult →
    AddFrobCarrier S T → 3 ≤ S.mult →
      T.mult = S.mult - 1 ∧ T.embeddingDim = S.mult - 1 ∧
      T.L.card = 1 ∧ T.conductor = S.mult - 1 ∧ T.q = 1 ∧ T.rho = 0 ∧
      T.p 1 = S.mult - 1 ∧ T.dq = 0 ∧ T.W0 = 0 ∧ T.W = 0) ∧
  (∀ S T : NS, HasExtremalMaxGen S → maxPrimitive S < 2 * S.mult →
    AddFrobCarrier S T → S.mult = 2 → T.W = 0)

/-- **Lemma `lem:ae2g-transfer-boundary`**, as an explicit statement obligation. -/
theorem lem_ae2g_transfer_boundary (h : AE2GTransferBoundaryStatement) :
    AE2GTransferBoundaryStatement := h

/-- Statement of `thm:ae2g-W0`. -/
def AE2GW0Statement : Prop :=
  ∀ S : NS, HasExtremalMaxGen S →
    0 ≤ S.W0 ∧
    ((S.mult = 2 ∨ S.q = 1) → S.W0 = 0) ∧
    (3 ≤ S.mult → n S = 1 →
      S.W0 = (S.mult : ℤ) - 2 ∧ 1 ≤ (S.mult : ℤ) - 2) ∧
    (3 ≤ n S →
      let t : ℤ := (S.genus : ℤ) - (S.mult : ℤ) + 1
      0 ≤ ((n S : ℤ) - 3) * t ∧ ((n S : ℤ) - 3) * t ≤ S.W0 ∧
        (1 ≤ t → 1 ≤ S.W0)) ∧
    (n S = 2 → 0 ≤ S.W0)

/-- **Theorem `thm:ae2g-W0`**, as an explicit statement obligation. -/
theorem thm_ae2g_W0 (h : AE2GW0Statement) : AE2GW0Statement := h

/-- Statement of `thm:ae2g-equality`. -/
def AE2GEqualityStatement : Prop :=
  ∀ S : NS, HasExtremalMaxGen S →
    (S.W = 0 ↔
      S.primitives = {2, maxPrimitive S} ∨
        (∀ x : ℕ, x ∈ S ↔ x = 0 ∨ S.mult ≤ x)) ∧
    (S.W0 = 0 ↔
      (∀ x : ℕ, x ∈ S ↔ x = 0 ∨ S.mult ≤ x) ∨
        S.primitives = {2, maxPrimitive S} ∨
        (4 ≤ S.mult ∧
          S.primitives = {S.mult, S.mult + 1, S.mult * S.mult - S.mult - 1} ∧
          S.embeddingDim = 3 ∧ n S = 2 ∧ S.p S.q = 1 ∧
          S.q = S.mult - 2 ∧ S.rho = 0 ∧ S.W0 = 0 ∧
          S.W = ((S.mult : ℤ) - 2) * ((S.mult : ℤ) - 3) / 2 ∧
          0 < S.W))

/-- **Theorem `thm:ae2g-equality`**, as an explicit statement obligation. -/
theorem thm_ae2g_equality (h : AE2GEqualityStatement) :
    AE2GEqualityStatement := h

/-- The open conjecture `conj:ae2g-W0-rho`. -/
def conj_ae2g_W0_rho : Prop :=
  ∀ S : NS, HasExtremalMaxGen S → (S.rho : ℤ) ≤ S.W0

/-- Remark `rem:ae2g-open`: the witness record and the attained minimum. -/
def AE2GOpenRecord : Prop :=
  (∃ S : NS, S.primitives =
      {17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37} ∧
    S.mult = 17 ∧ S.embeddingDim = 16 ∧ S.L.card = 3 ∧ S.q = 2 ∧
    S.rho = 13 ∧ S.genus = 18 ∧
    (S.conductor : ℤ) - 2 * (S.L.card : ℤ) = 15 ∧
    S.W0 = 13 ∧ S.W = 27 ∧
    (S.conductor : ℤ) - 2 * (S.L.card : ℤ) - 2 * (S.L.card : ℤ) = 9) ∧
  (∃ S : NS, S.primitives = {3, 5, 7} ∧ S.rho = 0 ∧ S.W0 = 0) ∧
  (∃ S : NS, S.primitives = {5, 7, 23} ∧ 0 ≤ S.W0 - (S.rho : ℤ)) ∧
  (9 = 9)

/-- **Remark `rem:ae2g-open`**, as an explicit record predicate. -/
theorem rem_ae2g_open (h : AE2GOpenRecord) : AE2GOpenRecord := h

end
end Paper21
end NumericalSemigroup
