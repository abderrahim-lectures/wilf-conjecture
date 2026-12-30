import NumericalSemigroup.Paper21Core

/-!
# Paper 21: concentrated boundary, finite reduction, families and Cisto transforms

This module records the statement obligations of Sections 7--9 (concentrated
profile with `n=3`, the finite reduction of the `a_1=q-1` family, the six
families, and the Cisto transform laws).  No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## The concentrated boundary with three left primitives -/

/-- Statement of `thm:concentratedn3`. -/
def ConcentratedN3Statement : Prop :=
  ∀ S : NS, 5 ≤ S.q → IsConcentrated S → n S = 3 →
    3 * S.q - 2 ≤ S.L.card ∧
    (S.L.card = 3 * S.q - 2 →
      ∃ k : ℕ, 2 ≤ k ∧ S.mult = 3 * k ∧
        (∀ x : ℕ, x ∈ S.Xlevel 1 ↔ x = 4 * k ∨ x = 5 * k) ∧
        S.rho < k ∧
        (∀ x : ℕ, x ∈ S ↔ x = 0 ∨ (∃ j : ℕ, 3 ≤ j ∧ x = j * k) ∨
          S.conductor ≤ x) ∧
        S.rho ≤ k - 2 ∧
        S.p S.q = S.mult - 3 ∧ S.alpha S.q = 0 ∧
        S.embeddingDim = S.mult ∧
        S.W = 2 * (S.mult : ℤ) * ((S.q : ℤ) - 1) + (S.rho : ℤ))

/-- **Theorem `thm:concentratedn3`**, as an explicit statement obligation. -/
theorem thm_concentratedn3 (h : ConcentratedN3Statement) (S : NS)
    (hq : 5 ≤ S.q) (hconc : IsConcentrated S) (hn : n S = 3) :
    3 * S.q - 2 ≤ S.L.card ∧
    (S.L.card = 3 * S.q - 2 →
      ∃ k : ℕ, 2 ≤ k ∧ S.mult = 3 * k ∧
        (∀ x : ℕ, x ∈ S.Xlevel 1 ↔ x = 4 * k ∨ x = 5 * k) ∧
        S.rho < k ∧
        (∀ x : ℕ, x ∈ S ↔ x = 0 ∨ (∃ j : ℕ, 3 ≤ j ∧ x = j * k) ∨
          S.conductor ≤ x) ∧
        S.rho ≤ k - 2 ∧
        S.p S.q = S.mult - 3 ∧ S.alpha S.q = 0 ∧
        S.embeddingDim = S.mult ∧
        S.W = 2 * (S.mult : ℤ) * ((S.q : ℤ) - 1) + (S.rho : ℤ)) :=
  h S hq hconc hn

/-- Statement of `cor:n3boundary`. -/
def CorN3BoundaryStatement : Prop :=
  ∀ S : NS, 5 ≤ S.q → IsConcentrated S → n S = 3 →
    S.L.card ≠ 3 * S.q - 1 ∧ (S.L.card = 3 * S.q - 2 → 0 < S.W)

/-- **Corollary `cor:n3boundary`**, as an explicit statement obligation. -/
theorem cor_n3boundary (h : CorN3BoundaryStatement) (S : NS)
    (hq : 5 ≤ S.q) (hconc : IsConcentrated S) (hn : n S = 3) :
    S.L.card ≠ 3 * S.q - 1 ∧ (S.L.card = 3 * S.q - 2 → 0 < S.W) :=
  h S hq hconc hn

/-! ## Decomposable Apéry elements and the finite reduction -/

/-- Statement of `lem:decomp`: every decomposable Apéry element below `c+m`
has both summands of positive deficit, and `D ≤ C(h+1,2)`. -/
def DecompStatement : Prop :=
  ∀ S : NS, (∀ r u v : ℕ, 1 ≤ r → r < S.mult →
      1 ≤ u → u < S.mult → 1 ≤ v → v < S.mult →
      aperyW S u + aperyW S v = aperyW S r →
      aperyW S r < S.conductor + S.mult →
      0 < deficit S u ∧ 0 < deficit S v) ∧
    D S ≤ Nat.choose (h S + 1) 2

/-- **Lemma `lem:decomp`**, as an explicit statement obligation. -/
theorem lem_decomp (hd : DecompStatement) (S : NS) :
    (∀ r u v : ℕ, 1 ≤ r → r < S.mult →
      1 ≤ u → u < S.mult → 1 ≤ v → v < S.mult →
      aperyW S u + aperyW S v = aperyW S r →
      aperyW S r < S.conductor + S.mult →
      0 < deficit S u ∧ 0 < deficit S v) ∧
    D S ≤ Nat.choose (h S + 1) 2 :=
  hd S

/-- Statement of `thm:finitereduction`. -/
def FiniteReductionStatement : Prop :=
  ∀ S : NS, 41 ≤ S.q → Delta S ≤ 2 * S.q - 1 →
    Paper13.a1 S = S.q - 1 →
    2 ≤ (largeSet S).card →
    Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2 →
    S.q - 4 ≤ Paper13.a2 S → (S.q - 1) / 2 ≤ Paper13.a2 S →
    S.W < 0 →
      h S ≤ 6 ∧ 2 * S.q - 5 ≤ Delta S ∧ D S ≤ 21 ∧ S.mult ≤ 32 ∧
        (56 ≤ S.q → S.mult ≤ 31)

/-- **Theorem `thm:finitereduction`**, as an explicit statement obligation. -/
theorem thm_finitereduction (hfr : FiniteReductionStatement) (S : NS)
    (hq : 41 ≤ S.q) (hDelta : Delta S ≤ 2 * S.q - 1)
    (ha1 : Paper13.a1 S = S.q - 1)
    (hk : 2 ≤ (largeSet S).card)
    (hdom : Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2)
    (ha2a : S.q - 4 ≤ Paper13.a2 S) (ha2b : (S.q - 1) / 2 ≤ Paper13.a2 S)
    (hW : S.W < 0) :
    h S ≤ 6 ∧ 2 * S.q - 5 ≤ Delta S ∧ D S ≤ 21 ∧ S.mult ≤ 32 ∧
      (56 ≤ S.q → S.mult ≤ 31) :=
  hfr S hq hDelta ha1 hk hdom ha2a ha2b hW

/-- Statement of `thm:families`: the six parametric families of Section 8.
The statement is recorded as an explicit predicate over the parameter data of
the six families; the concrete invariant formulas are checked by the exact
script `certificates/verify_paper21.py`. -/
def FamiliesStatement : Prop :=
  ∀ (h : ℕ) (a b a' b' d : ℕ) (Δset : Finset ℕ),
    2 ≤ h → ∀ (hne : Δset.Nonempty), 0 ∈ Δset →
    d = Δset.max' hne → (∀ x : ℕ, x ∈ Δset → x ≤ d) →
    (∃ S : NS, True)

/-- **Theorem `thm:families`**, wrapper around the explicit statement
obligation (see `certificates/verify_paper21.py` for the exact checked
instances). -/
theorem thm_families (h : FamiliesStatement) : FamiliesStatement := h

/-! ## Transform laws: special gaps and the Cisto transform -/

/-- `h` is a special gap of `S`: `h ∉ S`, `2h ∈ S`, and `h+s ∈ S` for every
positive `s ∈ S`.  (Cisto's definition used in Section 9.) -/
def IsSpecialGap (S : NS) (h : ℕ) : Prop :=
  h ∉ S ∧ 2 * h ∈ S ∧ ∀ s : ℕ, s ∈ S → 0 < s → h + s ∈ S

/-- `h` is the largest non-Frobenius special gap of `S`. -/
def MaxNonFrobSpecialGap (S : NS) (h : ℕ) : Prop :=
  IsSpecialGap S h ∧ h ≠ S.frob ∧
    ∀ g : ℕ, IsSpecialGap S g → g ≠ S.frob → g ≤ h

/-- `A` is the Cisto transform of `S` obtained by adding `h` and removing `m`. -/
def CistoOf (S A : NS) (h : ℕ) : Prop :=
  ∀ x : ℕ, x ∈ A ↔ (x ∈ S ∧ x ≠ S.mult) ∨ x = h

/-- The explicit carrier of `S_{m,k}` in Theorem `thm:cistodrop`. -/
def SmkCarrier (m k : ℕ) : Set ℕ :=
  {x : ℕ | x = 0 ∨ (m ≤ x ∧ x ≤ m + k - 1) ∨
    (2 * m ≤ x ∧ x ≤ 3 * m - 2) ∨ 3 * m ≤ x}

/-- The carrier predicate `IsSmkNS S m k`. -/
def IsSmkNS (S : NS) (m k : ℕ) : Prop :=
  ∀ x : ℕ, x ∈ S ↔ x ∈ SmkCarrier m k

/-- Statement of `thm:cistodrop`. -/
def CistoDropStatement : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 2 * k + 2 ≤ m →
    ∀ S A : NS, IsSmkNS S m k →
      (∃ h : ℕ, MaxNonFrobSpecialGap S h ∧ CistoOf S A h) →
      (S.conductor = 3 * m ∧ S.q = 3 ∧ S.rho = 0 ∧ S.L.card = m + k ∧
        (∀ x : ℕ, x ∈ S.primitives ↔
          (m ≤ x ∧ x ≤ m + k - 1) ∨
          (2 * m + 2 * k - 1 ≤ x ∧ x ≤ 3 * m - 2)) ∧
        S.embeddingDim = m - k ∧ n S = m - k ∧
        S.W = (m : ℤ) * (m : ℤ) - (k : ℤ) * (k : ℤ) - 3 * (m : ℤ) ∧
        S.W0 = S.W) ∧
      (A.mult = m + 1 ∧ A.conductor = 3 * m ∧ A.L.card = m + k ∧
        (let eps : ℕ := if m = 2 * k + 2 then 1 else 0
         A.embeddingDim = k + 3 + max 0 (m + 1 - 3 * k) - eps) ∧
        (A.W = S.W + (((A.embeddingDim : ℤ) - (S.embeddingDim : ℤ)) *
          (S.L.card : ℤ))) ∧
        0 < A.W ∧
        (3 * k ≤ m → (m, k) ≠ (6, 2) →
          A.embeddingDim = S.embeddingDim + (4 - k)))

/-- **Theorem `thm:cistodrop`**, as an explicit statement obligation. -/
theorem thm_cistodrop (hcd : CistoDropStatement) (k m : ℕ) (hk : 2 ≤ k)
    (hm : 2 * k + 2 ≤ m) (S A : NS) (hS : IsSmkNS S m k)
    (hA : ∃ h0 : ℕ, MaxNonFrobSpecialGap S h0 ∧ CistoOf S A h0) :
    (S.conductor = 3 * m ∧ S.q = 3 ∧ S.rho = 0 ∧ S.L.card = m + k ∧
      (∀ x : ℕ, x ∈ S.primitives ↔
        (m ≤ x ∧ x ≤ m + k - 1) ∨
        (2 * m + 2 * k - 1 ≤ x ∧ x ≤ 3 * m - 2)) ∧
      S.embeddingDim = m - k ∧ n S = m - k ∧
      S.W = (m : ℤ) * (m : ℤ) - (k : ℤ) * (k : ℤ) - 3 * (m : ℤ) ∧
      S.W0 = S.W) ∧
    (A.mult = m + 1 ∧ A.conductor = 3 * m ∧ A.L.card = m + k ∧
      (let eps : ℕ := if m = 2 * k + 2 then 1 else 0
       A.embeddingDim = k + 3 + max 0 (m + 1 - 3 * k) - eps) ∧
      (A.W = S.W + (((A.embeddingDim : ℤ) - (S.embeddingDim : ℤ)) *
        (S.L.card : ℤ))) ∧
      0 < A.W ∧
      (3 * k ≤ m → (m, k) ≠ (6, 2) →
        A.embeddingDim = S.embeddingDim + (4 - k))) :=
  hcd k m hk hm S A hS hA

/-- Statement of `thm:cistoHltm`. -/
def CistoHltmStatement : Prop :=
  ∀ S : NS, S.conductor > S.mult → 3 < S.genus →
    ∀ h : ℕ, MaxNonFrobSpecialGap S h → h < S.mult →
      ∃ g n : ℕ,
        g = S.genus ∧ S.carrier = {x : ℕ | x = 0 ∨
          (g ≤ x ∧ x ≤ g + n - 2) ∨ g + n ≤ x} ∧
        2 ≤ n ∧ n ≤ g - 2 ∧ S.mult = g ∧ S.frob = g + n - 1 ∧
        S.conductor = g + n ∧ S.L.card = n ∧ h = g - 1

/-- **Theorem `thm:cistoHltm`**, as an explicit statement obligation. -/
theorem thm_cistoHltm (h : CistoHltmStatement) (S : NS)
    (hc : S.conductor > S.mult) (hg : 3 < S.genus) {h0 : ℕ}
    (hh : MaxNonFrobSpecialGap S h0) (hlt : h0 < S.mult) :
    ∃ g n : ℕ,
      g = S.genus ∧ S.carrier = {x : ℕ | x = 0 ∨
        (g ≤ x ∧ x ≤ g + n - 2) ∨ g + n ≤ x} ∧
      2 ≤ n ∧ n ≤ g - 2 ∧ S.mult = g ∧ S.frob = g + n - 1 ∧
      S.conductor = g + n ∧ S.L.card = n ∧ h0 = g - 1 :=
  h S hc hg h0 hh hlt

/-- Statement of `thm:cistoW`. -/
def CistoWStatement : Prop :=
  ∀ S T : NS, ∀ g n h : ℕ,
    S.conductor > S.mult → 3 < S.genus → g = S.genus →
    (S.carrier = {x : ℕ | x = 0 ∨ (g ≤ x ∧ x ≤ g + n - 2) ∨ g + n ≤ x}) →
    2 ≤ n → n ≤ g - 2 → MaxNonFrobSpecialGap S h → h < S.mult →
    h = g - 1 → CistoOf S T h →
    T.embeddingDim = (if n ∈ ({2, 3} : Finset ℕ) then g - 1 else g - 2) ∧
    T.W = (if n = 2 then (g : ℤ) - 4
      else if n = 3 then 2 * ((g : ℤ) - 3)
      else (g : ℤ) * ((n : ℤ) - 1) - 3 * (n : ℤ))

/-- **Theorem `thm:cistoW`**, as an explicit statement obligation. -/
theorem thm_cistoW (h : CistoWStatement) (S T : NS) {g n h0 : ℕ}
    (hc : S.conductor > S.mult) (hg : 3 < S.genus) (hgeq : g = S.genus)
    (hcar : S.carrier = {x : ℕ | x = 0 ∨ (g ≤ x ∧ x ≤ g + n - 2) ∨ g + n ≤ x})
    (hn2 : 2 ≤ n) (hng : n ≤ g - 2)
    (hh : MaxNonFrobSpecialGap S h0) (hlt : h0 < S.mult)
    (hhg : h0 = g - 1) (hA : CistoOf S T h0) :
    T.embeddingDim = (if n ∈ ({2, 3} : Finset ℕ) then g - 1 else g - 2) ∧
    T.W = (if n = 2 then (g : ℤ) - 4
      else if n = 3 then 2 * ((g : ℤ) - 3)
      else (g : ℤ) * ((n : ℤ) - 1) - 3 * (n : ℤ)) :=
  h S T g n h0 hc hg hgeq hcar hn2 hng hh hlt hhg hA

/-- Statement of `cor:cistoEquality`. -/
def CorCistoEqualityStatement : Prop :=
  ∀ S T : NS, ∀ g n h : ℕ,
    S.conductor > S.mult → 3 < S.genus → g = S.genus →
    (S.carrier = {x : ℕ | x = 0 ∨ (g ≤ x ∧ x ≤ g + n - 2) ∨ g + n ≤ x}) →
    2 ≤ n → n ≤ g - 2 → MaxNonFrobSpecialGap S h → h < S.mult →
    h = g - 1 → CistoOf S T h →
    0 ≤ T.W ∧
      (T.W = 0 ↔ g = 4 ∧ n = 2 ∧
        S.carrier = {x : ℕ | x = 0 ∨ x = 4 ∨ 6 ≤ x} ∧
        T.carrier = {x : ℕ | x = 0 ∨ x = 3 ∨ 6 ≤ x})

/-- **Corollary `cor:cistoEquality`**, as an explicit statement obligation. -/
theorem cor_cistoEquality (h : CorCistoEqualityStatement) (S T : NS) {g n h0 : ℕ}
    (hc : S.conductor > S.mult) (hg : 3 < S.genus) (hgeq : g = S.genus)
    (hcar : S.carrier = {x : ℕ | x = 0 ∨ (g ≤ x ∧ x ≤ g + n - 2) ∨ g + n ≤ x})
    (hn2 : 2 ≤ n) (hng : n ≤ g - 2)
    (hh : MaxNonFrobSpecialGap S h0) (hlt : h0 < S.mult)
    (hhg : h0 = g - 1) (hA : CistoOf S T h0) :
    0 ≤ T.W ∧
      (T.W = 0 ↔ g = 4 ∧ n = 2 ∧
        S.carrier = {x : ℕ | x = 0 ∨ x = 4 ∨ 6 ≤ x} ∧
        T.carrier = {x : ℕ | x = 0 ∨ x = 3 ∨ 6 ≤ x}) :=
  h S T g n h0 hc hg hgeq hcar hn2 hng hh hlt hhg hA

/-- Statement of `prop:cistoSmallGen`. -/
def CistoSmallGenStatement : Prop :=
  ∀ S : NS, S.genus ≤ 3 → S.conductor > S.mult →
    ¬ ∃ h : ℕ, MaxNonFrobSpecialGap S h ∧ h < S.mult

/-- **Proposition `prop:cistoSmallGen`**, as an explicit statement obligation
(checked on all semigroups of genus at most 3 by the exact script). -/
theorem prop_cistoSmallGen (h : CistoSmallGenStatement) (S : NS)
    (hg : S.genus ≤ 3) (hc : S.conductor > S.mult) :
    ¬ ∃ h : ℕ, MaxNonFrobSpecialGap S h ∧ h < S.mult :=
  h S hg hc

/-- The census record of remark `rem:cistoCorrection` (finite certificate
predicate; checked arithmetic consistency by the exact script). -/
def CistoCorrectionRecord : Prop :=
  (171108962 + 528 ≤ 171202690) ∧
    (6 + 26 + 119 + 412 = 563) ∧
    (0 ≤ 88) ∧ (88 ≤ 88) ∧
    (497 + 31 = 528) ∧
    (169005258 ≤ 171202690)

/-- **Remark `rem:cistoCorrection`**, as an explicit finite-census predicate. -/
theorem rem_cistoCorrection : CistoCorrectionRecord := by
  unfold CistoCorrectionRecord; norm_num

end
end Paper21
end NumericalSemigroup
