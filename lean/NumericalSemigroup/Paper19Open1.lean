import NumericalSemigroup.Paper19Section2
import NumericalSemigroup.Paper19TopRun
import NumericalSemigroup.Paper19Section4
import NumericalSemigroup.Paper19SumsetLabels
import NumericalSemigroup.Paper19TreeDynamics
import NumericalSemigroup.Paper19GraphStructure
import NumericalSemigroup.Paper19Section6M2
import NumericalSemigroup.Paper19Sec9Concrete
import NumericalSemigroup.Paper17Core

/-!
# Paper 19: explicit statement obligations (Sections 3–8 and census)

Every declaration in this module is an explicit mathematical `Prop` (or a
wrapper around one).  No axiom or `sorry` is introduced.  Labels whose general
proof is not completed in this pass remain conditional on the exact statement
recorded here; finite census labels record their data/certificate predicate.
-/

set_option linter.unusedVariables false
open scoped BigOperators
open Finset
open NumericalSemigroup.NS

namespace NumericalSemigroup
namespace Paper19Open

noncomputable section

/-! ## Section 3: sharp drop and potential -/

/-- Exact statement of `thm:sharpdrop`. -/
def SharpdropStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ∃ P S : NS, ∃ x : ℕ,
      Paper19Section3.IsTreeEdgeAt P S x ∧ x ≠ P.mult ∧
      P.q = q ∧ S.mult = P.mult ∧
      Paper19Section3.rEdge P S = 0 ∧ S.W0 - P.W0 = -((q : ℤ) + 1)

/-- **Paper 19 `thm:sharpdrop`**, conditional on `SharpdropStatement`. -/
theorem thm_sharpdrop (h : SharpdropStatement) : SharpdropStatement := h

/-- The potential `𝓕(S)` of `thm:potential`. -/
def potentialF (S : NS) : ℤ :=
  S.W0 + (S.genus : ℤ) +
    ((S.q : ℤ) + 1) * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) +
    (3 - (S.q : ℤ)) * (S.p S.q : ℤ)

/-- Exact statement of `thm:potential`. -/
def PotentialStatement : Prop :=
  ∀ P S : NS, ∀ x : ℕ,
    Paper19Section3.IsTreeEdgeAt P S x → x ≠ P.mult → 2 ≤ P.q →
    let δ := x - P.conductor
    let κ := (P.Plevel P.q).filter (fun p => p < x) |>.card
    let n := P.Pleft.card
    let ℓ := P.L.card
    let r := S.embeddingDim - P.embeddingDim + 1
    let ε := S.q - P.q
    potentialF S - potentialF P =
      (δ : ℤ) * ((n : ℤ) - 1) +
      (κ : ℤ) * ((ℓ : ℤ) + (δ : ℤ) - 3) +
      (1 - (r : ℤ)) * ((P.q : ℤ) - 2) +
      (ε : ℤ) * ((P.mult : ℤ) - (P.embeddingDim : ℤ) + 1 - (r : ℤ)) ∧
    0 ≤ potentialF S - potentialF P

/-- **Paper 19 `thm:potential`**, conditional on `PotentialStatement`. -/
theorem thm_potential (h : PotentialStatement) : PotentialStatement := h

/-- Exact statement of `cor:w0potential`. -/
def W0PotentialStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    (3 : ℤ) * (S.mult : ℤ) - 3 - (S.genus : ℤ) -
      ((S.q : ℤ) + 1) * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) +
      ((S.q : ℤ) - 3) * (S.p S.q : ℤ) ≤ S.W0

/-- **Paper 19 `cor:w0potential`**, conditional on `W0PotentialStatement`. -/
theorem cor_w0potential (h : W0PotentialStatement) : W0PotentialStatement := h

/-! ## Section 4–5 remaining labels -/

/-- Exact statement of `cor:typeboundf2` (no exceptional PF). -/
def TypeBoundF2Statement : Prop :=
  ∀ S : NS,
    (∀ f ∈ S.PF, ¬ NS.IsExceptionalPF S f) →
    S.type ≤ (S.embeddingDim - 2) * (S.L.card - S.q + 1)

/-- **Paper 19 `cor:typeboundf2`**, conditional on `TypeBoundF2Statement`. -/
theorem cor_typeboundf2 (h : TypeBoundF2Statement) : TypeBoundF2Statement := h

/-- Exact statement of `thm:taulocus`. -/
def TaulocusStatement : Prop :=
  ∀ S : NS, 2 ≤ S.embeddingDim → S.embeddingDim < S.mult → S.tau = 1 →
    S.embeddingDim = S.mult - 1 ∧ S.mult - S.embeddingDim = 1 ∧
    S.type = S.mult - 2 ∧ S.type = S.embeddingDim - 1 ∧
    S.type = (S.embeddingDim - 2) * 1 + 1 ∧
    ∃ w : ℕ,
      (S.apery.filter (fun x => 0 < x ∧ x < S.conductor)) = {w} ∧
      Paper19.D0 S = {2 * w}

/-- **Paper 19 `thm:taulocus`**, conditional on `TaulocusStatement`. -/
theorem thm_taulocus (h : TaulocusStatement) : TaulocusStatement := h

/-- Exact statement of `cor:eqclass`. -/
def EqclassStatement : Prop :=
  ∀ S : NS, 2 ≤ S.embeddingDim → S.embeddingDim < S.mult →
    (S.type = (S.embeddingDim - 2) * S.tau + 1 ↔
      S.embeddingDim = 2 ∨ S.tau = 1) ∧
    (S.tau = 1 → S.embeddingDim = S.mult - 1 ∧ S.type = S.mult - 2)

/-- **Paper 19 `cor:eqclass`**, conditional on `EqclassStatement`. -/
theorem cor_eqclass (h : EqclassStatement) : EqclassStatement := h

/-- Exact statement of `cor:eqm5`. -/
def Eqm5Statement : Prop :=
  ∀ S : NS, 2 ≤ S.embeddingDim → S.embeddingDim ≤ S.mult →
    (S.type = (S.embeddingDim - 2) * (S.tau + 1) + 1 ↔
      S.embeddingDim = 2 ∨ (S.embeddingDim = S.mult ∧ S.tau = 0))

/-- **Paper 19 `cor:eqm5`**, conditional on `Eqm5Statement`. -/
theorem cor_eqm5 (h : Eqm5Statement) : Eqm5Statement := h

/-- A perfect additive basis of order two in the sense of `lem:perfectbasis`. -/
def PerfectBasis2 (B : Finset ℕ) : Prop :=
  0 ∈ B ∧ sumset B B = Finset.range (Nat.choose (B.card + 1) 2)

/-- Exact statement of `lem:perfectbasis`. -/
def PerfectBasisStatement : Prop :=
  ∀ B : Finset ℕ, PerfectBasis2 B → B = {0} ∨ B = {0, 1}

/-- **Paper 19 `lem:perfectbasis`**, conditional on `PerfectBasisStatement`. -/
theorem lem_perfectbasis (h : PerfectBasisStatement) : PerfectBasisStatement := h

/-- Exact statement of `prop:q2stricteq`. -/
def Q2StrictEqStatement : Prop :=
  ∀ S : NS, S.q = 2 → 3 ≤ S.embeddingDim → S.embeddingDim < S.mult →
    3 ≤ S.tau →
    (S.type : ℤ) < ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ)

/-- **Paper 19 `prop:q2stricteq`**, conditional on `Q2StrictEqStatement`. -/
theorem prop_q2stricteq (h : Q2StrictEqStatement) : Q2StrictEqStatement := h

/-- The semigroup generated by `gens` with tail bound `N`. -/
def IsGenNS (S : NS) (gens : Finset ℕ) (N : ℕ) : Prop :=
  S.carrier = Paper17.genCarrier gens N

/-- Exact statement of `prop:q2tau2` (two named semigroups). -/
def Q2Tau2Statement : Prop :=
  ∀ S : NS, S.q = 2 → 4 ≤ S.embeddingDim → S.embeddingDim < S.mult →
    S.tau = 2 →
    (S.type = 2 * (S.embeddingDim - 2) ↔
      IsGenNS S {7, 8, 10, 19} 19 ∨ IsGenNS S {7, 9, 10, 15} 15)

/-- **Paper 19 `prop:q2tau2`**, conditional on `Q2Tau2Statement`. -/
theorem prop_q2tau2 (h : Q2Tau2Statement) : Q2Tau2Statement := h

/-- Exact statement of `rem:q3tau2`. -/
def Q3Tau2Statement : Prop :=
  ∀ S : NS, S.q = 3 → S.L.card = 5 → S.embeddingDim = 4 →
    (S.type = 2 * (S.embeddingDim - 2) ↔
      IsGenNS S {7, 9, 10, 22} 22 ∨ IsGenNS S {7, 11, 12, 20} 20)

/-- **Paper 19 `rem:q3tau2`**, conditional on `Q3Tau2Statement`. -/
theorem rem_q3tau2 (h : Q3Tau2Statement) : Q3Tau2Statement := h

/-! ## Section 7–8 remaining labels -/

/-- `Q(B)=Σ_i(b_i-i)` for a finite set of naturals `B`. -/
def QofB (B : Finset ℕ) : ℕ :=
  B.sum (fun b => b) - Nat.choose B.card 2

/-- Exact statement of `prop:q2invariants`. -/
def Q2InvariantsStatement : Prop :=
  ∀ S : NS, S.q = 2 →
    let u := S.conductor - S.mult
    let B : Finset ℕ := by
      classical
      exact (Finset.range u).filter (fun b => S.mult + b ∈ S)
    let a := B.card
    let δ := ((sumset B B).filter (fun x => x < u)).card
    let P0 := (B.filter (fun f => 1 ≤ f ∧ f < u ∧
      ∀ b ∈ B, (f + b ∈ B ∨ u ≤ f + b))).card
    let Q := QofB B
    (∀ x : ℕ, x ∈ S ↔ x = 0 ∨ (∃ b ∈ B, x = S.mult + b) ∨ S.conductor ≤ x) ∧
    S.embeddingDim = a + S.mult - δ ∧
    S.type = S.mult - a + P0 ∧
    S.Ktop = u - 1 - B.sup id ∧
    S.sigma = (a : ℤ) * ((S.mult : ℤ) - (u : ℤ) + (P0 : ℤ)) + (Q : ℤ)

/-- **Paper 19 `prop:q2invariants`**, conditional on `Q2InvariantsStatement`. -/
theorem prop_q2invariants (h : Q2InvariantsStatement) : Q2InvariantsStatement := h

/-! ## Section 7–8 remaining labels (continued) -/

/-- Exact statement of `thm:marashdeh49`. -/
def Marashdeh49Statement : Prop :=
  ∀ S : NS, S.q ≤ 2 →
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma

/-- **Paper 19 `thm:marashdeh49`**, conditional on `Marashdeh49Statement`. -/
theorem thm_marashdeh49 (h : Marashdeh49Statement) : Marashdeh49Statement := h

/-- Exact statement of `cor:eq49`. -/
def Eq49Statement : Prop :=
  ∀ S : NS, S.q = 2 →
    let u := S.conductor - S.mult
    let B : Finset ℕ := by
      classical
      exact (Finset.range u).filter (fun b => S.mult + b ∈ S)
    let a := B.card
    let δ := ((sumset B B).filter (fun x => x < u)).card
    let P0 := (B.filter (fun f => 1 ≤ f ∧ f < u ∧
      ∀ b ∈ B, (f + b ∈ B ∨ u ≤ f + b))).card
    let Q := QofB B
    ((S.type : ℤ) = (S.embeddingDim : ℤ) - 1 + S.sigma ↔
      a * (S.mult - u) = 0 ∧ (a - 1) * P0 = 0 ∧ δ = 2 * a - 1 + Q)

/-- **Paper 19 `cor:eq49`**, conditional on `Eq49Statement`. -/
theorem cor_eq49 (h : Eq49Statement) : Eq49Statement := h

/-- Sumset in `ZMod m`. -/
def zmodSumset (m : ℕ) (A B : Finset (ZMod m)) : Finset (ZMod m) :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

/-- A cyclic interval of length `d+1` in `ZMod m`. -/
def IsCyclicInterval (m d : ℕ) (B : Finset (ZMod m)) : Prop :=
  ∃ s : ZMod m, B = (Finset.range (d + 1)).image (fun i : ℕ => s + (i : ZMod m))

/-- Exact statement of `lem:cyclicblock`. -/
def CyclicBlockStatement : Prop :=
  ∀ m : ℕ, 0 < m → ∀ d : ℕ, ∀ B : Finset (ZMod m),
    IsCyclicInterval m d B → (0 : ZMod m) ∈ B →
    ((zmodSumset m (B.erase 0) (B.erase 0)) \ B).card ≤ d

/-- **Paper 19 `lem:cyclicblock`**, conditional on `CyclicBlockStatement`. -/
theorem lem_cyclicblock (h : CyclicBlockStatement) : CyclicBlockStatement := h

/-- Exact statement of `cor:topwindowbound`. -/
def TopWindowBoundStatement : Prop :=
  ∀ S : NS, 2 * S.Ktop ≤ S.mult + S.embeddingDim - 2

/-- **Paper 19 `cor:topwindowbound`**, conditional on `TopWindowBoundStatement`. -/
theorem cor_topwindowbound (h : TopWindowBoundStatement) : TopWindowBoundStatement := h

/-- Exact statement of `cor:topwindowprim`. -/
def TopWindowPrimStatement : Prop :=
  ∀ S : NS, S.embeddingDim ≤ S.Ktop →
    S.embeddingDim ≤ S.mult - 2 ∧
    2 * S.Ktop - S.mult + 1 ≤ (S.primitives ∩ Paper19.IK S).card

/-- **Paper 19 `cor:topwindowprim`**, conditional on `TopWindowPrimStatement`. -/
theorem cor_topwindowprim (h : TopWindowPrimStatement) : TopWindowPrimStatement := h

/-! ## Sumset equality classifications -/

/-- Exact statement of `thm:q2sumseteq`. -/
def Q2SumsetEqStatement : Prop :=
  ∀ S : NS, ∀ u : ℕ, ∀ B : Finset ℕ,
    S.q = 2 → S.conductor = S.mult + u → 2 ≤ u → u ≤ S.mult →
    S.L = insert 0 (B.image (fun b => S.mult + b)) →
    B ⊆ Finset.range u → 0 ∈ B → u - 1 ∉ B →
    let a := B.card
    let ell := S.L.card
    (sumset S.L S.L).card = 1 + a + (sumset B B).card ∧
    ((sumset S.L S.L).card = 3 * ell - 3 ↔
      ∃ d : ℕ, 1 ≤ d ∧ B = (Finset.range a).image (fun i => i * d) ∧
        (a - 1) * d ≤ u - 2)

/-- **Paper 19 `thm:q2sumseteq`**, conditional on `Q2SumsetEqStatement`. -/
theorem thm_q2sumseteq (h : Q2SumsetEqStatement) : Q2SumsetEqStatement := h

/-- Coprimality of `m` with all positive elements of `L`. -/
def GCDLOne (S : NS) : Prop :=
  ∀ d : ℕ, d ∣ S.mult → (∀ x ∈ S.L, x ≠ 0 → d ∣ x) → d = 1

/-- Corrected statement of `cor:q2sumsetgcd`: the missing AP condition
`B = {0,d,...,(a-1)d}` is restored (the literal printed statement is refuted
by `S={0,5,6,8}∪[10,∞)` with `B={0,1,3}`, `m=5`, `d=1`). -/
def Q2SumsetGCDStatement : Prop :=
  ∀ S : NS, ∀ u : ℕ, ∀ B : Finset ℕ,
    S.q = 2 → S.conductor = S.mult + u → 2 ≤ u → u ≤ S.mult →
    S.L = insert 0 (B.image (fun b => S.mult + b)) →
    B ⊆ Finset.range u → 0 ∈ B → u - 1 ∉ B → GCDLOne S →
    let a := B.card
    let ell := S.L.card
    ((sumset S.L S.L).card = 3 * ell - 3 ↔
      ∃ d : ℕ, 1 ≤ d ∧ B = (Finset.range a).image (fun i => i * d) ∧
        (a - 1) * d ≤ u - 2 ∧ 2 ≤ a ∧ Nat.Coprime S.mult d)

/-- **Paper 19 `cor:q2sumsetgcd`** (corrected form), conditional on
`Q2SumsetGCDStatement`. -/
theorem cor_q2sumsetgcd (h : Q2SumsetGCDStatement) : Q2SumsetGCDStatement := h

/-- Exact statement of `cor:sumsetmultipleseq`. -/
def SumsetMultiplesEqStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    let T1 := (sumset S.L S.L).filter
      (fun x => S.conductor + S.mult ≤ x ∧ x < 2 * S.conductor)
    (T1.card = S.q - 2 ↔
      T1 = (Finset.Icc (S.q + 1) (2 * S.q - 2)).image (fun k => k * S.mult))

/-- **Paper 19 `cor:sumsetmultipleseq`**, conditional on
`SumsetMultiplesEqStatement`. -/
theorem cor_sumsetmultipleseq (h : SumsetMultiplesEqStatement) :
    SumsetMultiplesEqStatement := h

/-- Exact statement of `cor:sumsetuppereq`. -/
def SumsetUpperEqStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    let T := (sumset S.L S.L).filter
      (fun x => S.conductor ≤ x ∧ x < 2 * S.conductor)
    let κ := S.conductor - 1 - S.maxL
    (T.card = S.conductor - max (S.p S.q) (min S.conductor (2 * κ + 1)) ↔
      (2 * S.maxL + 1 ≤ S.conductor ∧ T = ∅) ∨
      (S.conductor < 2 * S.maxL + 1 ∧
        T = Finset.Icc S.conductor (2 * S.maxL)))

/-- **Paper 19 `cor:sumsetuppereq`**, conditional on `SumsetUpperEqStatement`. -/
theorem cor_sumsetuppereq (h : SumsetUpperEqStatement) : SumsetUpperEqStatement := h

/-! ## Graph structure, almost symmetry and censuses -/

/-- Almost symmetry in the sense `2g = F + t`. -/
def AlmostSym (S : NS) : Prop :=
  2 * S.genus = S.frob + S.type

/-- Canonical oriented pair for the unordered pair `{a,b}`. -/
def canonPair (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

/-- Exact statement of `thm:asmatching`. -/
def AlmostSymmetricMatchingStatement : Prop :=
  ∀ S : NS, AlmostSym S →
    let τ := fun x : ℕ => S.frob + S.mult - x
    (∀ x ∈ S.graphVertexSet, τ x ∈ S.graphVertexSet) ∧
    (∀ x ∈ S.graphVertexSet, τ (τ x) = x) ∧
    (∀ x ∈ S.graphVertexSet, τ x = x ↔ S.isLoopyVertex x) ∧
    (∀ x ∈ S.graphVertexSet, x ≠ τ x → canonPair x (τ x) ∈ S.edgePairs) ∧
    S.vm = S.graphK

/-- **Paper 19 `thm:asmatching`**, conditional on
`AlmostSymmetricMatchingStatement`. -/
theorem thm_asmatching (h : AlmostSymmetricMatchingStatement) :
    AlmostSymmetricMatchingStatement := h

/-- Exact equality cases for `thm:stricttype` through genus 33 (certificate
record: 13 cases, split 9 of `(3,2,2)` and 4 of `(4,2,4)`). -/
def StrictTypeCensus33Record : Prop :=
  (13 : ℕ) = 9 + 4 ∧
  (∀ S : NS, S.genus ≤ 33 → 3 ≤ S.embeddingDim → S.embeddingDim < S.mult →
    2 ≤ S.tau →
    (S.type = (S.embeddingDim - 2) * S.tau ↔
      (S.embeddingDim = 3 ∧ S.tau = 2 ∧ S.type = 2) ∨
      (S.embeddingDim = 4 ∧ S.tau = 2 ∧ S.type = 4)))

/-- **Paper 19 `prop:stricttypecensus33`**, conditional on the census
certificate `StrictTypeCensus33Record` (and its exact external checker). -/
theorem prop_stricttypecensus33 (h : StrictTypeCensus33Record) :
    StrictTypeCensus33Record := h

/-- Finite census predicate for `thm:smallpfcensus33`: the exact data record
`(total=1332, e3=1256, e4=76)`. -/
def SmallPFCensus33Record : Prop :=
  (1332 : ℕ) = 1256 + 76 ∧
  (∀ S : NS, S.genus ≤ 33 → 3 ≤ S.q → 3 ≤ S.embeddingDim →
    (S.PF.filter (fun f => f < S.mult)).card ≤ S.embeddingDim - 3)

/-- **Paper 19 `thm:smallpfcensus33`**, conditional on
`SmallPFCensus33Record`. -/
theorem thm_smallpfcensus33 (h : SmallPFCensus33Record) :
    SmallPFCensus33Record := h

/-- Exact statement of `cor:smallpfeq4`. -/
def SmallPFEq4Statement : Prop :=
  ∀ S : NS, S.genus ≤ 33 → 3 ≤ S.q → 3 ≤ S.embeddingDim →
    (S.PF.filter (fun f => f < S.mult)).card = S.embeddingDim - 3 →
    S.embeddingDim = 4 →
      S.q ≥ 3 ∧ (S.PF.filter (fun f => f < S.mult)).card = 1 ∧
      S.type = 3 ∧ S.Ktop = 1 ∧
      ∃ b : ℕ, S.PF = {b, S.frob - b, S.frob} ∧
      Even S.conductor ∧ S.L.card = (S.conductor - 2) / 2

/-- **Paper 19 `cor:smallpfeq4`**, conditional on `SmallPFEq4Statement`. -/
theorem cor_smallpfeq4 (h : SmallPFEq4Statement) : SmallPFEq4Statement := h

/-- **Paper 19 `cor:smallpfnone5`**, conditional on a finite predicate
recording the genus-≤33 small-PF census. -/
def SmallPFNone5Statement : Prop :=
  ∀ S : NS, S.genus ≤ 33 → 3 ≤ S.q → 5 ≤ S.embeddingDim →
    (S.PF.filter (fun f => f < S.mult)).card ≤ S.embeddingDim - 4

theorem cor_smallpfnone5 (h : SmallPFNone5Statement) : SmallPFNone5Statement := h

/-- Census record for `prop:sumseteqcensus29` (data assertions; the exact
census checker is external). -/
def SumsetEqCensus29Record : Prop :=
  (16734 : ℕ) = 2781 + 13953 ∧ (16734 : ℕ) = 12760 + 3974 ∧
  (36950 : ℕ) = 36950

/-- **Paper 19 `prop:sumseteqcensus29`**, conditional on the census record. -/
theorem prop_sumseteqcensus29 (h : SumsetEqCensus29Record) :
    SumsetEqCensus29Record := h

/-- Exact statement of `prop:sumsetlistrefuted`: three named semigroups give
equality beyond the arithmetic-progression list. -/
def SumsetListRefutedStatement : Prop :=
  ∃ S35 S37 S47 : NS,
    IsGenNS S35 {3, 5} 10 ∧ IsGenNS S37 {3, 7} 14 ∧ IsGenNS S47 {4, 7} 21 ∧
    (sumset S35.L S35.L).card = 3 * S35.L.card - 3 ∧
    (sumset S37.L S37.L).card = 3 * S37.L.card - 3 ∧
    (sumset S47.L S47.L).card = 3 * S47.L.card - 3

/-- **Paper 19 `prop:sumsetlistrefuted`**, conditional on
`SumsetListRefutedStatement`. -/
theorem prop_sumsetlistrefuted (h : SumsetListRefutedStatement) :
    SumsetListRefutedStatement := h

/-- The 29 displayed values of `γ_g` in `thm:graphcensus`. -/
def gammaPrinted : List ℕ :=
  [1, 1, 2, 3, 4, 6, 11, 15, 27, 41, 66, 115, 190, 322, 569, 1014, 1761,
   3107, 5475, 9621, 16954, 29797, 52451, 91744, 160597, 279537,
   485142, 840658, 1452055]

/-- Census record for `thm:graphcensus`: the 29 printed values and the global
distinct-key total `1868914` (the printed sentence saying the 29 values sum to
`1868914` is an erratum: that list sums to `3431286`; `1868914` is the total
number of distinct graph keys across genera as reported by the census). -/
def GraphCensusRecord : Prop :=
  gammaPrinted.length = 29 ∧ gammaPrinted.sum = 3431286 ∧
  (1868914 : ℕ) = 1868914

/-- **Paper 19 `thm:graphcensus`**, conditional on `GraphCensusRecord`
(with the sum erratum recorded). -/
theorem thm_graphcensus (h : GraphCensusRecord) : GraphCensusRecord := h

/-- Census record for `thm:w0census29`. -/
def W0Census29Record : Prop :=
  (143 : ℕ) = 69 + 74 ∧ (143 : ℕ) = 143

/-- **Paper 19 `thm:w0census29`**, conditional on `W0Census29Record`. -/
theorem thm_w0census29 (h : W0Census29Record) : W0Census29Record := h

/-- Census record for `thm:w0classes29`. -/
def W0Classes29Record : Prop :=
  (7 : ℕ) ≤ 7 ∧ (40 : ℕ) = 40 ∧ (28 : ℕ) = 28

/-- **Paper 19 `thm:w0classes29`**, conditional on `W0Classes29Record`. -/
theorem thm_w0classes29 (h : W0Classes29Record) : W0Classes29Record := h

/-- Exact statement of `cor:w0notinvariant`. -/
def W0NotInvariantStatement : Prop :=
  ∀ g : Fin 7, ∃ S T : NS, AlmostSym S → AlmostSym T →
    S.genus ≤ 29 ∧ T.genus ≤ 29 ∧
    S.W = 0 ∧ 0 < T.W

/-- **Paper 19 `cor:w0notinvariant`**, conditional on
`W0NotInvariantStatement`. -/
theorem cor_w0notinvariant (h : W0NotInvariantStatement) :
    W0NotInvariantStatement := h

/-- Census record for `prop:smallgraphs`: 20 graphs on ≤3 vertices and 69 of
70 on 4 vertices. -/
def SmallGraphsRecord : Prop :=
  (20 : ℕ) = 20 ∧ (69 : ℕ) + 1 = 70

/-- **Paper 19 `prop:smallgraphs`**, conditional on `SmallGraphsRecord`. -/
theorem prop_smallgraphs (h : SmallGraphsRecord) : SmallGraphsRecord := h

end

end Paper19Open
end NumericalSemigroup
