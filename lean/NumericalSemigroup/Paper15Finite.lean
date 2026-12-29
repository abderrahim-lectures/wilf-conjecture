import NumericalSemigroup.Paper15Search
/-!
# Paper 15: finite signature tables and empty-search bridges

`EnumerationFiniteCheck` is the exact finite claim behind Table 1.
`SearchOutcomeFiniteCheck` adds the exact node/leaf totals and the zero
valid/found claims of Table 2.  They are ordinary `Prop` definitions, not
axioms.  The theorems below are conditional on their explicitly supplied
instances; all semantic consequences are proved unconditionally from them.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## Signatures and rows (`def:signature`) -/

/-- A row of the pair `(q,L₀)`: its signature has depth `q` and satisfies
(N1)--(N5) for the supplied remainder. -/
def IsRow (q L0 : ℕ) (sig : Sig) (rho : ℕ) : Prop :=
  sig.q = q ∧ RowArith L0 sig rho

/-- A signature of `(q,L₀)` has some remainder making it a row. -/
def IsSignature (q L0 : ℕ) (sig : Sig) : Prop :=
  ∃ rho : ℕ, IsRow q L0 sig rho

lemma isRow_of_N1toN5At (S : NS) (hq : 4 ≤ S.q)
    (h : N1toN5At S hq) : IsRow S.q S.L.card (ofNS S) S.rho :=
  ⟨rfl, rowArith_of_N1toN5At S hq h⟩

lemma isSignature_of_N1toN5At (S : NS) (hq : 4 ≤ S.q)
    (h : N1toN5At S hq) : IsSignature S.q S.L.card (ofNS S) :=
  ⟨S.rho, isRow_of_N1toN5At S hq h⟩

/-! ## Exact data in Tables 1 and 2 -/

/-- All numerical data attached to one cell.  `maxM = none` is the table's
`--` entry for an empty row list. -/
structure CellStats where
  rows : ℕ
  signatures : ℕ
  maxM : Option ℕ
  primitiveChoices : ℕ
  nodes : ℕ
  leaves : ℕ
  deriving DecidableEq

/-- The fifteen rows of Table 1 together with the search totals of Table 2.
Zero-row cells also have zero choices, nodes, and leaves. -/
def cellStats (q L : ℕ) : Option CellStats :=
  if q = 5 then
    if L = 15 then some ⟨0, 0, none, 0, 0, 0⟩
    else if L = 16 then some ⟨45, 6, some 22, 4860504, 2373348, 2142776⟩
    else if L = 17 then some ⟨290, 40, some 24, 33689986, 17625599, 15924484⟩
    else if L = 18 then some ⟨996, 132, some 29, 422942293, 183976932, 168751693⟩
    else if L = 19 then some ⟨2834, 337, some 32, 4690009722, 1685294745, 1544699516⟩
    else if L = 20 then some ⟨6265, 668, some 37, 38964500979, 14796485969, 13638282237⟩
    else none
  else if q = 6 then
    if L = 18 then some ⟨0, 0, none, 0, 0, 0⟩
    else if L = 19 then some ⟨0, 0, none, 0, 0, 0⟩
    else if L = 20 then some ⟨0, 0, none, 0, 0, 0⟩
    else if L = 21 then some ⟨50, 7, some 21, 2023272, 664184, 580554⟩
    else if L = 22 then some ⟨593, 88, some 25, 55782948, 15040232, 13472033⟩
    else if L = 23 then some ⟨1673, 227, some 28, 275875705, 72049734, 65693604⟩
    else if L = 24 then some ⟨4074, 495, some 31, 1626689274, 506838196, 470374282⟩
    else if L = 25 then some ⟨8802, 947, some 34, 9918854605, 2724285391, 2538324337⟩
    else if L = 26 then some ⟨18008, 1733, some 37, 52732462237, 13023130250, 12141901236⟩
    else none
  else none

/-- Membership in the fifteen-cell union of Theorem `thm:empty`. -/
def InFifteenCell (q L : ℕ) : Prop := (cellStats q L).isSome

lemma inFifteenCell_iff (q L : ℕ) :
    InFifteenCell q L ↔
      (q = 5 ∧ 15 ≤ L ∧ L ≤ 20) ∨ (q = 6 ∧ 18 ≤ L ∧ L ≤ 26) := by
  by_cases hq5 : q = 5
  · subst q
    simp only [InFifteenCell, cellStats]
    split_ifs <;> simp_all <;> omega
  · by_cases hq6 : q = 6
    · subst q
      simp only [InFifteenCell, cellStats]
      split_ifs <;> simp_all <;> omega
    · simp [InFifteenCell, cellStats, hq5, hq6]

/-- A supplied finite list for each cell. -/
abbrev RowLists := ℕ → ℕ → List (Sig × ℕ)

/-- Product of choices for the remaining primitive residues.  Starting with
`fuel = q-2` and `j = 2`, this processes `p₂,...,p_{q-1},p_q`. -/
def choiceProduct (sig : Sig) : ℕ → ℕ → ℕ → ℕ
  | 0, rem, _ => Nat.choose rem sig.pq
  | fuel + 1, rem, j =>
      Nat.choose rem (sig.p j) * choiceProduct sig fuel (rem - sig.p j) (j + 1)

/-- Number of primitive-residue choices before closure pruning, exactly the
product used for Table 1. -/
def primitiveChoices (sig : Sig) (rho : ℕ) : ℕ :=
  Nat.choose (sig.m - 1 - rho) (sig.a 1) *
    choiceProduct sig (sig.q - 2) (sig.m - 1 - sig.a 1) 2

/-- Total primitive choices in a row list. -/
def totalPrimitiveChoices (rows : List (Sig × ℕ)) : ℕ :=
  (rows.map (fun r => primitiveChoices r.1 r.2)).sum

/-- Number of distinct signatures in a row list. -/
noncomputable def distinctSignatureCount (rows : List (Sig × ℕ)) : ℕ := by
  classical
  exact (rows.map Prod.fst).toFinset.card

/-- The maximum-multiplicity column, including the empty-list `--` case. -/
def MaxMultiplicity (rows : List (Sig × ℕ)) : Option ℕ → Prop
  | none => rows = []
  | some M => (∀ r ∈ rows, r.1.m ≤ M) ∧ ∃ r ∈ rows, r.1.m = M

/-- **Exact finite bridge for `prop:enumeration`.**  The supplied lists are
noduplicate, their members are precisely the rows of the fifteen cells, and
all four Table 1 columns have the stated values. -/
def EnumerationFiniteCheck (rows : RowLists) : Prop :=
  (∀ q L, (rows q L).Nodup) ∧
  (∀ q L sig rho, (sig, rho) ∈ rows q L ↔
    InFifteenCell q L ∧ IsRow q L sig rho) ∧
  (∀ q L st, cellStats q L = some st →
    (rows q L).length = st.rows ∧
    distinctSignatureCount (rows q L) = st.signatures ∧
    MaxMultiplicity (rows q L) st.maxM ∧
    totalPrimitiveChoices (rows q L) = st.primitiveChoices)

/-- **Lemma `prop:enumeration`, conditional on the exact finite check.** -/
theorem prop_enumeration (rows : RowLists) (hcheck : EnumerationFiniteCheck rows) :
    (∀ q L sig rho, (sig, rho) ∈ rows q L ↔
      InFifteenCell q L ∧ IsRow q L sig rho) ∧
    (∀ q L st, cellStats q L = some st →
      (rows q L).length = st.rows ∧
      distinctSignatureCount (rows q L) = st.signatures ∧
      MaxMultiplicity (rows q L) st.maxM ∧
      totalPrimitiveChoices (rows q L) = st.primitiveChoices) :=
  ⟨hcheck.2.1, hcheck.2.2⟩

/-- Node/leaf counters supplied by the exact search implementation. -/
abbrev SearchCounter := Sig → ℕ → ℕ → ℕ

/-- **Exact finite bridge for `prop:searchoutcome`.**  Besides the semantic
zero valid/found claims for every enumerated row, this includes both aggregate
search-total columns of Table 2. -/
def SearchOutcomeFiniteCheck (rows : RowLists)
    (nodes leaves : SearchCounter) : Prop :=
  (∀ q L st, cellStats q L = some st →
    ((rows q L).map (fun r => nodes r.1 r.2 L)).sum = st.nodes ∧
    ((rows q L).map (fun r => leaves r.1 r.2 L)).sum = st.leaves) ∧
  (∀ q L, InFifteenCell q L → ∀ r ∈ rows q L,
    searchValidCount r.1 r.2 L = 0 ∧ searchFoundCount r.1 r.2 L = 0)

/-- **Proposition `prop:searchoutcome`, conditional on the exact finite
search outcome.** -/
theorem prop_searchoutcome (rows : RowLists) (nodes leaves : SearchCounter)
    (hcheck : SearchOutcomeFiniteCheck rows nodes leaves) :
    (∀ q L st, cellStats q L = some st →
      ((rows q L).map (fun r => nodes r.1 r.2 L)).sum = st.nodes ∧
      ((rows q L).map (fun r => leaves r.1 r.2 L)).sum = st.leaves) ∧
    (∀ q L, InFifteenCell q L → ∀ r ∈ rows q L,
      searchValidCount r.1 r.2 L = 0 ∧ searchFoundCount r.1 r.2 L = 0) :=
  hcheck

/-! ## Semantic consequences of the two finite checks -/

/-- Enumeration plus zero valid count excludes every semigroup matching any
row in the fifteen cells. -/
theorem noRowMatch_of_checks (rows : RowLists) (nodes leaves : SearchCounter)
    (henum : EnumerationFiniteCheck rows)
    (hsearch : SearchOutcomeFiniteCheck rows nodes leaves)
    {q L0 : ℕ} (hcell : InFifteenCell q L0)
    {sig : Sig} {rho : ℕ} (hrow : IsRow q L0 sig rho) :
    ¬ ∃ S : NS, RowMatch S sig rho L0 := by
  have hmem : (sig, rho) ∈ rows q L0 := (henum.2.1 q L0 sig rho).mpr ⟨hcell, hrow⟩
  have hz := (hsearch.2 q L0 hcell (sig, rho) hmem).1
  exact (searchValidCount_eq_zero_iff sig rho L0).mp hz

/-- The claim of `cor:noN` at one cell. -/
def NoNAtCell (q L0 : ℕ) : Prop :=
  ∀ S : NS, 20 ≤ S.mult → S.q = q → S.L.card = L0 → ¬ N1toN5 S

/-- **Lemma `cor:noN`, conditional on Tables 1--2.** -/
theorem cor_noN (rows : RowLists) (nodes leaves : SearchCounter)
    (henum : EnumerationFiniteCheck rows)
    (hsearch : SearchOutcomeFiniteCheck rows nodes leaves)
    {q L0 : ℕ} (hcell : InFifteenCell q L0) : NoNAtCell q L0 := by
  intro S hm hqS hL hN
  obtain ⟨hq, hAt⟩ := hN
  have hmS : RowMatch S (ofNS S) S.rho S.L.card := rowMatch_of_N1toN5At S hq hAt
  have hcellS : InFifteenCell S.q S.L.card := by simpa [hqS, hL] using hcell
  have hrowS : IsRow S.q S.L.card (ofNS S) S.rho := ⟨rfl, hmS.arith⟩
  exact noRowMatch_of_checks rows nodes leaves henum hsearch hcellS hrowS ⟨S, hmS⟩

/-- **Theorem `thm:empty`, conditional on Tables 1--2.** -/
theorem thm_empty (rows : RowLists) (nodes leaves : SearchCounter)
    (henum : EnumerationFiniteCheck rows)
    (hsearch : SearchOutcomeFiniteCheck rows nodes leaves)
    {q L0 : ℕ} (hcell : InFifteenCell q L0)
    (S : NS) (hqS : S.q = q) (hL : S.L.card = L0) : ¬ N1toN5 S := by
  intro hN
  obtain ⟨hq, hAt⟩ := hN
  exact cor_noN rows nodes leaves henum hsearch hcell S hAt.2.1 hqS hL ⟨hq, hAt⟩

/-- The paper's explicit interval formulation of `thm:empty`. -/
theorem thm_empty_interval (rows : RowLists) (nodes leaves : SearchCounter)
    (henum : EnumerationFiniteCheck rows)
    (hsearch : SearchOutcomeFiniteCheck rows nodes leaves)
    {q L0 : ℕ}
    (hcell : (q = 5 ∧ 15 ≤ L0 ∧ L0 ≤ 20) ∨ (q = 6 ∧ 18 ≤ L0 ∧ L0 ≤ 26))
    (S : NS) (hqS : S.q = q) (hL : S.L.card = L0) : ¬ N1toN5 S :=
  thm_empty rows nodes leaves henum hsearch ((inFifteenCell_iff q L0).mpr hcell) S hqS hL

end

end Paper15
end NumericalSemigroup
