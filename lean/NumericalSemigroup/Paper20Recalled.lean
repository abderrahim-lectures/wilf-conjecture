import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper13Sparse
import NumericalSemigroup.Paper13Case1
import NumericalSemigroup.Paper13Case2
import NumericalSemigroup.Paper13Residue
import NumericalSemigroup.Paper11Sparse2

/-!
# Paper 20: recalled results and the sparse-range wrappers

This module records the recalled statements of Section 2 and Section 3 as
explicit `Prop` hypotheses or wrappers around the existing Paper 7, 9, 11, 13
and 31 declarations.  No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## Recalled source statements as named propositions -/

/-- Recalled `thm:sparse25`: the sparse range at depths `4..25`. -/
def RecSparse25 : Prop :=
  ∀ S : NS, 4 ≤ S.q → S.q ≤ 25 → S.L.card ≤ 3 * S.q - 1 → 0 ≤ S.W

/-- Recalled `thm:sparse40`: the sparse range at depths `4..40`. -/
def RecSparse40 : Prop :=
  ∀ S : NS, 4 ≤ S.q → S.q ≤ 40 → S.L.card ≤ 3 * S.q - 1 → 0 ≤ S.W

/-- Recalled `thm:sparse2q12`: `q ≥ 12` and `|L| ≤ 2q+12`. -/
def RecSparse2q12 : Prop :=
  ∀ S : NS, 12 ≤ S.q → S.L.card ≤ 2 * S.q + 12 → 0 ≤ S.W

/-- Recalled `thm:case1` (Paper 13 Theorem 6.1) in the paper's statement. -/
def RecCase1 : Prop :=
  ∀ S : NS, S.W < 0 → 26 ≤ S.q →
    (Paper13.largeDeficitSet S).card = 1 →
    D S ≤ S.mult * Delta S / (S.q + Delta S)

/-- Recalled `thm:case2` (Paper 13 Theorem 6.2) in the paper's statement. -/
def RecCase2 : Prop :=
  ∀ S : NS, S.W < 0 → 26 ≤ S.q →
    2 ≤ (Paper13.largeDeficitSet S).card →
    Paper13.a2 S < S.q - 2 * (S.q - Paper13.a1 S) - 2 →
    D S ≤ S.mult * Delta S / (S.q + Delta S)

/-- Recalled `lem:partner` (Paper `wilf-counterexample-obstructions`, Lemma 4.2). -/
def RecPartner : Prop :=
  ∀ S : NS,
    let Lset := Paper13.largeDeficitSet S
    let k := Lset.card
    let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Lset, deficit S r
    D S ≤ Nat.choose (k + 1) 2 +
      ∑ u ∈ Lset,
        if S.q - deficit S u = 1 then sigma
        else sigma / (S.q - deficit S u - 1)

/-! ## Recalled theorems -/

/-- Recalled `thm:depth3`: `W₀ ≥ 0` at depth at most three (Eliahou--Fromentin
Theorem 1.3; the depth-three case is the explicit `Paper7.RecQ3W0Nonneg`). -/
theorem thm_depth3 (h3 : Paper7.RecQ3W0Nonneg) (S : NS) (hq : S.q ≤ 3) :
    0 ≤ S.W0 :=
  Paper11.prop_depth3 h3 S hq

/-- Recalled `thm:eliahou`: `e ≥ m/3` implies `W ≥ 0`. -/
theorem thm_eliahou (hE : Paper31.RecEliahou) (S : NS)
    (he : 3 * S.embeddingDim ≥ S.mult) : 0 ≤ S.W :=
  hE S he

/-- Recalled `prop:kliem`: the five partial conditions of Delgado--Eliahou--
Fromentin Theorem 1.1. -/
theorem prop_kliem (hK : Paper31.RecKliem) (S : NS)
    (hcond : S.embeddingDim ≤ 3 ∨ S.conductor ≤ 3 * S.mult ∨
      3 * S.embeddingDim ≥ S.mult ∨ S.L.card ≤ 12 ∨ S.mult ≤ 19) :
    0 ≤ S.W :=
  hK S hcond

/-- Recalled `thm:svorayn`: at most four left primitives implies `W ≥ 0`. -/
theorem thm_svorayn (hS : Paper31.RecSvoray) (S : NS)
    (hn : S.Pleft.card ≤ 4) : 0 ≤ S.W :=
  hS S hn

/-- Recalled `thm:sparse25`, as an explicit hypothesis wrapper. -/
theorem thm_sparse25 (h : RecSparse25) (S : NS) (hq4 : 4 ≤ S.q)
    (hq25 : S.q ≤ 25) (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  h S hq4 hq25 hL

/-- Recalled `thm:sparse40`, as an explicit hypothesis wrapper. -/
theorem thm_sparse40 (h : RecSparse40) (S : NS) (hq4 : 4 ≤ S.q)
    (hq40 : S.q ≤ 40) (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  h S hq4 hq40 hL

/-- Recalled `thm:sparse2q12`, as an explicit hypothesis wrapper. -/
theorem thm_sparse2q12 (h : RecSparse2q12) (S : NS) (hq : 12 ≤ S.q)
    (hL : S.L.card ≤ 2 * S.q + 12) : 0 ≤ S.W :=
  h S hq hL

/-- Recalled `thm:case1`, as an explicit hypothesis wrapper. -/
theorem thm_case1 (h : RecCase1) (S : NS) (hW : S.W < 0) (hq : 26 ≤ S.q)
    (hL : (Paper13.largeDeficitSet S).card = 1) :
    D S ≤ S.mult * Delta S / (S.q + Delta S) :=
  h S hW hq hL

/-- Recalled `thm:case2`, as an explicit hypothesis wrapper. -/
theorem thm_case2 (h : RecCase2) (S : NS) (hW : S.W < 0) (hq : 26 ≤ S.q)
    (hL : 2 ≤ (Paper13.largeDeficitSet S).card)
    (hdom : Paper13.a2 S < S.q - 2 * (S.q - Paper13.a1 S) - 2) :
    D S ≤ S.mult * Delta S / (S.q + Delta S) :=
  h S hW hq hL hdom

/-! ## Discharges from the earlier paper formalization -/

/-- `RecSparse25` follows from Paper 9's finite check and Kliem. -/
theorem recSparse25_of_paper9 (hcert : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) : RecSparse25 :=
  fun S hq4 hq25 hL => Paper9.thm_sparse hcert hK S hq4 hq25 hL

/-- `RecSparse40` follows from Paper 13's finite checks and Kliem. -/
theorem recSparse40_of_paper13 (hfailtable : Paper13.FailureTableFiniteCheck)
    (hdp : Paper13.CycleDPFiniteCheck) (hcert9 : Paper9.SparseFiniteCheck)
    (hK : Paper31.RecKliem) : RecSparse40 :=
  fun S hq4 hq40 hL =>
    Paper13.thm_sparse40 hfailtable hdp hcert9 hK S hq4 hq40 hL

/-- `RecSparse2q12` follows from Paper 11's sparse finite checks, Paper 9's
finite check and the recalled Kliem/Eliahou inputs. -/
theorem recSparse2q12_of_paper11 (hcert9 : Paper9.SparseFiniteCheck)
    (hcert11 : Paper11.Sparse2FiniteCheck) (hK : Paper31.RecKliem)
    (hE : Paper31.RecEliahou) : RecSparse2q12 :=
  fun S hq hL => Paper11.thm_sparse2 hcert9 hcert11 hK hE S hq hL

/-- Paper 13's `thm:case1` with the hypotheses used in the sparse theorem
(`m ≥ 20` and `Δ ≤ 2q-1`). -/
theorem case1_of_paper13 (S : NS) (hq : 26 ≤ S.q) (hm : 20 ≤ S.mult)
    (hDelta : Delta S ≤ 2 * S.q - 1)
    (hL : (Paper13.largeDeficitSet S).card = 1) :
    D S ≤ S.mult * Delta S / (S.q + Delta S) :=
  Paper13.thm_case1 S hq hm hDelta hL

/-- Paper 13's `thm:case2` with the hypotheses used in the sparse theorem. -/
theorem case2_of_paper13 (S : NS) (hq : 26 ≤ S.q) (hm : 20 ≤ S.mult)
    (hDelta : Delta S ≤ 2 * S.q - 1)
    (hL : 2 ≤ (Paper13.largeDeficitSet S).card)
    (hdom : Paper13.a2 S < S.q - 2 * (S.q - Paper13.a1 S) - 2) :
    D S ≤ S.mult * Delta S / (S.q + Delta S) :=
  Paper13.thm_case2 S hq hm hDelta hL hdom

/-! ## Recalled pair-sum, involution, cycle and drop bounds -/

/-- Recalled `lem:pairsumbound` (proved in Paper 13). -/
theorem lem_pairsumbound (S : NS) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hum : u < S.mult)
    (hv1 : 1 ≤ v) (hvm : v < S.mult)
    (hr1 : 1 ≤ r) (hrm : r < S.mult)
    (hsum : Paper9.aperyW S u + Paper9.aperyW S v = Paper9.aperyW S r) :
    S.q - 1 ≤ Paper9.deficit S u + Paper9.deficit S v :=
  Paper13.lem_pairsumbound S hu1 hum hv1 hvm hr1 hrm hsum

/-- Recalled `cor:selfpair` (proved in Paper 13). -/
theorem cor_selfpair (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hdi : Paper9.deficit S i = Paper13.a1 S)
    (hdom : Paper13.a2 S < S.q - 2 * (S.q - Paper13.a1 S) - 2) :
    2 * i % S.mult = 0 ∧ S.mult = 2 * i ∧ i = S.mult / 2 :=
  Paper13.cor_selfpair S hi1 him hdi hdom

/-- Recalled `lem:cycle` (proved in Paper 13). -/
theorem lem_cycle (S : NS) {i : ℕ} (hi1 : 1 ≤ i) (hm : S.mult = 2 * i) :
    Paper13.selfPairCount S i ≤ S.mult / 2 - 1 :=
  Paper13.lem_cycle S hi1 hm

/-- Recalled `lem:drop` (proved in Paper 13). -/
theorem lem_drop (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A) :
    Paper13.selfPairCount S i ≤
      (Delta S - Paper9.deficit S i + Paper9.deficit S i) / (A - 1) :=
  Paper13.lem_drop S hi1 him hA hdi

/-- Recalled `lem:dropzero` (proved in Paper 13). -/
theorem lem_dropzero (S : NS) {i A : ℕ} (hi1 : 1 ≤ i) (him : i < S.mult)
    (hA : 2 ≤ A) (hdi : Paper9.deficit S i = S.q - A)
    (h2i : 2 * i % S.mult = 0) :
    Paper13.selfPairCount S i ≤
      (Delta S - Paper9.deficit S i) / (A - 1) :=
  Paper13.lem_dropzero S hi1 him hA hdi h2i

/-- Recalled `lem:partner`, as an explicit hypothesis wrapper. -/
theorem lem_partner (h : RecPartner) (S : NS) :
    let Lset := Paper13.largeDeficitSet S
    let k := Lset.card
    let sigma := ∑ r ∈ (Paper9.nonzeroResidues S) \ Lset, deficit S r
    D S ≤ Nat.choose (k + 1) 2 +
      ∑ u ∈ Lset,
        if S.q - deficit S u = 1 then sigma
        else sigma / (S.q - deficit S u - 1) :=
  h S

/-! ## Conductor truncation and the restriction proposition -/

/-- Recalled `lem:trunc` (Paper 7's conductor truncation). -/
theorem lem_trunc (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) :=
  Paper7.lem_truncation S hq

/-- Recalled `lem:truncinv` (Paper 7). -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.q = S.q - 1 ∧
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - H S ∧
    (S.L.card : ℤ) - (T.L.card : ℤ) = (H S : ℤ) ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    Paper7.n T = Paper7.n S - S.p (S.q - 1) ∧
    T.Pleft.card = S.Pleft.card - S.p (S.q - 1) :=
  Paper7.lem_truncinv S hq

/-- Recalled `lem:truncW` (Paper 7). -/
theorem lem_truncW (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    S.W0 - T.W0 =
      (S.p (S.q - 1) : ℤ) * (S.L.card : ℤ) +
        ((S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) - 1) * (H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (S.p (S.q - 1) : ℤ) ∧
    S.W - T.W =
      (S.embeddingDim : ℤ) * (H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * (T.L.card : ℤ) :=
  Paper7.lem_truncW S hq

/-- Recalled `prop:restriction` (Paper 11 Proposition 7.1), with the explicit
depth-three hypothesis and the project's `IsMinimalCounterexample` predicate. -/
theorem prop_restriction (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    h S = S.mult - 1 - S.p S.q - S.alpha S.q ∧
      H S = h S + 1 ∧
      (S.embeddingDim < S.q →
        (S.q : ℤ) * (S.alpha S.q : ℤ) >
          (S.embeddingDim : ℤ) * ((S.Pleft.card : ℤ) - 1)) := by
  have hres := Paper11.prop_restriction h3 S hmin
  refine ⟨hres.1, hres.2.1, hres.2.2⟩

end

end Paper20
end NumericalSemigroup
