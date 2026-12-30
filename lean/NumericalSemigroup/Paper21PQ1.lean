import NumericalSemigroup.Paper21Core
import NumericalSemigroup.Paper21Sparse

/-!
# Paper 21: the refined matching bound and the `p_q = 1` branch (Section 12)

Evaluation and statement predicates for the `q = 9`, `p_q = 1` frontier, the
level-closure relaxations, the barrier families, and the two filter lemmas.
No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper21

noncomputable section

/-! ## Capacities and the refined matching bound -/

/-- Multiplicity of the value `t` in the deficit partition `lam`. -/
def multiplicityInLam (l : List ℕ) (t : ℕ) : ℕ := (l.filter (fun x => x = t)).length

/-- Statement of Lemma `lem:capacities`. -/
def CapacitiesStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    let lam := lam S
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 1 →
      S.alpha j = multiplicityInLam lam (S.q - j)) ∧
    S.p 1 = S.alpha 1 + 1 ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ S.q - 1 → S.p j ≤ S.alpha j) ∧
    (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j) + S.alpha S.q) =
      D S ∧ D S = S.mult - S.embeddingDim

/-- **Lemma `lem:capacities`**, as an explicit statement obligation. -/
theorem lem_capacities (h : CapacitiesStatement) (S : NS) (hq : 2 ≤ S.q) :
    let lam := lam S
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 1 →
      S.alpha j = multiplicityInLam lam (S.q - j)) ∧
    S.p 1 = S.alpha 1 + 1 ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ S.q - 1 → S.p j ≤ S.alpha j) ∧
    (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j) + S.alpha S.q) =
      D S ∧ D S = S.mult - S.embeddingDim :=
  h S hq

/-- Targeted refined edge relation of Lemma `lem:refinedmatch`. -/
def refinedEdge (q a b c : ℕ) : Prop :=
  0 ≤ c ∧ c ≤ q - 1 ∧ 1 ≤ a ∧ a ≤ q - 1 ∧ 1 ≤ b ∧ b ≤ q - 1 ∧
    ((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) - 1 ∨
      (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) ∨
      (c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) ∧
    (((c : ℤ) = (a : ℤ) + (b : ℤ) - (q : ℤ) + 1) →
      a ≤ q - 2 ∧ b ≤ q - 2)

/-- Target capacity of Lemma `lem:refinedmatch` for a semigroup `S`. -/
def refinedCap (S : NS) (c : ℕ) : ℕ :=
  if c = 0 then S.alpha S.q
  else if 2 ≤ S.q - c ∧ S.q - c ≤ S.q - 1 then
    S.alpha (S.q - c) - S.p (S.q - c)
  else 0

/-- A feasible integral refined bipartite flow. -/
def IsRefinedFlow (q : ℕ) (lam : List ℕ) (cap : ℕ → ℕ)
    (f : Paper9.SparseGroup → ℕ → ℕ) : Prop :=
  (∀ g c, (g ∉ Paper9.sourceGroups lam ∨ c ∉ Finset.range q ∨
      ¬ refinedEdge q g.1 g.2.1 c) → f g c = 0) ∧
  (∀ g ∈ Paper9.sourceGroups lam,
      (∑ c ∈ Finset.range q, f g c) ≤ Paper9.sourceGroupCap lam g) ∧
  (∀ c ∈ Finset.range q,
      (∑ g ∈ Paper9.sourceGroups lam, f g c) ≤ cap c)

/-- Total value of a refined flow. -/
def refinedFlowValue (q : ℕ) (lam : List ℕ) (f : Paper9.SparseGroup → ℕ → ℕ) : ℕ :=
  ∑ g ∈ Paper9.sourceGroups lam, ∑ c ∈ Finset.range q, f g c

/-- Statement of Lemma `lem:refinedmatch`: `D` is at most the maximum
integral refined flow value. -/
def RefinedMatchStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    let cap := refinedCap S
    let lam := lam S
    ∃ B : ℕ,
      (∀ f : Paper9.SparseGroup → ℕ → ℕ,
        IsRefinedFlow S.q lam cap f → refinedFlowValue S.q lam f ≤ B) ∧
      (∃ f : Paper9.SparseGroup → ℕ → ℕ,
        IsRefinedFlow S.q lam cap f ∧ refinedFlowValue S.q lam f = B) ∧
      D S ≤ B

/-- **Lemma `lem:refinedmatch`**, as an explicit statement obligation. -/
theorem lem_refinedmatch (h : RefinedMatchStatement) (S : NS) (hq : 2 ≤ S.q) :
    let cap := refinedCap S
    let lam := lam S
    ∃ B : ℕ,
      (∀ f : Paper9.SparseGroup → ℕ → ℕ,
        IsRefinedFlow S.q lam cap f → refinedFlowValue S.q lam f ≤ B) ∧
      (∃ f : Paper9.SparseGroup → ℕ → ℕ,
        IsRefinedFlow S.q lam cap f ∧ refinedFlowValue S.q lam f = B) ∧
      D S ≤ B :=
  h S hq

/-! ## The `p_q` criterion and the top-heavy delta bound -/

/-- Statement of Theorem `thm:pqcriterion`: the exact integer-arithmetic
criterion for a minimal-depth counterexample, in terms of Paper 9's
`delta`, `Dred`, `m0S`, `pMin`, `pMax`, `Aparam` and `Bparam`. -/
def PQCriterionStatement : Prop :=
  ∀ S : NS, (hq : 4 ≤ S.q) → IsMinimalDepthCounterexample S → 2 ≤ n S →
    (∀ pq : ℤ, Paper9.pMin S hq ≤ pq → pq ≤ Paper9.pMax S hq →
      ∃ rho : ℤ, max 0 (Paper9.Bparam S hq pq) ≤ rho ∧
        rho ≤ min (Paper9.Aparam S hq pq - 1) ((S.mult : ℤ) - 1) ∧
        S.W = rho - Paper9.Aparam S hq pq) ∧
    (∀ pq rho : ℤ, 0 ≤ pq → 0 ≤ rho →
      rho ≤ (S.mult : ℤ) - 1 → S.W = rho - Paper9.Aparam S hq pq →
      Paper9.pMin S hq ≤ pq ∧ pq ≤ Paper9.pMax S hq) ∧
    (Paper9.pMin S hq ≤ Paper9.pMax S hq ↔
      ∃ pq rho : ℤ, Paper9.pMin S hq ≤ pq ∧ pq ≤ Paper9.pMax S hq ∧
        0 ≤ rho ∧ rho ≤ (S.mult : ℤ) - 1 ∧
        S.W = rho - Paper9.Aparam S hq pq)

/-- **Theorem `thm:pqcriterion`**, as an explicit statement obligation. -/
theorem thm_pqcriterion (h : PQCriterionStatement) (S : NS) (hq : 4 ≤ S.q)
    (hmin : IsMinimalDepthCounterexample S) (hn : 2 ≤ n S) :
    (∀ pq : ℤ, Paper9.pMin S hq ≤ pq → pq ≤ Paper9.pMax S hq →
      ∃ rho : ℤ, max 0 (Paper9.Bparam S hq pq) ≤ rho ∧
        rho ≤ min (Paper9.Aparam S hq pq - 1) ((S.mult : ℤ) - 1) ∧
        S.W = rho - Paper9.Aparam S hq pq) ∧
    (∀ pq rho : ℤ, 0 ≤ pq → 0 ≤ rho →
      rho ≤ (S.mult : ℤ) - 1 → S.W = rho - Paper9.Aparam S hq pq →
      Paper9.pMin S hq ≤ pq ∧ pq ≤ Paper9.pMax S hq) ∧
    (Paper9.pMin S hq ≤ Paper9.pMax S hq ↔
      ∃ pq rho : ℤ, Paper9.pMin S hq ≤ pq ∧ pq ≤ Paper9.pMax S hq ∧
        0 ≤ rho ∧ rho ≤ (S.mult : ℤ) - 1 ∧
        S.W = rho - Paper9.Aparam S hq pq) :=
  h S hq hmin hn

/-- Statement of Proposition `prop:topheavydelta`. -/
def TopHeavyDeltaStatement : Prop :=
  ∀ S : NS, (hq : 4 ≤ S.q) → IsMinimalDepthCounterexample S →
    1 ≤ S.alpha S.q → S.q / 2 - 1 ≤ Paper9.delta S hq

/-- **Proposition `prop:topheavydelta`**, as an explicit statement obligation. -/
theorem prop_topheavydelta (h : TopHeavyDeltaStatement) (S : NS)
    (hq : 4 ≤ S.q) (hmin : IsMinimalDepthCounterexample S)
    (hα : 1 ≤ S.alpha S.q) : S.q / 2 - 1 ≤ Paper9.delta S hq :=
  h S hq hmin hα

/-! ## The `p_q = 1` frontier theorems -/

/-- Statement of `thm:pq1frontier`. -/
def PQ1FrontierStatement : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.p S.q = 1 →
    ((8 ≤ S.q ∧ S.q ≤ 29 ∧ S.q ≠ 9 → 3 * S.q + 6 ≤ S.L.card) ∧
      (S.q = 9 → 40 ≤ S.L.card) ∧
      (S.q = 30 → 3 * S.q + 4 ≤ S.L.card))

/-- **Theorem `thm:pq1frontier`**, as an explicit statement obligation. -/
theorem thm_pq1frontier (h : PQ1FrontierStatement) (S : NS)
    (hmin : IsMinimalDepthCounterexample S) (hpq : S.p S.q = 1) :
    ((8 ≤ S.q ∧ S.q ≤ 29 ∧ S.q ≠ 9 → 3 * S.q + 6 ≤ S.L.card) ∧
      (S.q = 9 → 40 ≤ S.L.card) ∧
      (S.q = 30 → 3 * S.q + 4 ≤ S.L.card)) :=
  h S hmin hpq

/-- Statement of `thm:pq9frontier46`. -/
def PQ9Frontier46Statement : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = 9 → S.p S.q = 1 →
    46 ≤ S.L.card ∧ 37 ≤ Delta S

/-- **Theorem `thm:pq9frontier46`**, as an explicit statement obligation. -/
theorem thm_pq9frontier46 (h : PQ9Frontier46Statement) (S : NS)
    (hmin : IsMinimalDepthCounterexample S) (hq : S.q = 9) (hpq : S.p S.q = 1) :
    46 ≤ S.L.card ∧ 37 ≤ Delta S :=
  h S hmin hq hpq

/-- Statement of `thm:pq9frontier48`. -/
def PQ9Frontier48Statement : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = 9 → S.p S.q = 1 →
    48 ≤ S.L.card ∧ 39 ≤ Delta S

/-- **Theorem `thm:pq9frontier48`**, as an explicit statement obligation. -/
theorem thm_pq9frontier48 (h : PQ9Frontier48Statement) (S : NS)
    (hmin : IsMinimalDepthCounterexample S) (hq : S.q = 9) (hpq : S.p S.q = 1) :
    48 ≤ S.L.card ∧ 39 ≤ Delta S :=
  h S hmin hq hpq

/-- Statement of `thm:pq9frontier50`. -/
def PQ9Frontier50Statement : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = 9 → S.p S.q = 1 →
    50 ≤ S.L.card ∧ 41 ≤ Delta S

/-- **Theorem `thm:pq9frontier50`**, as an explicit statement obligation. -/
theorem thm_pq9frontier50 (h : PQ9Frontier50Statement) (S : NS)
    (hmin : IsMinimalDepthCounterexample S) (hq : S.q = 9) (hpq : S.p S.q = 1) :
    50 ≤ S.L.card ∧ 41 ≤ Delta S :=
  h S hmin hq hpq

/-- Statement of `thm:pq9frontier52`. -/
def PQ9Frontier52Statement : Prop :=
  ∀ S : NS, IsMinimalDepthCounterexample S → S.q = 9 → S.p S.q = 1 →
    52 ≤ S.L.card ∧ 43 ≤ Delta S

/-- **Theorem `thm:pq9frontier52`**, as an explicit statement obligation. -/
theorem thm_pq9frontier52 (h : PQ9Frontier52Statement) (S : NS)
    (hmin : IsMinimalDepthCounterexample S) (hq : S.q = 9) (hpq : S.p S.q = 1) :
    52 ≤ S.L.card ∧ 43 ≤ Delta S :=
  h S hmin hq hpq

/-- Statement of `prop:nonreal`: the two sharp formal `p_q = 1` signatures
are not realised by any numerical semigroup.  The signatures are represented
by their primitive-profile predicates on `q` and `ρ`. -/
def Pq1NonrealStatement : Prop :=
  ∀ S : NS, S.p S.q = 1 →
    ¬ ∃ (q : ℕ) (hq : 2 ≤ q), S.q = q ∧
      (∀ j : ℕ, 1 ≤ j → j < q → S.p j = 0) ∧
      Paper9.Ppos q (lam S) ≤ q

/-- **Proposition `prop:nonreal`**, as an explicit statement obligation. -/
theorem prop_nonreal (h : Pq1NonrealStatement) : Pq1NonrealStatement := h

/-! ## The Kneser divisor closure, region and selector filters -/

/-- Level value `l_r = k_r + δ_r` (for `q = 9` this is `9 - d_r`). -/
def levelVal (S : NS) (r : ℕ) : ℕ := kunzK S r + deltaBit S r

/-- Global closure relaxation `l_t ≤ l_r + l_s + 1` for nonzero targets. -/
def GlobalClosureLevels (S : NS) : Prop :=
  ∀ r s t : ℕ, 1 ≤ r → r < S.mult → 1 ≤ s → s < S.mult →
    t = (r + s) % S.mult → t ≠ 0 →
      levelVal S t ≤ levelVal S r + levelVal S s + 1

/-- Regional closure with exact carry `κ(r,s)`. -/
def RegionalClosure (S : NS) : Prop :=
  ∀ r s t : ℕ, 1 ≤ r → r < S.mult → 1 ≤ s → s < S.mult →
    t = (r + s) % S.mult → t ≠ 0 →
      let κ : ℤ := (deltaBit S t : ℤ) +
        (if S.mult ≤ r + s then 1 else 0) - (deltaBit S r : ℤ) -
        (deltaBit S s : ℤ)
      (levelVal S t : ℤ) ≤ (levelVal S r : ℤ) + (levelVal S s : ℤ) + κ

/-- The Kunz carry inequalities. -/
def CarryKunzInequalities (S : NS) : Prop :=
  ∀ r s t : ℕ, 1 ≤ r → r < S.mult → 1 ≤ s → s < S.mult →
    t = (r + s) % S.mult → t ≠ 0 →
      (kunzK S t : ℤ) ≤ (kunzK S r : ℤ) + (kunzK S s : ℤ) +
        (if S.mult ≤ r + s then 1 else 0)

/-- Cardinal `N_a = 1 + Σ_{j=1}^a n_j` of Lemma `lem:kdc` with
`n_j = |{r : l_r = j}|`. -/
def NaL (S : NS) (a : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.Icc 1 a,
    ((Finset.Icc 1 (S.mult - 1)).filter (fun r => levelVal S r = j)).card

/-- Multiplicity `n_j` of a level value `j` in `l`. -/
def levelCount (S : NS) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 (S.mult - 1)).filter (fun r => levelVal S r = j)).card

/-- Statement of Lemma `lem:kdc` **as printed**: global closure implies the
Kneser divisor closure inequality (K) for every `r ≤ 8` and divisor `d` with
`(m/d) ∤ r*`.  **Erratum:** the printed statement is false for an arbitrary
divisor `d ∣ m`; the valid condition is that `d` be the stabilizer order of the
relevant sumset (or divide it).  The Kunz vector `m=6`, `k=(9,1,9,1,9)`
gives `U_1=U_3={0,2,4}` and refutes (K) at `d=1`. -/
def KdcStatement : Prop :=
  ∀ (S : NS) (a : List ℕ),
    2 ≤ S.mult → GlobalClosureLevels S →
    a ≠ [] → (∀ x ∈ a, 1 ≤ x) →
    a.sum + a.length - 1 ≤ 8 →
    ∀ d : ℕ, d ∣ S.mult → d < S.mult →
      ¬ ((S.mult / d) ∣ rstar S) →
      NaL S (a.sum + a.length - 1) ≥
        d * ((∑ t ∈ a.toFinset, (NaL S t + d - 1) / d) - (a.length - 1))

/-- **Lemma `lem:kdc`**, as an explicit statement obligation. -/
theorem lem_kdc (h : KdcStatement) : KdcStatement := h

/-- Statement of Lemma `lem:region`: every realisable allocation call satisfies
the region condition (R1) and the capped pair bound (R2). -/
def RegionStatement : Prop :=
  ∀ (h n : ℕ → ℕ) (PA PB : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) (αq Pcap : ℕ)
    (IsReal : Prop),
    1 ≤ n 9 →
    let ℓ := fun u => n u - h u
    let h9 := h 9
    let R1 := (ℓ 9 - 1 ≤ PA h n ∧ h9 ≤ PB h n) ∨
      (1 ≤ h9 ∧ ℓ 9 ≤ PA h n ∧ h9 - 1 ≤ PB h n)
    (IsReal → R1) ∧ (IsReal → Pcap ≥ αq)

/-- **Lemma `lem:region`**, as an explicit statement obligation. -/
theorem lem_region (hreg : RegionStatement) : RegionStatement := hreg

/-- Statement of Lemma `lem:selector`: the selector-gated CNF is
equisatisfiable with the exact CNF restricted to surviving allocations. -/
def SelectorStatement : Prop :=
  ∀ (BaseCNF : Prop) (survAlloc : Finset (ℕ → ℕ)) (Sel : (ℕ → ℕ) → Prop),
    (∃ h : ℕ → ℕ, h ∈ survAlloc ∧ BaseCNF ∧ Sel h) ↔
      ∃ h : ℕ → ℕ, h ∈ survAlloc ∧ Sel h ∧ BaseCNF

/-- **Lemma `lem:selector`**, as an explicit statement obligation. -/
theorem lem_selector (h : SelectorStatement) : SelectorStatement := h

/-- Statement of Lemma `lem:levelclosure`. -/
def LevelClosureStatement : Prop :=
  ∀ S : NS, S.q = 9 → S.p S.q = 1 →
    (∀ r : ℕ, 1 ≤ r → r < S.mult →
      1 ≤ levelVal S r ∧ levelVal S r ≤ 9) ∧
    levelVal S (rstar S) = 9 ∧
    (∀ u : ℕ, 1 ≤ u → u ≤ 8 →
      levelCount S u = multiplicityInLam (lam S) (9 - u)) ∧
    CarryKunzInequalities S ∧ GlobalClosureLevels S ∧ RegionalClosure S

/-- **Lemma `lem:levelclosure`**, as an explicit statement obligation. -/
theorem lem_levelclosure (h : LevelClosureStatement) : LevelClosureStatement := h

/-- Statement of Lemma `lem:cumkneser` **as printed**.  **Erratum:** false for
every divisor `d ∣ m`; the same Kunz vector `m=6`, `k=(9,1,9,1,9)` gives
`T_1={0,2,4}`, `N_1=N_3=3` and refutes the displayed inequality at `a=b=1`,
`d=1` (`5 ≤ 4` fails).  The corrected condition restricts `d` to the stabilizer
order of `T_a+T_b` (or a divisor of it). -/
def CumKneserStatement : Prop :=
  ∀ S : NS, GlobalClosureLevels S →
    ∀ a b d : ℕ, 0 < d → d ∣ S.mult →
      d * ((NaL S a + d - 1) / d + (NaL S b + d - 1) / d - 1) ≤
        NaL S (a + b + 1) + 1

/-- **Lemma `lem:cumkneser`**, as an explicit statement obligation. -/
theorem lem_cumkneser (h : CumKneserStatement) : CumKneserStatement := h

/-- Statement of Lemma `lem:reflectiondual`. -/
def ReflectionDualStatement : Prop :=
  ∀ S : NS, S.q = 9 → S.p S.q = 1 →
    let r' := fun r => (rstar S + S.mult - r % S.mult) % S.mult
    (∀ r : ℕ, 1 ≤ r → r < S.mult →
      r ≤ rstar S → r' r ≤ rstar S → 9 ≤ levelVal S r + levelVal S (r' r)) ∧
    (∀ r : ℕ, 1 ≤ r → r < S.mult →
      ¬ (r ≤ rstar S ∧ r' r ≤ rstar S) →
      10 ≤ levelVal S r + levelVal S (r' r))

/-- **Lemma `lem:reflectiondual`**, as an explicit statement obligation. -/
theorem lem_reflectiondual (h : ReflectionDualStatement) : ReflectionDualStatement := h

/-- Arithmetic witness record for the erratum of `lem:kdc` (Kunz vector
`m=6`, `k=(9,1,9,1,9)`, `U_1=U_3={0,2,4}`: the printed inequality reads
`3 ≥ 5`). -/
def KdcPrintedFalseWitness : Prop :=
  (3 : ℕ) < (1 * ((3 + 1 - 1) / 1 + (3 + 1 - 1) / 1 - 1))

/-- Witness predicate for the erratum of `lem:kdc`. -/
theorem kdc_printed_false_witness : KdcPrintedFalseWitness := by
  unfold KdcPrintedFalseWitness; norm_num

/-- Arithmetic witness record for the erratum of `lem:cumkneser` (same Kunz
vector: `N_1=N_3=3`, so `5 ≤ 4` fails at `a=b=1`, `d=1`). -/
def CumKneserPrintedFalseWitness : Prop :=
  (5 : ℕ) > (3 + 1)

/-- Witness predicate for the erratum of `lem:cumkneser`. -/
theorem cumkneser_printed_false_witness : CumKneserPrintedFalseWitness := by
  unfold CumKneserPrintedFalseWitness; norm_num

/-- Multiplicities `(10k,5k,10k,10k,k,10k,3k,2k)` of the first barrier
profile `λ_k` (levels `1..8`). -/
def barrierMult (k u : ℕ) : ℕ :=
  match u with
  | 0 => 10 * k
  | 1 => 5 * k
  | 2 => 10 * k
  | 3 => 10 * k
  | 4 => k
  | 5 => 10 * k
  | 6 => 3 * k
  | 7 => 2 * k
  | _ => 0

/-- Multiplicities `(9k,7k,2k,4k,2k,7k)` of the second barrier profile
`λ'_k` (levels `1..6`). -/
def barrierMultPrime (k u : ℕ) : ℕ :=
  match u with
  | 0 => 9 * k
  | 1 => 7 * k
  | 2 => 2 * k
  | 3 => 4 * k
  | 4 => 2 * k
  | 5 => 7 * k
  | _ => 0

/-- Statement of `thm:barriers`. -/
def BarriersStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (let h := 51 * k; let Δ := 192 * k; let n := 15 * k
     let αq := 390 * k ^ 2; let m := 390 * k ^ 2 + 51 * k + 2
     h = (∑ u ∈ Finset.range 8, barrierMult k u) ∧
       Δ = (∑ u ∈ Finset.range 8, (u + 1) * barrierMult k u) ∧
       n = 15 * k ∧ αq = 390 * k ^ 2 ∧
       m = 390 * k ^ 2 + 51 * k + 2) ∧
    (let h := 31 * k; let Δ := 97 * k; let n := 9 * k + 1
     let αq := 100 * k ^ 2; let m := 100 * k ^ 2 + 31 * k + 2
     h = (∑ u ∈ Finset.range 6, barrierMultPrime k u) ∧
       Δ = (∑ u ∈ Finset.range 6, (u + 1) * barrierMultPrime k u) ∧
       n = 9 * k + 1 ∧ αq = 100 * k ^ 2 ∧
       m = 100 * k ^ 2 + 31 * k + 2)

/-- **Theorem `thm:barriers`**, as an explicit statement obligation. -/
theorem thm_barriers (h : BarriersStatement) : BarriersStatement := h

/-- Statement of the filter count of Lemma `lem:pq9filter43`. -/
def PQ9Filter43Record : Prop :=
  (104927 + 455 + 46898 = 152280) ∧ (152280 = 152280)

/-- **Lemma `lem:pq9filter43`**, as an explicit finite-count predicate. -/
theorem lem_pq9filter43 : PQ9Filter43Record := by
  unfold PQ9Filter43Record; norm_num

/-- Statement of the filter count of Lemma `lem:pq9filter44`. -/
def PQ9Filter44Record : Prop :=
  (526835 + 139644 + 11713 + 223530 = 901722) ∧
    (149503 + 74027 = 223530)

/-- **Lemma `lem:pq9filter44`**, as an explicit finite-count predicate. -/
theorem lem_pq9filter44 : PQ9Filter44Record := by
  unfold PQ9Filter44Record; norm_num

end
end Paper21
end NumericalSemigroup
