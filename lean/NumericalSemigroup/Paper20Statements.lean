import NumericalSemigroup.Paper20Core
import NumericalSemigroup.Paper20Recalled
import NumericalSemigroup.Paper20Dominance
import NumericalSemigroup.Paper20Mid
import NumericalSemigroup.Paper20PQ1

/-!
# Paper 20: Section 4--9 statement predicates and composite corollaries

Each finite-layer or unproved general label is recorded as an explicit named
`Prop` and a compiled theorem wrapper.  No axiom or `sorry` is introduced.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper20

noncomputable section

/-! ## Core general statement obligations -/

/-- Exact statement of `thm:sparseall`. -/
def SparseAllStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q → S.L.card ≤ 3 * S.q - 1 → 0 ≤ S.W

/-- **Theorem `thm:sparseall`**, conditional on its explicit statement. -/
theorem thm_sparseall (h : SparseAllStatement) (S : NS)
    (hq : 2 ≤ S.q) (hL : S.L.card ≤ 3 * S.q - 1) : 0 ≤ S.W :=
  h S hq hL

/-- Corollary `cor:sparselower`, derived from `thm_sparseall` and depth three. -/
theorem cor_sparselower (h3 : Paper7.RecQ3W0Nonneg) (hsp : SparseAllStatement)
    (S : NS) (hW : S.W < 0) : 4 ≤ S.q ∧ 3 * S.q ≤ S.L.card := by
  have hq3 : ¬ S.q ≤ 3 := by
    intro hqle
    have hW0 := thm_depth3 h3 S hqle
    have hLq : (S.q : ℤ) ≤ S.L.card := by exact_mod_cast Paper9.q_le_L_card S
    have hpq : 0 ≤ (S.p S.q : ℤ) := by positivity
    have hqeq := S.wilf_eq_pq_add_W0
    have : 0 ≤ S.W := by nlinarith
    omega
  have hq4 : 4 ≤ S.q := by omega
  refine ⟨hq4, ?_⟩
  by_contra hlt
  have hnonneg : 0 ≤ S.W := hsp S (by omega) (by omega)
  omega

/-- Exact statement of `lem:partition`. -/
def LemPartitionStatement : Prop :=
  ∀ (t s : ℕ) (lam : List ℕ),
    40 ≤ t → s ≤ 19 →
    lam.Pairwise (· ≥ ·) → lam.sum = t + s →
    (∀ x ∈ lam, 0 < x ∧ x ≤ t) →
    (11 ≤ Paper11.Pt t lam →
      ∃ u μ : ℕ, ∃ mu : List ℕ,
        u ≤ 2 ∧ lam = (t - u) :: mu ∧ mu.sum = s + u ∧
        10 ≤ mu.countP (fun x => decide (u ≤ x))) ∧
    (∀ u : ℕ, ∀ mu : List ℕ,
      t > 2 * s → u ≤ 2 → lam = (t - u) :: mu → mu.sum = s + u →
      10 ≤ mu.countP (fun x => decide (u ≤ x)) →
      Paper11.Pt t lam = 1 + mu.countP (fun x => decide (u ≤ x)))

/-- **Lemma `lem:partition`**, as an explicit statement obligation. -/
theorem lem_partition (h : LemPartitionStatement) : LemPartitionStatement := h

/-! ## Boundary theorems -/

/-- Exact finite-layer statement of `thm:boundary2q18`. -/
def Boundary2q18Statement : Prop :=
  ∀ S : NS, 12 ≤ S.q → S.L.card ≤ 2 * S.q + 18 → 0 ≤ S.W

/-- **Theorem `thm:boundary2q18`**, conditional on its finite certificate. -/
theorem thm_boundary2q18 (h : Boundary2q18Statement) (S : NS)
    (hq : 12 ≤ S.q) (hL : S.L.card ≤ 2 * S.q + 18) : 0 ≤ S.W :=
  h S hq hL

/-- Exact finite-layer statement of `thm:boundary2q13`. -/
def Boundary2q13Statement : Prop :=
  ∀ S : NS, 10 ≤ S.q → S.L.card ≤ 2 * S.q + 13 → 0 ≤ S.W

/-- **Theorem `thm:boundary2q13`**, conditional on its finite certificate. -/
theorem thm_boundary2q13 (h : Boundary2q13Statement) (S : NS)
    (hq : 10 ≤ S.q) (hL : S.L.card ≤ 2 * S.q + 13) : 0 ≤ S.W :=
  h S hq hL

/-- Exact finite-layer statement of `thm:completion2q25`. -/
def Completion2q25Statement : Prop :=
  ∀ S : NS, 26 ≤ S.q → S.L.card ≤ 2 * S.q + 25 → 0 ≤ S.W

/-- **Theorem `thm:completion2q25`**, conditional on its finite certificate. -/
theorem thm_completion2q25 (h : Completion2q25Statement) (S : NS)
    (hq : 26 ≤ S.q) (hL : S.L.card ≤ 2 * S.q + 25) : 0 ≤ S.W :=
  h S hq hL

/-! ## Dominance-failing boundary -/

/-- Exact statement of `thm:order3`. -/
def Order3Statement : Prop :=
  ∀ S : NS, 9 ≤ S.q → S.mult = 21 →
    Paper9.semigroupDeficitPartition S =
      (S.q - 1) :: (S.q - 2) :: 2 :: 2 :: [1, 1, 1, 1, 1] →
    D S ≤ 14 ∧ (42 : ℤ) + (S.rho : ℤ) ≤ S.W

/-- **Theorem `thm:order3`**, as an explicit statement obligation. -/
theorem thm_order3 (h : Order3Statement) (S : NS) (hq : 9 ≤ S.q)
    (hm : S.mult = 21)
    (hlam : Paper9.semigroupDeficitPartition S =
      (S.q - 1) :: (S.q - 2) :: 2 :: 2 :: [1, 1, 1, 1, 1]) :
    D S ≤ 14 ∧ (42 : ℤ) + (S.rho : ℤ) ≤ S.W :=
  h S hq hm hlam

/-- Exact statement of `thm:dom3q6`. -/
def Dom3q6Statement : Prop :=
  ∀ S : NS, 26 ≤ S.q → S.L.card ≤ 3 * S.q + 6 → 0 ≤ S.W

/-- **Theorem `thm:dom3q6`**, conditional on its finite certificate. -/
theorem thm_dom3q6 (h : Dom3q6Statement) (S : NS) (hq : 26 ≤ S.q)
    (hL : S.L.card ≤ 3 * S.q + 6) : 0 ≤ S.W :=
  h S hq hL

/-- Corollary `cor:domfrontier`, derived from `thm:dom3q6`. -/
theorem cor_domfrontier (h : Dom3q6Statement) (S : NS) (hW : S.W < 0)
    (hq : 26 ≤ S.q) : 3 * S.q + 7 ≤ S.L.card := by
  by_contra hlt
  have hnonneg : 0 ≤ S.W := h S hq (by omega)
  omega

/-- Exact statement of `thm:closureclosed`. -/
def ClosureClosedStatement : Prop :=
  ∀ S : NS, 2 ≤ S.mult →
    let Lset := Paper13.largeDeficitSet S
    let k := Lset.card
    let a2 := ((Paper9.nonzeroResidues S).filter (fun r => r ∉ Lset)).sup
      (fun r => Paper9.deficit S r)
    2 * a2 < S.q - 1 →
    (∀ r ∈ Lset, ∀ s ∈ Lset, S.q + a2 + 2 < Paper9.deficit S r + Paper9.deficit S s) →
    ∃ d : ℕ, d = k + 1 ∧ d ∣ S.mult ∧
      S.mult - S.mult / d - 1 ≥ D S ∧
      (∀ C : ℕ, S.L.card = 2 * S.q + C →
        (S.mult / d : ℤ) * ((C : ℤ) - ((d : ℤ) - 2) * (S.q : ℤ)) +
          2 * (S.q : ℤ) + (C : ℤ) ≤ S.W)

/-- **Theorem `thm:closureclosed`**, as an explicit statement obligation. -/
theorem thm_closureclosed (h : ClosureClosedStatement) : ClosureClosedStatement := h

/-- Exact statement of `thm:dom7q7`. -/
def Dom7q7Statement : Prop :=
  ∀ S : NS, 41 ≤ S.q →
    (2 ≤ (Paper13.largeDeficitSet S).card ∧
      Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2) →
    S.L.card ≤ (7 * S.q - 7) / 2 → 0 ≤ S.W

/-- **Theorem `thm:dom7q7`**, conditional on its finite certificate. -/
theorem thm_dom7q7 (h : Dom7q7Statement) (S : NS) (hq : 41 ≤ S.q)
    (hdom : 2 ≤ (Paper13.largeDeficitSet S).card ∧
      Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2)
    (hL : S.L.card ≤ (7 * S.q - 7) / 2) : 0 ≤ S.W :=
  h S hq hdom hL

/-- Corollary `cor:dom7q7`, derived from `thm:dom7q7`. -/
theorem cor_dom7q7 (h : Dom7q7Statement) (S : NS) (hW : S.W < 0)
    (hq : 41 ≤ S.q)
    (hdom : 2 ≤ (Paper13.largeDeficitSet S).card ∧
      Paper13.a2 S ≤ 2 * (S.q - Paper13.a1 S) + 2) :
    (7 * S.q - 5) / 2 ≤ S.L.card := by
  by_contra hlt
  have hnonneg : 0 ≤ S.W := h S hq hdom (by omega)
  omega

/-- Exact statement of `thm:domq41`. -/
def Domq41Statement : Prop :=
  ∀ S : NS, S.q = 41 → S.L.card ≤ 141 → 0 ≤ S.W

/-- **Theorem `thm:domq41`**, conditional on its finite certificate. -/
theorem thm_domq41 (h : Domq41Statement) : Domq41Statement := h

/-- Exact statement of `thm:domq42_50`. -/
def Domq4250Statement : Prop :=
  ∀ S : NS, 42 ≤ S.q → S.q ≤ 50 → S.L.card ≤ 3 * S.q + 17 → 0 ≤ S.W

/-- **Theorem `thm:domq42_50`**, conditional on its finite certificate. -/
theorem thm_domq42_50 (h : Domq4250Statement) : Domq4250Statement := h

/-! ## Small depths -/

/-- Exact statement of `thm:smallq45`. -/
def Smallq45Statement : Prop :=
  ∀ S : NS, S.q = 4 ∨ S.q = 5 → S.L.card ≤ 19 → 0 ≤ S.W

/-- **Theorem `thm:smallq45`**, conditional on its finite certificate. -/
theorem thm_smallq45 (h : Smallq45Statement) : Smallq45Statement := h

/-- Exact statement of `thm:smallq69`. -/
def Smallq69Statement : Prop :=
  ∀ S : NS,
    (S.q = 6 ∨ S.q = 7 ∨ S.q = 8 ∨ S.q = 9) →
    S.L.card ≤ (if S.q = 6 then 20 else if S.q = 7 then 22
      else if S.q = 8 then 28 else 29) → 0 ≤ S.W

/-- **Theorem `thm:smallq69`**, conditional on its finite certificate. -/
theorem thm_smallq69 (h : Smallq69Statement) : Smallq69Statement := h

/-- Exact statement of `thm:frontier1018`. -/
def Frontier1018Statement : Prop :=
  ∀ S : NS, 10 ≤ S.q → S.q ≤ 18 →
    S.L.card ≤ (if S.q = 10 then 44 else if S.q = 11 then 47
      else if S.q = 12 then 51 else if S.q = 13 then 52
      else if S.q = 14 then 55 else if S.q = 15 then 58
      else if S.q = 16 then 61 else if S.q = 17 then 64 else 67) →
    0 ≤ S.W

/-- **Theorem `thm:frontier1018`**, conditional on its finite certificate. -/
theorem thm_frontier1018 (h : Frontier1018Statement) : Frontier1018Statement := h

/-- Exact statement of `thm:smallnext`: the fourteen listed layers. -/
def SmallnextStatement : Prop :=
  ∀ S : NS,
    (S.q = 5 ∧ S.L.card = 21) ∨ (S.q = 6 ∧ S.L.card = 22) ∨
    (S.q = 7 ∧ S.L.card = 24) ∨ (S.q = 8 ∧ S.L.card = 30) ∨
    (S.q = 9 ∧ S.L.card = 31) ∨ (S.q = 10 ∧ S.L.card = 42) ∨
    (S.q = 11 ∧ S.L.card = 45) ∨ (S.q = 12 ∧ S.L.card = 49) ∨
    (S.q = 13 ∧ S.L.card = 50) ∨ (S.q = 14 ∧ S.L.card = 53) ∨
    (S.q = 15 ∧ S.L.card = 56) ∨ (S.q = 16 ∧ S.L.card = 59) ∨
    (S.q = 17 ∧ S.L.card = 62) ∨ (S.q = 18 ∧ S.L.card = 65) →
    0 ≤ S.W

/-- **Theorem `thm:smallnext`**, conditional on its finite certificate. -/
theorem thm_smallnext (h : SmallnextStatement) : SmallnextStatement := h

/-- Exact statement of `thm:smallq59`. -/
def Smallq59Statement : Prop :=
  ∀ S : NS,
    (S.q = 5 ∧ S.L.card ≤ 21) ∨
    (S.q = 6 ∧ S.L.card ≤ 27) ∨ (S.q = 7 ∧ S.L.card ≤ 31) ∨
    (S.q = 8 ∧ S.L.card ≤ 35) ∨ (S.q = 9 ∧ S.L.card ≤ 39) →
    0 ≤ S.W

/-- **Theorem `thm:smallq59`**, conditional on its finite certificate. -/
theorem thm_smallq59 (h : Smallq59Statement) : Smallq59Statement := h

/-- Exact statement of `thm:smallv8`. -/
def Smallv8Statement : Prop :=
  ∀ S : NS, 6 ≤ S.q → S.q ≤ 18 →
    S.L.card ≤ (if S.q = 6 then 25 else if S.q = 7 then 27
      else if S.q = 8 then 33 else if S.q = 9 then 34
      else if S.q = 10 then 44 else if S.q = 11 then 47
      else if S.q = 12 then 51 else if S.q = 13 then 53
      else if S.q = 14 then 56 else if S.q = 15 then 59
      else if S.q = 16 then 62 else if S.q = 17 then 65 else 68) →
    0 ≤ S.W

/-- **Theorem `thm:smallv8`**, conditional on its finite certificate. -/
theorem thm_smallv8 (h : Smallv8Statement) : Smallv8Statement := h

/-- Exact statement of `thm:smallv9`. -/
def Smallv9Statement : Prop :=
  ∀ S : NS, 10 ≤ S.q → S.q ≤ 18 →
    S.L.card ≤ (if S.q = 10 then 45 else if S.q = 11 then 48
      else if S.q = 12 then 52 else if S.q = 13 then 53
      else if S.q = 14 then 56 else if S.q = 15 then 59
      else if S.q = 16 then 62 else if S.q = 17 then 65 else 68) →
    0 ≤ S.W

/-- **Theorem `thm:smallv9`**, conditional on its finite certificate. -/
theorem thm_smallv9 (h : Smallv9Statement) : Smallv9Statement := h

/-- Two consecutive layers in one depth. -/
def pairsRange (q a b : ℕ) : List (ℕ × ℕ) :=
  (List.range (b + 1 - a)).map (fun i => (q, a + i))

/-- The 73 layers of `thm:completionlayers18`. -/
def completionLayers18List : List (ℕ × ℕ) :=
  [(5, 22), (5, 23), (6, 22), (6, 23), (6, 24), (7, 24), (7, 25), (7, 26),
   (8, 30), (8, 31), (8, 32), (9, 31), (9, 32), (9, 33),
   (10, 42), (10, 43), (10, 44), (11, 45), (11, 46), (11, 47),
   (12, 49), (12, 50), (12, 51)] ++
  pairsRange 13 50 56 ++ pairsRange 14 54 62 ++ pairsRange 15 57 65 ++
  pairsRange 16 60 68 ++ pairsRange 17 63 70 ++ pairsRange 18 66 73

/-- Exact statement of `thm:completionlayers18`. -/
def Completionlayers18Statement : Prop :=
  ∀ S : NS, (S.q, S.L.card) ∈ completionLayers18List → 0 ≤ S.W

/-- **Theorem `thm:completionlayers18`**, conditional on its finite certificate. -/
theorem thm_completionlayers18 (h : Completionlayers18Statement) :
    Completionlayers18Statement := h

/-- The table `C_q` of `cor:smallfrontier`. -/
def smallFrontierC : ℕ → ℕ
  | 4 => 12 | 5 => 13 | 6 => 15 | 7 => 17 | 8 => 19 | 9 => 21
  | 10 => 25 | 11 => 26 | 12 => 28 | 13 => 30 | 14 => 34 | 15 => 35
  | 16 => 36 | 17 => 36 | 18 => 37 | 19 => 52 | 20 => 52 | 21 => 52
  | 22 => 52 | 23 => 52 | 24 => 52 | 25 => 52
  | _ => 0

/-- Exact finite statement of the depth `4..18` part of `cor:smallfrontier`. -/
def Smallfrontier18Statement : Prop :=
  ∀ S : NS, 4 ≤ S.q → S.q ≤ 18 →
    S.L.card ≤ 2 * S.q + smallFrontierC S.q → 0 ≤ S.W

/-- **Corollary `cor:smallfrontier`**, combining the finite depth `4..18`
certificate with `thm:mid2q52` for depths `19..25`. -/
theorem cor_smallfrontier (h18 : Smallfrontier18Statement)
    (hmid : Mid2q52Statement) (S : NS) (hq4 : 4 ≤ S.q) (hq25 : S.q ≤ 25)
    (hL : S.L.card ≤ 2 * S.q + smallFrontierC S.q) : 0 ≤ S.W := by
  by_cases hq18 : S.q ≤ 18
  · exact h18 S hq4 hq18 hL
  · have hq19 : 19 ≤ S.q := by omega
    have hC : smallFrontierC S.q = 52 := by
      have : S.q = 19 ∨ S.q = 20 ∨ S.q = 21 ∨ S.q = 22 ∨ S.q = 23 ∨
          S.q = 24 ∨ S.q = 25 := by omega
      interval_cases S.q <;> rfl
    rw [hC] at hL
    exact hmid S hq19 hq25 hL

/-- Corollary `cor:allL19`, combining depth three, the two small-depth
certificates and `thm:sparseall`. -/
theorem cor_allL19 (h3 : Paper7.RecQ3W0Nonneg) (h45 : Smallq45Statement)
    (h69 : Smallq69Statement) (hsp : SparseAllStatement) (S : NS)
    (hL : S.L.card ≤ 19) : 0 ≤ S.W := by
  by_cases hq3 : S.q ≤ 3
  · have hW0 := thm_depth3 h3 S hq3
    have hLq : (S.q : ℤ) ≤ S.L.card := by exact_mod_cast Paper9.q_le_L_card S
    have hpq : 0 ≤ (S.p S.q : ℤ) := by positivity
    have hqeq := S.wilf_eq_pq_add_W0
    have : 0 ≤ S.W := by nlinarith
    exact this
  · have hq4 : 4 ≤ S.q := by omega
    by_cases hq45 : S.q = 4 ∨ S.q = 5
    · exact h45 S hq45 hL
    · by_cases hq6 : S.q = 6
      · have h69' : S.q = 6 ∨ S.q = 7 ∨ S.q = 8 ∨ S.q = 9 := by omega
        have hbound : S.L.card ≤ (if S.q = 6 then 20 else if S.q = 7 then 22
            else if S.q = 8 then 28 else 29) := by
          rw [hq6]
          norm_num
          omega
        exact h69 S h69' hbound
      · have hq7 : 7 ≤ S.q := by omega
        exact hsp S (by omega) (by omega)

/-! ## Middle / large-C statements -/

/-- Exact statement of `thm:largeC`. -/
def LargeCStatement : Prop :=
  ∀ S : NS, 26 ≤ S.q → S.L.card ≤ 2 * S.q + 50 → 0 ≤ S.W

/-- **Theorem `thm:largeC`**, conditional on its finite certificate. -/
theorem thm_largeC (h : LargeCStatement) (S : NS) (hq : 26 ≤ S.q)
    (hL : S.L.card ≤ 2 * S.q + 50) : 0 ≤ S.W :=
  h S hq hL

/-- Corollary `cor:Cfrontier`, derived from `thm:largeC`. -/
theorem cor_Cfrontier (h : LargeCStatement) (S : NS) (hW : S.W < 0)
    (hq : 26 ≤ S.q) : 2 * S.q + 51 ≤ S.L.card := by
  by_contra hlt
  have hnonneg : 0 ≤ S.W := h S hq (by omega)
  omega

/-! ## The `p_q = 1` branch -/

/-- Exact statement of `thm:pq1frontier`. -/
def Pq1FrontierStatement : Prop :=
  ∀ S : NS, S.q = 26 → S.mult = 21 → S.L.card = 88 →
    (Paper9.positiveDeficitResidues S).card = 17 → 0 ≤ S.W

/-- **Theorem `thm:pq1frontier`**, conditional on its finite certificate. -/
theorem thm_pq1frontier (h : Pq1FrontierStatement) : Pq1FrontierStatement := h

/-- Corollary `cor:pq1sparse`, derived from the stronger `thm:largeC` bound. -/
theorem cor_pq1sparse (h : LargeCStatement) (S : NS) (hW : S.W < 0)
    (hpq : S.p S.q = 1) (hq : 26 ≤ S.q) : 2 * S.q + 46 ≤ S.L.card := by
  have hstrong := cor_Cfrontier h S hW hq
  omega

/-! ## Statement obligations for the remaining Section 5--8 lemmas -/

/-- Exact statement of `lem:cosetcycle`. -/
def CosetCycleStatement : Prop :=
  ∀ S : NS, S.q = S.q →
    ∀ (H : AddSubgroup (ZMod S.mult)), 2 ≤ Nat.card H →
      (∀ t u v : ℕ, 1 ≤ t → t < S.mult → 1 ≤ u → u < S.mult →
        1 ≤ v → v < S.mult →
        Paper9.aperyW S t = Paper9.aperyW S u + Paper9.aperyW S v →
        (u : ZMod S.mult) ∈ H ∨ (v : ZMod S.mult) ∈ H) →
      D S ≤ S.mult - S.mult / Nat.card H - 1

/-- **Lemma `lem:cosetcycle`**, as an explicit statement obligation. -/
theorem lem_cosetcycle (h : CosetCycleStatement) : CosetCycleStatement := h

/-- Exact statement of `lem:k2top`. -/
def K2TopStatement : Prop :=
  ∀ S : NS,
    let lam := Paper9.semigroupDeficitPartition S
    let A := S.q - Paper13.maxPart lam
    let t1 := S.q - 2 * A - 2
    (∀ i : ℕ, 1 ≤ i → i < S.mult →
      Paper9.deficit S i = Paper13.maxPart lam →
      lam.count (Paper13.maxPart lam) = 1 →
      0 < t1 → Paper13.secondPart lam < t1 →
      2 * i % S.mult = 0 ∧ S.mult = 2 * i ∧ i = S.mult / 2) ∧
    (∀ i j : ℕ, 1 ≤ i → i < S.mult → 1 ≤ j → j < S.mult → i ≠ j →
      Paper9.deficit S i = S.q - A →
      Paper9.deficit S j = Paper13.secondPart lam →
      let A2 := S.q - Paper13.secondPart lam
      let t2 := S.q - 2 * A2 - 2
      0 < t1 → 0 < t2 →
      (∀ x ∈ lam, x = Paper13.maxPart lam ∨ x = Paper13.secondPart lam ∨
        x < min t1 t2) →
      (2 * i % S.mult = 0 ∨
        (2 * i % S.mult = j ∧ Paper13.secondPart lam ≥ t1)) ∧
      (2 * j % S.mult = 0 ∨
        (2 * j % S.mult = i ∧ Paper13.maxPart lam ≥ t2))) ∧
    (∀ i j : ℕ, 1 ≤ i → i < S.mult → 1 ≤ j → j < S.mult → i ≠ j →
      Paper9.deficit S i = Paper13.maxPart lam →
      Paper9.deficit S j = Paper13.maxPart lam →
      0 < t1 →
      (∀ x ∈ lam, x = Paper13.maxPart lam ∨ x < t1) →
      (2 * i % S.mult = 0 ∨ 2 * i % S.mult = i ∨ 2 * i % S.mult = j) ∧
      (2 * j % S.mult = 0 ∨ 2 * j % S.mult = i ∨ 2 * j % S.mult = j))

/-- **Lemma `lem:k2top`**, as an explicit statement obligation. -/
theorem lem_k2top (h : K2TopStatement) : K2TopStatement := h

/-- Admissible source-pair occurrences among a list of part occurrences,
counting a part with itself, with any target in `0 :: mu`. -/
def pssCount (q : ℕ) (mu : List ℕ) : ℕ :=
  (Paper9.pairOccurrences mu).countP (fun g =>
    (0 :: mu).any (fun c => Paper9.sparseAdmissible q g.1 g.2.1 c g.2.2))

/-- Exact statement of `lem:p3torsion` with `m = 3k` and the top two deficits
at the distinct residues `k` and `2k`. -/
def P3TorsionStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q → ∀ k : ℕ, S.mult = 3 * k → 1 ≤ k →
    let lam := Paper9.semigroupDeficitPartition S
    let l1 := Paper13.maxPart lam
    let l2 := Paper13.secondPart lam
    ((Paper9.deficit S k = l1 ∧ Paper9.deficit S (2 * k) = l2) ∨
      (Paper9.deficit S k = l2 ∧ Paper9.deficit S (2 * k) = l1)) →
    D S ≤ 2 * (k - 1) + 1 + pssCount S.q ((lam.erase l1).erase l2)

/-- **Lemma `lem:p3torsion`**, as an explicit statement obligation. -/
theorem lem_p3torsion (h : P3TorsionStatement) : P3TorsionStatement := h

/-- Common hypotheses of `lem:resdoubling` and `lem:resdoublezero`. -/
def ResDoublingHyp (S : NS) (q u i0 : ℕ) : Prop :=
  let lam := Paper9.semigroupDeficitPartition S
  S.q = q ∧ 1 ≤ i0 ∧ i0 < S.mult ∧
    Paper13.maxPart lam = q - 1 - u ∧ lam.count (q - 1 - u) = 1 ∧
    Paper9.deficit S i0 = q - 1 - u ∧
    q - 1 - u > Paper13.secondPart lam ∧
    2 * Paper13.secondPart lam < q - 1 ∧
    q - 1 > Paper13.secondPart lam + 2 * u + 3

/-- Exact statement of `lem:resdoubling`. -/
def ResDoublingStatement : Prop :=
  ∀ S : NS, ∀ q u i0 : ℕ, ResDoublingHyp S q u i0 →
    (∀ t a b : ℕ, 1 ≤ t → t < S.mult → 1 ≤ a → a < S.mult →
      1 ≤ b → b < S.mult →
      Paper9.aperyW S t = Paper9.aperyW S a + Paper9.aperyW S b →
      a = i0 ∨ b = i0) ∧
    2 * i0 % S.mult = 0

/-- **Lemma `lem:resdoubling`**, as an explicit statement obligation. -/
theorem lem_resdoubling (h : ResDoublingStatement) : ResDoublingStatement := h

/-- Exact statement of `lem:resdoublezero`. -/
def ResDoubleZeroStatement : Prop :=
  ∀ S : NS, ∀ q u i0 : ℕ, ResDoublingHyp S q u i0 →
    2 * i0 % S.mult = 0 →
      2 ∣ S.mult ∧ i0 = S.mult / 2 ∧ D S ≤ S.mult / 2 - 1

/-- **Lemma `lem:resdoublezero`**, as an explicit statement obligation. -/
theorem lem_resdoublezero (h : ResDoubleZeroStatement) :
    ResDoubleZeroStatement := h


/-- Exact arithmetic record of `rem:valleylevel`. -/
def ValleylevelRecord : Prop :=
  (Paper9.Ppos 41 [39, 39, 2, 2, 1, 1, 1, 1, 1] = 4) ∧
  (Paper9.Pany 41 [39, 39, 2, 2, 1, 1, 1, 1, 1] = 14) ∧
  (((20 * 87 : ℤ) - 14 * 128) = -52)

/-- **Remark `rem:valleylevel`**, conditional on its exact arithmetic record. -/
theorem rem_valleylevel (h : ValleylevelRecord) : ValleylevelRecord := h

/-- Exact arithmetic record of `rem:completionnew33`. -/
def Completionnew33Record : Prop :=
  completionLayers18List.length = 73 ∧
    (completionLayers18List.filter (fun p =>
      (p.1 = 5 ∨ p.1 = 13 ∨ 14 ≤ p.1) ∧
      (p.1 ≠ 13 ∨ p.2 ≥ 54) ∧ (p.1 ≠ 14 ∨ p.2 ≥ 57) ∧
      (p.1 ≠ 15 ∨ p.2 ≥ 60) ∧ (p.1 ≠ 16 ∨ p.2 ≥ 63) ∧
      (p.1 ≠ 17 ∨ p.2 ≥ 66) ∧ (p.1 ≠ 18 ∨ p.2 ≥ 69))).length = 33

/-- **Remark `rem:completionnew33`**, conditional on its exact arithmetic
record (73 layers, 33 new). -/
theorem rem_completionnew33 (h : Completionnew33Record) :
    Completionnew33Record := h

/-- Exact arithmetic record of `rem:completionopen421`. -/
def Completionopen421Record : Prop :=
  (403 : ℕ) = 229 + 174 ∧ (229 : ℕ) ≤ 403 ∧ (15234 : ℕ) = 15234

/-- **Remark `rem:completionopen421`**, conditional on its open-layer record. -/
theorem rem_completionopen421 (h : Completionopen421Record) :
    Completionopen421Record := h

/-- **Remark `rem:pq1formal`**: the algebraic consequences of `p_q = 1` and
the arithmetic checking of the formal frontier signature. -/
theorem rem_pq1formal :
    (∀ S : NS, 2 ≤ S.q → S.p S.q = 1 →
      S.embeddingDim = S.Pleft.card + 1 ∧
      (S.embeddingDim : ℤ) * ((S.Pleft.card : ℤ) - 1) =
        (S.Pleft.card : ℤ) ^ 2 - 1) ∧
    (2 * (88 - 18 + 1) ≥ 5 * 18 ∧
      26 * 2 > 5 ^ 2 - 1 ∧
      26 * 2 > (5 + 1) * (5 - 1) ∧
      88 = 2 * 26 + 36 ∧ 88 - 18 = 70) := by
  refine ⟨?_, ?_⟩
  · intro S hq hpq
    exact Paper20PQ1.rem_pq1formal_identities S hq hpq
  · norm_num

/-- The valence-level arithmetic record can be decided by exact kernel
computation. -/
theorem rem_valleylevel_proof : ValleylevelRecord := by
  unfold ValleylevelRecord
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · norm_num


/-- The `rem:completionnew33` arithmetic record is decided exactly. -/
theorem rem_completionnew33_proof : Completionnew33Record := by
  unfold Completionnew33Record
  decide

/-- The `rem:completionopen421` arithmetic record is checked numerically. -/
theorem rem_completionopen421_proof : Completionopen421Record := by
  unfold Completionopen421Record
  norm_num


/-- The piecewise lower bound of `cor:frontier`. -/
def frontierLowerBound (q : ℕ) : ℕ :=
  if q = 4 then 21 else if q = 5 then 24 else if q = 6 then 28
  else if q = 7 then 32 else if q = 8 then 36 else if q = 9 then 40
  else if q = 10 then 46 else if q = 11 then 49 else if q = 12 then 53
  else if q = 13 then 57 else if q = 14 then 63 else if q = 15 then 66
  else if q = 16 then 69 else if q = 17 then 71 else if q = 18 then 74
  else if 19 ≤ q ∧ q ≤ 25 then 2 * q + 53
  else if 26 ≤ q ∧ q ≤ 40 then 2 * q + 51
  else if q = 41 then 142
  else if 42 ≤ q ∧ q ≤ 50 then 3 * q + 18
  else 3 * q + 7

/-- Exact statement of `cor:frontier`. -/
def CorFrontierStatement : Prop :=
  ∀ S : NS, S.W < 0 → frontierLowerBound S.q ≤ S.L.card

/-- **Corollary `cor:frontier`**, as an explicit statement obligation combining
the small-depth, middle-depth, large-C and dominance frontier theorems. -/
theorem cor_frontier (h : CorFrontierStatement) : CorFrontierStatement := h

end

end Paper20
end NumericalSemigroup
