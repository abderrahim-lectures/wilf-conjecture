import NumericalSemigroup.Paper15TypeICore
/-!
# Paper 15, Type-I finite screen bridges

The interface is the Type-I analogue of `Paper12Depth1315.DualBridge`.  A
bridge has a finite type of screen rows, a semantic map from every actual
critical Type-I counterexample to a row, and a sound Boolean checker.  Its
`Certificate` is an explicit finite `Prop`; it is not an axiom.  The six own
exclusion labels below are proved from that finite predicate and the bridge's
semantic/soundness fields.
-/

namespace NumericalSemigroup
namespace Paper15.TypeI

open NS

/-- The integer row format used by the Type-I screen (`n p1 p2 p3 al1 al2
al3 A P H delta LT L m e rho WT W0T cap4`). -/
structure Row where
  n : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  al1 : ℕ
  al2 : ℕ
  al3 : ℕ
  A : ℕ
  P : ℕ
  H : ℕ
  delta : ℕ
  LT : ℕ
  L : ℕ
  m : ℕ
  e : ℕ
  rho : ℕ
  cap4 : ℕ
  WT : ℤ
  W0T : ℤ
  deriving DecidableEq, Repr

/-- Arithmetic necessary conditions and identities of a Type-I row.  In
particular `W(S) = -1`, `P = p₄ ≥ 2`, `m > 3ρ`, and both truncation numbers
are nonnegative. -/
def Row.Valid (r : Row) : Prop :=
  r.n = r.p1 + r.p2 + r.p3 ∧ r.al1 + 1 = r.p1 ∧
  r.H = 1 + r.al1 + r.al2 + r.al3 ∧ r.delta = 2 * r.al1 + r.al2 ∧
  r.LT = 3 + r.delta ∧ r.L = r.H + r.LT ∧ r.e = r.n + r.P ∧
  r.m = r.H + r.A + r.P ∧
  (4 * r.m : ℤ) = (r.e * r.L + 1 + r.rho : ℕ) ∧
  (0 : ℤ) ≤ r.WT ∧ (0 : ℤ) ≤ r.W0T ∧
  r.WT = (r.e + r.A : ℕ) * r.LT - (3 * r.m - r.rho : ℕ) ∧
  r.W0T = r.WT - ((r.p3 + r.P + r.A : ℕ) * r.delta : ℕ) ∧
  2 ≤ r.P ∧ r.rho + 3 ≤ r.m ∧ 3 * r.rho < r.m ∧ r.A ≤ r.cap4

/-- Exact identification of a row with an actual critical Type-I semigroup. -/
def RealizesRow (S : NS) (r : Row) : Prop :=
  IsTypeIQ4Counterexample S ∧ S.W = -1 ∧
  r.n = S.Pleft.card ∧ r.p1 = S.p 1 ∧ r.p2 = S.p 2 ∧ r.p3 = S.p 3 ∧
  r.al1 = S.alpha 1 ∧ r.al2 = S.alpha 2 ∧ r.al3 = S.alpha 3 ∧
  r.A = S.alpha 4 ∧ r.P = S.p 4 ∧ r.m = S.mult ∧ r.e = S.embeddingDim ∧
  r.rho = S.rho ∧ r.L = S.L.card ∧ S.alpha 4 ≤ r.cap4

/-- A cumulative finite screen through `N`.  `semantic` includes the screen's
completeness proof; `check_sound` is the general realisability/checker
interface.  Only `Certificate` is left as a finite external computation. -/
structure Bridge (N : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  row : ι → Row
  Valid : ι → Prop
  semantic : ∀ S : NS, IsTypeIQ4Counterexample S → S.Pleft.card ≤ N →
    ∃ i, Valid i ∧ RealizesRow S (row i)
  check : ι → Bool
  check_sound : ∀ i, check i = true → ¬ ∃ S : NS, RealizesRow S (row i)

/-- Exact finite claim checked by the external screen/certificate program. -/
def Bridge.Certificate {N : ℕ} (B : Bridge N) : Prop :=
  ∀ i, B.Valid i → B.check i = true

/-- Label-specific finite predicates retained in the report. -/
abbrev TypeIq4FiniteCheck (B : Bridge 8) : Prop := B.Certificate
abbrev TypeIn12FiniteCheck (B : Bridge 12) : Prop := B.Certificate
abbrev TypeIn14FiniteCheck (B : Bridge 14) : Prop := B.Certificate
abbrev TypeIn15FiniteCheck (B : Bridge 15) : Prop := B.Certificate

/-- Semantic exclusion at one cumulative bound. -/
theorem Bridge.excludes {N : ℕ} (B : Bridge N) (hcert : B.Certificate)
    {S : NS} (hS : IsTypeIQ4Counterexample S) (hn : S.Pleft.card ≤ N) : False := by
  obtain ⟨i, hi, hreal⟩ := B.semantic S hS hn
  exact B.check_sound i (hcert i hi) ⟨S, hreal⟩

/-- `thm:typeIq4`: no residual Type-I row at `n = 7,8` is realizable;
cumulatively `n ≥ 9`, with the critical-Type-I base bound `p₄ ≥ 2`. -/
theorem thm_typeIq4 (B : Bridge 8) (hcert : B.Certificate)
    {S : NS} (hS : IsTypeIQ4Counterexample S) :
    9 ≤ S.Pleft.card ∧ 2 ≤ S.p 4 := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact B.excludes hcert hS (by omega)
  · simpa [hS.2] using two_le_pq_of_typeI hS.1

/-- `thm:typeIn12`. -/
theorem thm_typeIn12 (B : Bridge 12) (hcert : B.Certificate)
    {S : NS} (hS : IsTypeIQ4Counterexample S) : ¬ S.Pleft.card ≤ 12 :=
  fun hn => B.excludes hcert hS hn

/-- `thm:typeIn14`. -/
theorem thm_typeIn14 (B : Bridge 14) (hcert : B.Certificate)
    {S : NS} (hS : IsTypeIQ4Counterexample S) : ¬ S.Pleft.card ≤ 14 :=
  fun hn => B.excludes hcert hS hn

/-- `thm:typeIn15`. -/
theorem thm_typeIn15 (B : Bridge 15) (hcert : B.Certificate)
    {S : NS} (hS : IsTypeIQ4Counterexample S) : ¬ S.Pleft.card ≤ 15 :=
  fun hn => B.excludes hcert hS hn

/-- The exact `n = 16` screen and obstruction partition. -/
structure ScreenStats where
  original : ℕ
  survivors : ℕ
  noBox : ℕ
  basicTriple : ℕ
  refined : ℕ
  residual : ℕ
  configurations : ℕ
  deriving DecidableEq, Repr

def ScreenStats.Valid (s : ScreenStats) : Prop :=
  s.noBox + s.basicTriple + s.refined + s.residual = s.survivors ∧
  s.configurations = 156 + 11 + 3 + 1 + 1

def typeIN16Stats : ScreenStats :=
  ⟨495300413, 15668, 4865, 10659, 62, 82, 172⟩

lemma typeIN16Stats_valid : typeIN16Stats.Valid := by
  norm_num [typeIN16Stats, ScreenStats.Valid]

/-- A cumulative `n = 16` bridge with its exact screen statistics. -/
structure Bridge16 extends Bridge 16 where
  stats : ScreenStats
  stats_correct : stats = typeIN16Stats

/-- Exact finite `n = 16` check, including the disjoint partition identity. -/
def Bridge16.Certificate (B : Bridge16) : Prop :=
  B.toBridge.Certificate ∧ B.stats.Valid

abbrev TypeIn16ScreenFiniteCheck (B : Bridge16) : Prop := B.Certificate

/-- `prop:typeIn16screen`: the exact counts and the cumulative exclusion. -/
theorem prop_typeIn16screen (B : Bridge16) (hcert : B.Certificate)
    {S : NS} (hS : IsTypeIQ4Counterexample S) :
    B.stats = typeIN16Stats ∧ typeIN16Stats.Valid ∧ ¬ S.Pleft.card ≤ 16 := by
  refine ⟨B.stats_correct, typeIN16Stats_valid, ?_⟩
  exact fun hn => B.toBridge.excludes hcert.1 hS hn

end Paper15.TypeI
end NumericalSemigroup
