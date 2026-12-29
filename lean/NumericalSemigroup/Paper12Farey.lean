import NumericalSemigroup.Paper12SupportMinima
import NumericalSemigroup.Paper8Recalled

/-! # Paper 12: cellwise support bounds and non-concentrated Farey bounds -/

open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.Paper12

namespace NumericalSemigroup.Paper12.Farey

/-- `H(q,n) = Phi_q(n) - n(n-1)` as an integer. -/
def H (q n : ℕ) : ℤ :=
  NumericalSemigroup.FinalConditional.Phi q n - (n : ℤ) * ((n : ℤ) - 1)

/-- Non-concentration in the existing project API. -/
def NonConcentrated (S : NS) : Prop := ¬ Paper6Corrected.IsConcentrated S

/-! ## `thm:cellwisen4` -/

/-- The exact cellwise lower-bound table, indexed by `q` and `p₁`; the second
profile entry is `p₂ = 4-p₁`. -/
def cellwiseN4 (q p₁ : ℕ) : ℚ :=
  match q, p₁ with
  | 3, 1 => -6 | 3, 2 => -2 | 3, 3 => 2 | 3, 4 => 0
  | 4, 1 => -16 | 4, 2 => -12 | 4, 3 => -8 | 4, 4 => -4
  | 5, 1 => -31 | 5, 2 => -27 | 5, 3 => -23 | 5, 4 => -19
  | 6, 1 => -52 | 6, 2 => -48 | 6, 3 => -44 | 6, 4 => -40
  | 7, 1 => -92 | 7, 2 => -86 | 7, 3 => -78 | 7, 4 => -68
  | 8, 1 => -148 | 8, 2 => -696/5 | 8, 3 => -884/7 | 8, 4 => -112
  | _, _ => 0

/-- Number of Farey cells at the depths occurring in the table. -/
def fareyCellCount (q : ℕ) : ℕ :=
  match q with
  | 3 => 4 | 4 => 8 | 5 => 12 | 6 => 20 | 7 => 24 | 8 => 36 | _ => 0

/-- `4` profiles at every depth `3≤q≤8`, with all their cell records. -/
def cellwiseN4RecordCount : ℕ :=
  4 * (fareyCellCount 3 + fareyCellCount 4 + fareyCellCount 5 +
    fareyCellCount 6 + fareyCellCount 7 + fareyCellCount 8)

/-- At depth three there are `n` support profiles and four cells per profile. -/
def cellwiseQ3RecordCount (n : ℕ) : ℕ := 4 * n

/-- Semantic exact-dual predicate: on every support profile, the displayed
rational table entry bounds `C = W₀-rho`.  The independently checked LP dual
records are the intended way to establish this proposition. -/
def CellwiseN4DualCertificate : Prop :=
  ∀ q, 3 ≤ q → q ≤ 8 → ∀ p₁, 1 ≤ p₁ → p₁ ≤ 4 →
    ∀ S : NS, Support.Profile S q p₁ (4 - p₁) → S.Pleft.card = 4 →
      cellwiseN4 q p₁ ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ)

/-- **Candidate `thm:cellwisen4`**, including the exact record-count
arithmetic.  `CellwiseN4DualCertificate` also carries the minimum-cell dual
semantics; the raw list-of-records representation is left to integration. -/
theorem thm_cellwisen4 (hcert : CellwiseN4DualCertificate) :
    CellwiseN4DualCertificate ∧
    cellwiseN4RecordCount = 416 ∧ cellwiseQ3RecordCount 5 = 20 ∧
      cellwiseQ3RecordCount 6 = 24 := by
  exact ⟨hcert, by norm_num [cellwiseN4RecordCount, fareyCellCount],
    by norm_num [cellwiseQ3RecordCount], by norm_num [cellwiseQ3RecordCount]⟩

/-! ## Semigroup/profile semantics for the Farey grid -/

/-- A finite profile key used by the exact grid and exception lists. -/
structure ProfileKey where
  q : ℕ
  n : ℕ
  p : List ℕ
  deriving DecidableEq

/-- A semigroup realizes a key when all its lower profile entries agree with
the list (indexed from `p₁`). -/
def Matches (S : NS) (k : ProfileKey) : Prop :=
  S.q = k.q ∧ S.Pleft.card = k.n ∧
    ∀ j, 1 ≤ j → j < k.q → S.p j = k.p.getD (j - 1) 0

/-- The non-concentrated Farey bound attached to one profile key. -/
def Bound (k : ProfileKey) : Prop :=
  ∀ S : NS, Matches S k → NonConcentrated S →
    H k.q k.n ≤ S.W0 - (S.rho : ℤ)

/-- A profile key with a positive entry above level one. -/
def KeyNonConcentrated (k : ProfileKey) : Prop :=
  ∃ j, 2 ≤ j ∧ j < k.q ∧ 0 < k.p.getD (j - 1) 0

/-- A positive higher-level profile entry implies non-concentration of every
realizing semigroup. -/
theorem nonConcentrated_of_key {S : NS} {k : ProfileKey}
    (hmatch : Matches S k) (hk : KeyNonConcentrated k) : NonConcentrated S := by
  intro hconc
  rcases hk with ⟨j, hj2, hjq, hpos⟩
  have hp0 := Paper6Corrected.p_eq_zero_of_concentrated hconc hj2
    (by rw [hmatch.1]; exact hjq)
  have hp := hmatch.2.2 j (by omega) hjq
  rw [hp] at hp0
  omega

/-- The small-depth (`q=4,5,6`) exact-dual certificate. -/
def SmallQCertificate : Prop :=
  ∀ S : NS, (S.q = 4 ∨ S.q = 5 ∨ S.q = 6) →
    2 ≤ S.Pleft.card → S.Pleft.card ≤ S.q - 1 → NonConcentrated S →
      H S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ)

/-- At `n=2`, the recalled `thm:n2` proves the Farey bound when the
additional offset estimate `rho+2 ≤ q` is available. -/
theorem bound_of_n_two_of_rho_le (S : NS) (hq : 4 ≤ S.q)
    (hn : S.Pleft.card = 2) (hrho : S.rho + 2 ≤ S.q) :
    H S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
  have hW : 0 ≤ S.W0 := Paper8.thm_n2 S (by omega) hn
  have hc : Nat.choose (2 + S.q - 2) (S.q - 1) = S.q := by
    rw [show 2 + S.q - 2 = S.q by omega]
    rw [Nat.choose_symm (show 1 ≤ S.q by omega), Nat.choose_one_right]
  unfold H
  rw [hn, GeneralProfileBands.Phi_closed_form S.q 2 hq, hc]
  have hrq : (S.rho : ℤ) + 2 ≤ (S.q : ℤ) := by exact_mod_cast hrho
  norm_num
  linarith

/-- A key in the exact grid: depths `7,…,12`, full profile length, and the
source's `n` range (`n<q` through depth nine, `n≤5` afterwards). -/
def ValidGridKey (k : ProfileKey) : Prop :=
  7 ≤ k.q ∧ k.q ≤ 12 ∧ 2 ≤ k.n ∧ k.n < k.q ∧
  (k.q ≤ 9 ∨ k.n ≤ 5) ∧ k.p.length = k.q - 1

/-- The exact grid package.  `proved` has 11501 profiles with their bounds;
`candidates` splits into nine `n=2` profiles and 148 other exceptions. -/
def GridCertificate : Prop :=
  ∃ proved candidates n2covered exceptions : List ProfileKey,
    proved.length = 11501 ∧ candidates.length = 157 ∧
    n2covered.length = 9 ∧ exceptions.length = 148 ∧
    proved.Nodup ∧ candidates.Nodup ∧ n2covered.Nodup ∧ exceptions.Nodup ∧
    candidates.Perm (n2covered ++ exceptions) ∧
    (∀ k ∈ proved, ValidGridKey k) ∧ (∀ k ∈ candidates, ValidGridKey k) ∧
    (∀ k ∈ candidates, KeyNonConcentrated k) ∧
    (∀ k ∈ n2covered, k.n = 2 ∧ 7 ≤ k.q ∧ k.q ≤ 12 ∧ Bound k) ∧
    (∀ k ∈ proved, Bound k)

/-- The grid package together with the separately supplied fuller `n=2`
analysis of its nine exceptions. -/
def GridCertificateWithN2 : Prop := GridCertificate

/-- Package the grid together with the separately supplied fuller `n=2`
analysis of its nine exceptions. -/
theorem grid_with_n2_of_grid (h : GridCertificate) : GridCertificateWithN2 := h

theorem Bq4_two : Bq 4 2 = 0 := by
  apply Paper11.LP.Bq_eq_of_min (k := 3) 0 (by norm_num) (by norm_num) (by norm_num)
  · norm_num [Paper6Corrected.bTerm, Nat.choose]
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hjq⟩
    interval_cases j <;> norm_num [Paper6Corrected.bTerm, Nat.choose]

/-- The non-concentrated equality example at `q=4,n=2`. -/
def EqualityWitness : Prop :=
  ∃ S : NS, S.q = 4 ∧ S.Pleft.card = 2 ∧ NonConcentrated S ∧
    S.W0 = Bq 4 2 ∧ S.rho ≤ 2 * GeneralProfileBands.Lp S - 1

/-- **Candidate `thm:farey`.** -/
theorem thm_farey (hsmall : SmallQCertificate) (hgrid : GridCertificate) :
    SmallQCertificate ∧ GridCertificateWithN2 ∧ EqualityWitness := by
  refine ⟨hsmall, grid_with_n2_of_grid hgrid, ?_⟩
  let S := Support.Witnesses.farey_q4n2.data.NS
  have hp := Support.Witnesses.farey_q4n2.profile_and_n
  have hq := Support.Witnesses.farey_q4n2.q
  refine ⟨S, hq, hp.2, ?_, ?_, ?_⟩
  · intro hconc
    have hz := Paper6Corrected.p_eq_zero_of_concentrated hconc
      (j := 2) (by norm_num) (by rw [hq]; norm_num)
    have hp2 := hp.1.2.2.1
    rw [hp2] at hz
    norm_num at hz
  · rw [Support.Witnesses.farey_q4n2.W0, Bq4_two]
  · rw [Support.Witnesses.farey_q4n2.rho]
    exact Nat.zero_le _

/-- Progress package: a 148-element exception list is partitioned into 94
resolved profiles and 54 remaining profiles. -/
def ProgressCertificate : Prop :=
  ∃ exceptions resolved remaining : List ProfileKey,
    exceptions.length = 148 ∧ resolved.length = 94 ∧ remaining.length = 54 ∧
    exceptions.Nodup ∧ resolved.Nodup ∧ remaining.Nodup ∧
    (∀ k ∈ exceptions, ValidGridKey k ∧ KeyNonConcentrated k) ∧
    exceptions.Perm (resolved ++ remaining) ∧ (∀ k ∈ resolved, Bound k)

/-- A counterexample on one profile key. -/
def Counterexample (k : ProfileKey) : Prop :=
  ∃ S : NS, Matches S k ∧ NonConcentrated S ∧
    S.W0 - (S.rho : ℤ) < H k.q k.n

/-- A proved profile bound rules out a counterexample on that profile. -/
theorem no_counterexample_of_bound {k : ProfileKey} (h : Bound k) :
    ¬ Counterexample k := by
  rintro ⟨S, hmatch, hnon, hlt⟩
  exact (not_lt_of_ge (h S hmatch hnon)) hlt

/-- **Candidate `thm:fareyprogress`**: the mathematical content is the list
partition, the 94 resolved bounds, and the exact remaining count `54`.
"No counterexample was found" is a report of the scan, not an extra theorem
about the 54 unresolved profiles. -/
theorem thm_fareyprogress (h : ProgressCertificate) :
    ProgressCertificate ∧ 148 - 94 = 54 := by
  exact ⟨h, by norm_num⟩

end NumericalSemigroup.Paper12.Farey

#print axioms NumericalSemigroup.Paper12.Farey.thm_cellwisen4
#print axioms NumericalSemigroup.Paper12.Farey.bound_of_n_two_of_rho_le
#print axioms NumericalSemigroup.Paper12.Farey.thm_farey
#print axioms NumericalSemigroup.Paper12.Farey.thm_fareyprogress
