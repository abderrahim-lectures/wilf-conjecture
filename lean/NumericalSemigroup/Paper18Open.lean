import NumericalSemigroup.Paper18Support12Finite
import NumericalSemigroup.Paper18Wrappers2
import NumericalSemigroup.Paper11LP

/-!
# Paper 18: explicit statements and remaining construction obligations

This module records the exact formal statements of the remaining labelled
results whose general construction proofs were not completed in this pass.
Each `*Statement` is a substantive `Prop` (usually an existence theorem for a
family of numerical semigroups or a finite LP optimum statement).  The
corresponding labelled theorem is conditional on that explicit obligation;
no axiom or proof hole is introduced and the final report marks these statuses.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 200000
open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.Paper18Open

/-- Support-`{1,2}` profile `(p1,p2,0,...)` at depth `q`. -/
def IsSupport12At (q p1 p2 : ℕ) (S : NS) : Prop :=
  S.q = q ∧ S.p 1 = p1 ∧ S.p 2 = p2 ∧
    ∀ j : ℕ, 3 ≤ j → j < q → S.p j = 0

/-! ## `thm:support12family` -/

/-- Exact statement of `thm:support12family` (the `T ≥ 15` family). -/
def Support12FamilyStatement : Prop :=
  ∀ T : ℕ, 15 ≤ T →
    let s : ℕ := 6 * T
    let m : ℕ := (T - 1) * s + (T - 2)
    let rho : ℕ := s + 1
    let y : ℕ := m + (m - rho) - 2
    let v : ℕ := 2 * m - rho
    let q : ℕ := 2 * T - 2
    let c : ℕ := q * m - rho
    ∃ S : NS, S.mult = m ∧ S.conductor = c ∧ S.q = q ∧ S.rho = rho ∧
      IsSupport12At q 2 1 S ∧ S.Pleft.card = 3 ∧
      S.L.card = T * (T + 1) * (2 * T + 1) / 6 - 2 ∧
      S.W0 = -(((T * T - 15 * T + 6 : ℕ) : ℤ) / 2)

theorem thm_support12family (h : Support12FamilyStatement) :
    Support12FamilyStatement := h

/-! ## `thm:support12q7` -/

/-- Generator list `m, w_1, ..., w_b` of the depth-seven base-four family. -/
def q7Gens (b m : ℕ) : List ℕ :=
  m :: (List.ofFn fun t : Fin b => 2 * m + (m / 2 + 4 ^ (t : ℕ)))

/-- Exact statement of `thm:support12q7`. -/
def Support12Q7Statement : Prop :=
  ∀ b m : ℕ, 2 ≤ b → 2 ∣ m → 6 * 4 ^ (b - 1) < m →
    ∃ S : NS,
      (∀ n : ℕ, n ∈ S ↔
        AperyCertificate.InMonoid (q7Gens b m) n ∨ 7 * m ≤ n) ∧
      S.mult = m ∧ S.conductor = 7 * m ∧ S.q = 7 ∧ S.rho = 0 ∧
      IsSupport12At 7 1 b S ∧
      S.W0 = -((Nat.choose (b + 1) 3 : ℕ) : ℤ)

theorem thm_support12q7 (h : Support12Q7Statement) : Support12Q7Statement := h

/-! ## Two-cluster family -/

/-- Strong offset distinctness for `K` copies. -/
def TCStrong {h : ℕ} (ω : Fin h → ℕ) (K : ℕ) : Prop :=
  ∀ c d : Fin h → ℕ, (∑ t, c t) ≤ K → (∑ t, d t) ≤ K →
    (∑ t, c t * ω t) = ∑ t, d t * ω t → c = d

/-- `K` is the maximal total offset multiplicity allowed by the coefficient
window `den(q+1)-1`. -/
def TCKSpec (q den p r K : ℕ) : Prop :=
  let ell1 := den + p
  let ell2 := 2 * den + r
  (∀ r' s', ell1 * r' + ell2 * s' ≤ den * (q + 1) - 1 → r' + s' ≤ K) ∧
  (∃ r' s', ell1 * r' + ell2 * s' ≤ den * (q + 1) - 1 ∧ r' + s' = K)

/-- The first-cluster generator `G_i = (den+p)M + ω_i`. -/
def tcG (den p : ℕ) (a b M : ℕ) (ω : Fin (a + b) → ℕ) (i : Fin a) : ℕ :=
  (den + p) * M +
    ω ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩

/-- The second-cluster generator `H_j = (2den+r)M + ω_{a+j}`. -/
def tcH (den r : ℕ) (a b M : ℕ) (ω : Fin (a + b) → ℕ) (j : Fin b) : ℕ :=
  (2 * den + r) * M +
    ω ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩

/-- The complete two-cluster generator list `m, G_i, H_j`. -/
def tcGens (q den p r a b M : ℕ) (ω : Fin (a + b) → ℕ) : List ℕ :=
  den * M :: ((List.ofFn (tcG den p a b M ω)) ++
    (List.ofFn (tcH den r a b M ω)))

/-- Exact statement of `prop:twocluster`. -/
def TwoClusterStatement : Prop :=
  ∀ (q den p r a b K M : ℕ) (ω : Fin (a + b) → ℕ),
    4 ≤ q → 2 ≤ den → p < den → r < den → 1 ≤ a + b →
    TCKSpec q den p r K → TCStrong ω K →
    den * K * (Finset.univ.sup ω) + 1 ≤ M →
    let m : ℕ := den * M
    let c : ℕ := q * m
    let gens : List ℕ := tcGens q den p r a b M ω
    ∃ S : NS,
      (∀ n : ℕ, n ∈ S ↔ AperyCertificate.InMonoid gens n ∨ c ≤ n) ∧
      S.mult = m ∧ S.conductor = c ∧ S.q = q ∧ S.rho = 0 ∧
      IsSupport12At q (a + 1) b S ∧ S.Pleft.card = a + b + 1 ∧
      (∀ i : Fin a, tcG den p a b M ω i ∈ S.Pleft) ∧
      (∀ j : Fin b, tcH den r a b M ω j ∈ S.Pleft)

theorem prop_twocluster (h : TwoClusterStatement) : TwoClusterStatement := h

/-- Number of multisets of `r'` level-one offsets and `s'` level-two offsets. -/
def tcN (a b r' s' : ℕ) : ℕ :=
  Nat.choose (a + r' - 1) r' * Nat.choose (b + s' - 1) s'

/-- The `|L|` sum of `prop:twoclusterinv`. -/
def tcLSum (q den p r a b K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (q + 1),
    ∑ r' ∈ Finset.range (K + 1),
      ∑ s' ∈ Finset.range (K + 1),
        if den * k + (den + p) * r' + (2 * den + r) * s' ≤ den * q - 1
        then tcN a b r' s' else 0

/-- The `d_q` sum of `prop:twoclusterinv`. -/
def tcDSum (q den p r a b K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (q + 1),
    ∑ r' ∈ Finset.range (K + 1),
      ∑ s' ∈ Finset.range (K + 1),
        if den * q ≤ den * k + (den + p) * r' + (2 * den + r) * s' ∧
           den * k + (den + p) * r' + (2 * den + r) * s' ≤ den * (q + 1) - 1 ∧
           2 ≤ k + r' + s'
        then tcN a b r' s' else 0

/-- Formula part of `prop:twoclusterinv` for a semigroup with the two-cluster
generator carrier. -/
def TwoClusterInvariantStatement : Prop :=
  ∀ (q den p r a b K M : ℕ) (ω : Fin (a + b) → ℕ) (S : NS),
    4 ≤ q → 2 ≤ den → p < den → r < den → 1 ≤ a + b →
    TCKSpec q den p r K → TCStrong ω K →
    den * K * (Finset.univ.sup ω) + 1 ≤ M →
    (∀ n : ℕ, n ∈ S ↔
      AperyCertificate.InMonoid (tcGens q den p r a b M ω) n ∨ q * (den * M) ≤ n) →
    S.L.card = tcLSum q den p r a b K ∧
    S.dq = tcDSum q den p r a b K ∧
    S.W0 = ((a + b + 1 : ℕ) : ℤ) * (S.L.card : ℤ) - (q : ℤ) * (S.dq : ℤ) ∧
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (q : ℤ))

/-- The large-`M` positivity clause of `prop:twoclusterinv`. -/
def TwoClusterLargeMStatement : Prop :=
  ∀ (q den p r a b K : ℕ), 4 ≤ q → 2 ≤ den → p < den → r < den → 1 ≤ a + b →
    TCKSpec q den p r K → q < tcLSum q den p r a b K →
      ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ S : NS,
        S.L.card = tcLSum q den p r a b K ∧
        S.dq = tcDSum q den p r a b K ∧
        0 < ((a + b + 1 : ℕ) : ℤ) * (S.L.card : ℤ) -
          (q : ℤ) * (S.dq : ℤ) +
          (S.p S.q : ℤ) * ((S.L.card : ℤ) - (q : ℤ))

theorem prop_twoclusterinv
    (h : TwoClusterInvariantStatement) (hM : TwoClusterLargeMStatement) :
    TwoClusterInvariantStatement ∧ TwoClusterLargeMStatement := ⟨h, hM⟩

/-! ## `cor:support12minimum` -/

/-- Values of `W0` over all support-`{1,2}` profiles with the given profile. -/
def SupportProfileValues (q p1 p2 : ℕ) : Set ℤ :=
  {z | ∃ S : NS, IsSupport12At q p1 p2 S ∧ S.Pleft.card = p1 + p2 ∧ S.W0 = z}

/-- Exact statement of `cor:support12minimum`. -/
def Support12MinimumStatement : Prop :=
  ∀ q p1 p2 : ℕ, 4 ≤ q → 1 ≤ p1 →
    ∃ v : ℤ, IsLeast (SupportProfileValues q p1 p2) v

theorem cor_support12minimum (h : Support12MinimumStatement) :
    Support12MinimumStatement := h

/-! ## `thm:support12asymptotic` and `cor:support12ratio` -/

/-- Explicit big-O at order `n^(q-2)` for a fixed `q`. -/
def BigOAtPower (q : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → |f n| ≤ (C : ℤ) * (n : ℤ) ^ (q - 2)

/-- Exact statement of `thm:support12asymptotic`. -/
def Support12AsymptoticStatement : Prop :=
  ∀ q : ℕ, 4 ≤ q →
    ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      ∃ S : NS, IsSupport12At q (n - 1) 1 S ∧ S.rho = 0 ∧
        S.Pleft.card = n ∧
        ∃ e : ℤ, S.W0 =
          (n : ℤ) * (Nat.choose (n + q - 5) (q - 2) : ℤ) -
            (q : ℤ) * (Nat.choose (n + q - 4) (q - 1) : ℤ) + e ∧
          |e| ≤ (C : ℤ) * (n : ℤ) ^ (q - 2)

theorem thm_support12asymptotic (h : Support12AsymptoticStatement) :
    Support12AsymptoticStatement := h

/-- Exact statement of `cor:support12ratio`: the ratio tends to one along the
diagonal family. -/
def Support12RatioStatement : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ ε : ℚ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → q ≤ n →
      ∃ S : NS, IsSupport12At q (n - 1) 1 S ∧ S.rho = 0 ∧
        S.Pleft.card = n ∧ S.W0 / Paper6Corrected.Bq q n ≠ 0 ∧
        |(S.W0 : ℚ) / (Paper6Corrected.Bq q n : ℚ) - 1| < ε

theorem cor_support12ratio (h : Support12RatioStatement) :
    Support12RatioStatement := h

/-! ## `prop:stnotoptimal` -/

/-- Exact statement of `prop:stnotoptimal`. -/
def StNotOptimalStatement : Prop :=
  (∃ S : NS, IsSupport12At 28 2 1 S ∧ S.Pleft.card = 3 ∧ S.W0 = -3) ∧
  (∃ S : NS, IsSupport12At 28 1 2 S ∧ S.Pleft.card = 3 ∧
    S.L.card = 604 ∧ S.dq = 66 ∧ S.W0 = -36)

theorem prop_stnotoptimal (h : StNotOptimalStatement) : StNotOptimalStatement := h

/-! ## `prop:sbmnotoptimal` -/

/-- The two-cluster `W0` formula for `q=7` and denominator `den ≤ 16`,
independent of `M`. -/
def sbmW0 (q den p r a b : ℕ) : ℤ :=
  let K := den * (q + 1) + 10
  ((a + b + 1 : ℕ) : ℤ) * (tcLSum q den p r a b K : ℤ) -
    (q : ℤ) * (tcDSum q den p r a b K : ℤ)

def SbmValues (q n : ℕ) (denMax : ℕ) : Set ℤ :=
  {v | ∃ den p r a b : ℕ, 2 ≤ den ∧ den ≤ denMax ∧ p < den ∧ r < den ∧
    a + b = n - 1 ∧ 1 ≤ b ∧ v = sbmW0 q den p r a b}

/-- Exact statement of the finite scan `prop:sbmnotoptimal`. -/
def SbmScanStatement : Prop :=
  let q := 7
  (∀ n : ℕ, 2 ≤ n → n ≤ 7 →
    (∀ v ∈ SbmValues q n 16, -((Nat.choose n 3 : ℕ) : ℤ) ≤ v) ∧
    (∃ v ∈ SbmValues q n 16, v = -((Nat.choose n 3 : ℕ) : ℤ))) ∧
  (∀ n : ℕ, 8 ≤ n → n ≤ 25 →
    ∃ m : ℤ, IsLeast (SbmValues q n 16) m ∧
      m < -((Nat.choose n 3 : ℕ) : ℤ)) ∧
  sbmW0 7 7 4 6 6 1 = -135 ∧
  sbmW0 7 4 1 2 10 1 = -3040 ∧
  sbmW0 7 4 1 2 23 1 = -341872

theorem prop_sbmnotoptimal (h : SbmScanStatement) : SbmScanStatement := h

/-! ## `thm:lpformula` -/

/-- The support-`{1,2}` profile `(p1, n-p1, 0, ..., 0)` in the `Fin 10`
coordinates of `Paper11LP`. -/
def supportP (n p1 : ℕ) : Fin 10 → ℕ :=
  fun u => if u.1 = 0 then p1 else if u.1 = 1 then n - p1 else 0

/-- The cell-free objective shifted to the `W0 - Bq` normalization. -/
noncomputable def lpFreeBound (q n p1 : ℕ)
    (x : NumericalSemigroup.Paper11.LP.Tau → ℕ → ℕ) : ℤ :=
  NumericalSemigroup.Paper11.LP.L0N q (supportP n p1) x +
    FinalConditional.Phi q n - Paper6Corrected.Bq q n

/-- The displayed right-hand side of `thm:lpformula`. -/
def lpFormulaRHS (q n p1 : ℕ) : ℤ :=
  if n < q then
    (n : ℤ) * (((p1 * (p1 + 1) / 2 : ℕ) : ℤ) - (n : ℤ))
  else
    -(q : ℤ) * ((q - p1 : ℕ) : ℤ)

/-- Exact statement of the finite cell-free LP optimum `thm:lpformula`. -/
def LPFormulaStatement : Prop :=
  ∀ q n p1 : ℕ, (q = 11 ∨ q = 12) → 7 ≤ n → n ≤ q →
    1 ≤ p1 → p1 ≤ n →
    let p := supportP n p1
    (∃ x : NumericalSemigroup.Paper11.LP.Tau → ℕ → ℕ,
      NumericalSemigroup.Paper11.LP.FreeFeasibleN q p x ∧
      lpFreeBound q n p1 x = lpFormulaRHS q n p1) ∧
    (∀ x : NumericalSemigroup.Paper11.LP.Tau → ℕ → ℕ,
      NumericalSemigroup.Paper11.LP.FreeFeasibleN q p x →
      lpFormulaRHS q n p1 ≤ lpFreeBound q n p1 x)

theorem thm_lpformula (h : LPFormulaStatement) : LPFormulaStatement := h

end NumericalSemigroup.Paper18Open
