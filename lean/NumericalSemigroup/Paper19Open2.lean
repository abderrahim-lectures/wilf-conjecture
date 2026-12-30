import NumericalSemigroup.Paper19Open1
import NumericalSemigroup.Paper17M1

/-!
# Paper 19: explicit statement obligations (Sections 9–12)

Sections 9–12 formulas, families, Hilbert/socle bounds, L19/refinement bounds
and gluing/dilation transformations.  Every declaration is an explicit `Prop`
with a hypothesis wrapper; finite census/material records remain explicit
propositions and no axiom is introduced.
-/

set_option linter.unusedVariables false
open scoped BigOperators
open Finset
open NumericalSemigroup.NS

namespace NumericalSemigroup
namespace Paper19Open

noncomputable section

/-! ## Section 9: Eliahou–Fromentin family -/

/-- (H1): `2a ≥ 3m+1`, `3b ≤ 5m-1` for all `a,b ∈ A`. -/
def H1 (m : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 3 * m + 1 ≤ 2 * a) ∧ (∀ b ∈ A, 3 * b ≤ 5 * m - 1)

/-- (H2): the multiset sums of 1, 2, 3 elements of `A` are pairwise distinct
and nonzero modulo `m`. -/
def H2 (m : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, a % m ≠ 0) ∧
  (∀ a ∈ A, ∀ b ∈ A, (a + b) % m ≠ 0) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, (a + b + c) % m ≠ 0) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, (a + b) % m ≠ c % m) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      (a + b ) % m = c % m → [a, b].Perm [c]) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      (a + b) % m = (c + d) % m → [a, b].Perm [c, d]) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      (a + b) % m ≠ (c + d) % m ∨ [a, b].Perm [c, d]) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      (a + b + c) % m = d % m → False) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
      (a + b + c) % m = (d + e) % m → False) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A, ∀ f ∈ A,
      (a + b + c) % m = (d + e + f) % m → [a, b, c].Perm [d, e, f])

/-- `κ(A,m) = |3A ∩ (3m+A)|`. -/
def kappaA (m : ℕ) (A : Finset ℕ) : ℕ :=
  ((sumset (sumset A A) A) ∩
    (A.image (fun a => 3 * m + a))).card

/-- `S(m,A) = ⟨{m} ∪ A⟩ ∪ [4m, ∞)`. -/
def IsEFSemigroup (m : ℕ) (A : Finset ℕ) (S : NS) : Prop :=
  S.carrier = Paper17.genCarrier (insert m A) (4 * m)

/-- `P_4 = Ap(S,m) ∩ [4m,5m) ∩ P`. -/
def P4 (S : NS) (m : ℕ) : Finset ℕ := by
  classical
  exact S.apery.filter (fun x => 4 * m ≤ x ∧ x < 5 * m ∧ x ∈ S.primitives)

/-- Exact statement of `thm:efcorrected`. -/
def EFCorrectedStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → H2 m A → IsEFSemigroup m A S →
    let n := A.card + 1
    S.conductor = 4 * m ∧ S.q = 4 ∧ S.rho = 0 ∧
    S.L = ({0, m, 2 * m, 3 * m} : Finset ℕ) ∪ A ∪
      A.image (fun a => m + a) ∪ sumset A A ∪
      A.image (fun a => 2 * m + a) ∧
    S.L.card = Nat.choose n 2 + 3 * n + 1 ∧
    S.apery = insert 0 (A ∪ sumset A A ∪ sumset (sumset A A) A ∪ P4 S m)

/-- **Paper 19 `thm:efcorrected`**, conditional on `EFCorrectedStatement`. -/
theorem thm_efcorrected (h : EFCorrectedStatement) : EFCorrectedStatement := h

/-- Exact statement of `thm:efcorrectedinv`. -/
def EFCorrectedInvStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → H2 m A → IsEFSemigroup m A S →
    let n := A.card + 1
    let threeA := sumset (sumset A A) A
    (P4 S m).card = m - Nat.choose (n + 2) 3 ∧
    S.dq = Nat.choose (n + 2) 3 ∧
    S.embeddingDim = n + (P4 S m).card ∧
    S.PF = (threeA.image (fun x => x - m)) ∪
      ((P4 S m).image (fun p => p - m)) ∧
    S.type = m - Nat.choose (n + 1) 2 ∧
    S.W0 = -((Nat.choose n 3 : ℕ) : ℤ)

/-- **Paper 19 `thm:efcorrectedinv`**, conditional on
`EFCorrectedInvStatement`. -/
theorem thm_efcorrectedinv (h : EFCorrectedInvStatement) :
    EFCorrectedInvStatement := h

/-- Exact statement of `thm:efinvariants`. -/
def EFInvariantsStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → IsEFSemigroup m A S →
    let k := A.card
    let n := k + 1
    let threeA := sumset (sumset A A) A
    let κ := kappaA m A
    S.conductor = 4 * m ∧ S.q = 4 ∧ S.rho = 0 ∧
    S.L = ({0, m, 2 * m, 3 * m} : Finset ℕ) ∪ A ∪
      A.image (fun a => m + a) ∪ sumset A A ∪
      A.image (fun a => 2 * m + a) ∧
    S.L.card = 3 * n + 1 + (sumset A A).card ∧
    S.alpha 0 = 1 ∧ S.alpha 1 = n - 1 ∧ S.alpha 2 = 0 ∧
    S.alpha 3 = (sumset A A).card ∧
    S.alpha 4 = threeA.card - κ ∧
    S.dq = n + (sumset A A).card + threeA.card - κ

/-- **Paper 19 `thm:efinvariants`**, conditional on `EFInvariantsStatement`. -/
theorem thm_efinvariants (h : EFInvariantsStatement) : EFInvariantsStatement := h

/-- Gaps of `S` in the half-open interval `[a,b)`. -/
def gapsIn (S : NS) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico a b).filter (fun x => x ∉ S)

/-- Exact statement of `thm:efinvariantsrest`. -/
def EFInvariantsRestStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → IsEFSemigroup m A S →
    let n := A.card + 1
    let twoA := sumset A A
    let threeA := sumset twoA A
    let κ := kappaA m A
    S.p 4 = m - n - twoA.card - threeA.card + κ ∧
    S.embeddingDim = m - twoA.card - threeA.card + κ ∧
    S.primitives = insert m (A ∪ P4 S m) ∧
    S.PF = gapsIn S (3 * m) (4 * m) ∧
    S.type = m - n - twoA.card ∧
    S.W0 = 3 * (n : ℤ) ^ 2 - 3 * (n : ℤ) +
      ((n : ℤ) - 4) * (twoA.card : ℤ) -
      4 * (threeA.card : ℤ) + 4 * (κ : ℤ)

/-- **Paper 19 `thm:efinvariantsrest`**, conditional on
`EFInvariantsRestStatement`. -/
theorem thm_efinvariantsrest (h : EFInvariantsRestStatement) :
    EFInvariantsRestStatement := h

/-- Exact statement of `cor:kappa`. -/
def KappaStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → IsEFSemigroup m A S →
    Paper19.IsB3Mod m A →
    let n := A.card + 1
    let κ := kappaA m A
    S.W0 = -((Nat.choose n 3 : ℕ) : ℤ) + 4 * (κ : ℤ) ∧ κ ≤ n - 2

/-- **Paper 19 `cor:kappa`**, conditional on `KappaStatement`. -/
theorem cor_kappa (h : KappaStatement) : KappaStatement := h

/-- Exact statement of `cor:kappa0`. -/
def Kappa0Statement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → IsEFSemigroup m A S →
    Paper19.IsB3Mod m A →
    (kappaA m A = 0 ↔ H2 m A)

/-- **Paper 19 `cor:kappa0`**, conditional on `Kappa0Statement`. -/
theorem cor_kappa0 (h : Kappa0Statement) : Kappa0Statement := h

/-- Exact statement of `thm:base3`. -/
def Base3Statement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let B : Finset ℕ := (Finset.range (n - 1)).image (fun i => (3 ^ i - 1) / 2)
    let m := 3 ^ (n - 1) + 2
    let A := B.image (fun b => (3 * m + 1) / 2 + b)
    H1 m A ∧ Paper19.IsB3Mod m A ∧ kappaA m A = n - 2

/-- **Paper 19 `thm:base3`**, conditional on `Base3Statement`. -/
theorem thm_base3 (h : Base3Statement) : Base3Statement := h

/-- Exact statement of `lem:gapinterval`. -/
def GapIntervalStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → IsEFSemigroup m A S →
    let J : Finset ℕ := Finset.Ico (4 * m + (m + 1) / 3) (4 * m + m / 2 + 1)
    J ⊆ P4 S m ∧ m / 6 + 1 ≤ J.card ∧ m < 6 * J.card

/-- **Paper 19 `lem:gapinterval`**, conditional on `GapIntervalStatement`. -/
theorem lem_gapinterval (h : GapIntervalStatement) : GapIntervalStatement := h

/-- Exact statement of `thm:efwilf`. -/
def EFWilfStatement : Prop :=
  ∀ m : ℕ, ∀ A : Finset ℕ, ∀ S : NS,
    3 ≤ m → 2 ≤ A.card → H1 m A → IsEFSemigroup m A S →
    0 < S.W

/-- **Paper 19 `thm:efwilf`**, conditional on `EFWilfStatement`. -/
theorem thm_efwilf (h : EFWilfStatement) : EFWilfStatement := h

/-- Exact statement of `prop:q67family`. -/
def Q67FamilyStatement : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    let d := 4 ^ (r - 3)
    let Delta : Finset ℕ := insert 0 ((Finset.range (r - 2)).image (fun i => 4 ^ i))
    let m := 9 * d + 5
    let Gamma : Finset ℕ := Delta.image (fun δ => 14 * d + 8 + δ)
    ∀ S : NS, S.carrier = Paper17.genCarrier (insert m Gamma) (4 * m) →
      S.L.card = (r ^ 2 + 5 * r + 2) / 2 ∧
      S.Pleft.card = r ∧ S.dq = Nat.choose (r + 2) 3 ∧
      S.W0 = -((Nat.choose r 3 : ℕ) : ℤ)

/-- **Paper 19 `prop:q67family`**, conditional on `Q67FamilyStatement`. -/
theorem prop_q67family (h : Q67FamilyStatement) : Q67FamilyStatement := h

/-- Exact statement of `cor:q67unbounded`. -/
def Q67UnboundedStatement : Prop :=
  ∀ N : ℕ, ∃ S : NS, S.W0 < 0 ∧ N ≤ S.Pleft.card

/-- **Paper 19 `cor:q67unbounded`**, conditional on
`Q67UnboundedStatement`. -/
theorem cor_q67unbounded (h : Q67UnboundedStatement) : Q67UnboundedStatement := h

/-! ## Section 10: Delgado minima, Hilbert and socle bounds -/

/-- Exact statement of `thm:delgado-minima`. -/
def DelgadoMinimaStatement : Prop :=
  (∀ S : NS, S.W0 = -1 → 43 ≤ S.genus ∧
    (S.genus = 43 → IsGenNS S {14, 22, 23} 56)) ∧
  (∀ S : NS, S.W0 = -2 → 99 ≤ S.genus ∧
    (S.genus = 99 → IsGenNS S {30, 44, 48, 49} 118)) ∧
  (∀ S : NS, S.W0 = -3 → 109 ≤ S.genus ∧
    (S.genus = 109 → IsGenNS S {23, 39, 40} 138)) ∧
  (∀ S : NS, S.W0 = -4 → 109 ≤ S.genus ∧
    (S.genus = 109 → IsGenNS S {32, 49, 52, 53} 128)) ∧
  (∀ S : NS, S.W0 ≤ -5 → 134 ≤ S.genus)

/-- **Paper 19 `thm:delgado-minima`**, conditional on
`DelgadoMinimaStatement`. -/
theorem thm_delgado_minima (h : DelgadoMinimaStatement) :
    DelgadoMinimaStatement := h

/-- `s0` is the least integer `s ≥ 1` with `choose (e-1+s) s ≥ m`. -/
def IsS0 (m e s0 : ℕ) : Prop :=
  1 ≤ s0 ∧ m ≤ Nat.choose (e - 1 + s0) s0 ∧
    ∀ t : ℕ, 1 ≤ t → t < s0 → Nat.choose (e - 1 + t) t < m

/-- Exact statement of `thm:genusbound`. -/
def GenusBoundStatement : Prop :=
  ∀ S : NS, ∀ s0 : ℕ, IsS0 S.mult S.embeddingDim s0 →
    s0 * S.mult - Nat.choose (S.embeddingDim - 1 + s0) (s0 - 1) ≤ S.genus

/-- **Paper 19 `thm:genusbound`**, conditional on `GenusBoundStatement`. -/
theorem thm_genusbound (h : GenusBoundStatement) : GenusBoundStatement := h

/-- Exact statement of `thm:fixedgenus` (with the unique exception recorded). -/
def FixedGenusStatement : Prop :=
  ∀ S : NS, 4 ≤ S.mult → S.mult ≤ S.genus → S.genus ≤ 2 * S.mult - 2 →
    (S.embeddingDim - 1) * S.L.card ≥ 2 * (S.mult - 1) ∨
    (S.mult = 9 ∧ S.genus = 13 ∧ S.embeddingDim = 4 ∧
      S.L.card = 5 ∧ S.W = 2)

/-- **Paper 19 `thm:fixedgenus`**, conditional on `FixedGenusStatement`. -/
theorem thm_fixedgenus (h : FixedGenusStatement) : FixedGenusStatement := h

/-- `ord(x)`: maximal factorization length in `S^*` (from Paper 17). -/
def ordH (S : NS) (x : ℕ) : ℕ := Paper17M1.m1Ord S x

/-- `H_k = #{x ∈ Ap(S,m) : ord(x)=k}`. -/
def Hk (S : NS) (k : ℕ) : ℕ :=
  (S.apery.filter (fun x => ordH S x = k)).card

/-- `s = max {k : H_k > 0}`. -/
def sH (S : NS) : ℕ :=
  (S.apery.image (fun x => ordH S x)).max' (by
    rcases S.apery_nonempty with ⟨x, hx⟩
    exact ⟨ordH S x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)

/-- `t_k = #{x ∈ Max Q(S) : ord(x)=k}`. -/
def tk (S : NS) (k : ℕ) : ℕ :=
  (S.MaxApery.filter (fun x => ordH S x = k)).card

/-- Exact statement of `thm:soclebounds`. -/
def SocleBoundsStatement : Prop :=
  ∀ S : NS,
    (∀ k : ℕ, 1 ≤ k → k ≤ sH S → 1 ≤ Hk S k) ∧
    sH S ≤ S.mult - S.embeddingDim + 1 ∧
    Hk S (sH S) ≤ S.mult - sH S

/-- **Paper 19 `thm:soclebounds`**, conditional on `SocleBoundsStatement`. -/
theorem thm_soclebounds (h : SocleBoundsStatement) : SocleBoundsStatement := h

/-- Exact statement of `thm:socletype`. -/
def SocleTypeStatement : Prop :=
  ∀ S : NS,
    (∀ k : ℕ, 1 ≤ k → k ≤ sH S → tk S k ≤ Hk S k) ∧
    tk S (sH S) = Hk S (sH S) ∧
    (∀ k : ℕ, 1 ≤ k → k < sH S → tk S k ≤ Hk S k - 1) ∧
    S.type ≤ S.mult - sH S ∧
    (∀ s0 : ℕ, IsS0 S.mult S.embeddingDim s0 → S.type ≤ S.mult - s0) ∧
    (2 ≤ S.q → S.p S.q + S.alpha S.q ≤ S.type)

/-- **Paper 19 `thm:socletype`**, conditional on `SocleTypeStatement`. -/
theorem thm_socletype (h : SocleTypeStatement) : SocleTypeStatement := h

/-- Exact statement of `thm:efq3` (Eliahou–Fromentin Theorem 1.3). -/
def EFQ3Statement : Prop :=
  ∀ S : NS, S.q ≤ 3 → 0 ≤ S.W0

/-- **Paper 19 `thm:efq3`**, conditional on `EFQ3Statement`. -/
theorem thm_efq3 (h : EFQ3Statement) : EFQ3Statement := h

/-! ## Section 11–13: deficit bounds, top-heavy, L19 and refinements -/

/-- Unordered pairs of positive deficit parts with sum at least `t`. -/
def NtDef (S : NS) (t : ℕ) : ℕ := by
  classical
  let R := Finset.Icc 1 (S.mult - 1)
  exact ((R ×ˢ R).filter (fun p =>
    p.1 ≤ p.2 ∧ 0 < Paper9.deficit S p.1 ∧ 0 < Paper9.deficit S p.2 ∧
      t ≤ Paper9.deficit S p.1 + Paper9.deficit S p.2)).card

/-- Number `aCount S v` of residues with deficit `v`. -/
def aCount (S : NS) (v : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (S.mult - 1)).filter
    (fun r => Paper9.deficit S r = v)).card

/-- Number of positive-deficit residues. -/
def hDeficit (S : NS) : ℕ := aCount S 0 * 0 +
  ((Finset.Icc 1 (S.mult - 1)).filter (fun r => 0 < Paper9.deficit S r)).card

/-- A partition `l` of `Δ` with parts at most `q-1`. -/
def IsPartitionList (q Δ : ℕ) (l : List ℕ) : Prop :=
  l.sum = Δ ∧ ∀ x ∈ l, 1 ≤ x ∧ x ≤ q - 1

/-- Unordered pair count `N_t` for a list partition. -/
def NtList (l : List ℕ) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range l.length ×ˢ Finset.range l.length).filter
    (fun p => p.1 ≤ p.2 ∧
      t ≤ l.getD p.1 0 + l.getD p.2 0)).card

/-- `B(q,Δ,m)` as the maximum over admissible partitions. -/
def IsDeficitMax (q Δ m B : ℕ) : Prop :=
  (∀ l : List ℕ, IsPartitionList q Δ l → l.length ≤ m - 2 →
    min (NtList l (q - 1)) (NtList l q + m - 1 - l.length) ≤ B) ∧
  (∃ l : List ℕ, IsPartitionList q Δ l ∧ l.length ≤ m - 2 ∧
    B = min (NtList l (q - 1)) (NtList l q + m - 1 - l.length))

/-- Exact statement of `lem:deficitpair`. -/
def DeficitPairStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q → ∀ B : ℕ,
    IsDeficitMax S.q (S.L.card - S.q) S.mult B →
    S.mult - S.embeddingDim ≤ B ∧
    (B * (S.q + (S.L.card - S.q)) ≤ S.mult * (S.L.card - S.q) → 0 ≤ S.W)

/-- **Paper 19 `lem:deficitpair`**, conditional on `DeficitPairStatement`. -/
theorem lem_deficitpair (h : DeficitPairStatement) : DeficitPairStatement := h

/-- Minimal-depth counterexample predicate for `thm:topheavyq5`. -/
def MinDepthCounterexample (S : NS) : Prop :=
  S.W < 0 ∧ ∀ T : NS, T.W < 0 → S.q ≤ T.q

/-- Exact statement of `thm:topheavyq5`. -/
def Topheavyq5Statement : Prop :=
  ∀ S : NS, MinDepthCounterexample S →
    (S.q = 4 → 30 ≤ S.L.card) ∧ (S.q = 5 → 36 ≤ S.L.card) ∧
    (S.q = 6 → 38 ≤ S.L.card) ∧ (S.q = 7 → 37 ≤ S.L.card) ∧
    (S.q = 8 → 42 ≤ S.L.card) ∧ (S.q = 9 → 45 ≤ S.L.card) ∧
    (S.q = 10 → 49 ≤ S.L.card)

/-- **Paper 19 `thm:topheavyq5`**, conditional on `Topheavyq5Statement`. -/
theorem thm_topheavyq5 (h : Topheavyq5Statement) : Topheavyq5Statement := h

/-- Exact statement of `thm:L19`. -/
def L19Statement : Prop :=
  ∀ S : NS, S.L.card ≤ 19 → 0 ≤ S.W

/-- **Paper 19 `thm:L19`**, conditional on `L19Statement`. -/
theorem thm_L19 (h : L19Statement) : L19Statement := h

/-- `f(ρ,z₂,z₁)` from the paper: maximum over disjoint `U,V ⊆ [0,ρ)` of
the number of pairs `(u,v)∈U×V` with `u+v ≥ ρ-1`. -/
def fRho (rho z2 z1 : ℕ) : ℕ := by
  classical
  let S := Finset.range rho
  exact (S.powersetCard z2 ×ˢ S.powersetCard z1).filter
    (fun p => Disjoint p.1 p.2) |>.sup
      (fun p => (((p.1 ×ˢ p.2).filter
        (fun q => rho - 1 ≤ q.1 + q.2)).card))

/-- `c_5(ρ,z₂)` for `a₂` and `m`. -/
def c5 (m a2 rho z2 : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (a2 - z2) ×ˢ Finset.Icc 1 (a2 - z2)).filter
    (fun p => p.1 ≤ p.2 ∧ m - 1 - rho < p.1 + p.2)).card

/-- `g(ρ,z₂)`. -/
def gRho (rho z2 : ℕ) : ℕ := by
  classical
  exact ((Finset.range z2 ×ˢ Finset.range z2).filter
    (fun p => p.1 ≤ p.2 ∧
      rho - 1 ≤ (rho - z2 + p.1) + (rho - z2 + p.2))).card

/-- `a₃(S)`, number of residues `r > r*` with deficit `2`. -/
def a3S (S : NS) : ℕ := by
  classical
  exact ((Finset.Icc 1 (S.mult - 1)).filter
    (fun r => Paper9.rstar S < r ∧ Paper9.deficit S r = 2)).card

/-- `b₃(S)`, number of residues `r > r*` with deficit `1`. -/
def b3S (S : NS) : ℕ := by
  classical
  exact ((Finset.Icc 1 (S.mult - 1)).filter
    (fun r => Paper9.rstar S < r ∧ Paper9.deficit S r = 1)).card

/-- Exact statement of `lem:RB`. -/
def RBStatement : Prop :=
  ∀ S : NS, S.q = 4 →
    let a1 := aCount S 1
    let a2 := aCount S 2
    let a3 := aCount S 3
    let n0 := S.mult - 1 - hDeficit S
    ∀ z2 z1 c : ℕ,
      z2 ≤ min a2 S.rho → z1 ≤ min a1 (S.rho - z2) →
      c ≤ gRho S.rho z2 →
      let P1 := c + (a3 * a2 + Nat.choose (a3 + 1) 2)
      let P0 := Nat.choose (a2 + 1) 2 - c - c5 S.mult a2 S.rho z2 +
        fRho S.rho z2 z1 + (a3 * a1 + a3 * a2)
      let P2 := Nat.choose (a3 + 1) 2
      S.mult - S.embeddingDim ≤
        min a1 P1 + min a2 P2 + min n0 P0

/-- **Paper 19 `lem:RB`**, conditional on `RBStatement`. -/
theorem lem_RB (h : RBStatement) : RBStatement := h

/-- Exact statement of `lem:B3witness`. -/
def B3WitnessStatement : Prop :=
  ∀ S : NS, S.q = 4 →
    let a1 := aCount S 1
    let a2 := aCount S 2
    let a3 := aCount S 3
    S.mult - S.embeddingDim ≤
      (a3 * a2 + Nat.choose (a3 + 1) 2) +
      (Nat.choose (a2 + 1) 2 + a3 * a1) +
      min (fRho S.rho a2 a1) S.rho

/-- **Paper 19 `lem:B3witness`**, conditional on `B3WitnessStatement`. -/
theorem lem_B3witness (h : B3WitnessStatement) : B3WitnessStatement := h

/-- Exact statement of `thm:refinedbound`. -/
def RefinedBoundStatement : Prop :=
  ∀ S : NS, 2 ≤ S.q →
    let h := hDeficit S
    S.mult - S.embeddingDim ≤
      min (NtDef S (S.q - 1))
        ((S.mult - 1 - h) + min (NtDef S S.q)
          (∑ v ∈ Finset.range S.mult,
            min (aCount S v) (NtDef S (v + S.q - 1))))

/-- **Paper 19 `thm:refinedbound`**, conditional on `RefinedBoundStatement`. -/
theorem thm_refinedbound (h : RefinedBoundStatement) : RefinedBoundStatement := h

/-- `U(a,b,ρ)` of `thm:pairbound`. -/
def Uabrho (a b rho : ℕ) : ℕ := by
  classical
  exact ((Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter
    (fun p => p.1 + p.2 ≤ rho)).sup (fun p => p.1 * p.2)

/-- Exact statement of `thm:pairbound` (with `q=4`, deficits in `{1,2}`). -/
def PairBoundStatement : Prop :=
  ∀ S : NS, S.q = 4 →
    (∀ r ∈ Finset.Icc 1 (S.mult - 1), Paper9.deficit S r ≤ 2) →
    let a := aCount S 2
    let b := aCount S 1
    S.mult - S.embeddingDim ≤ Nat.choose (a + 1) 2 + a3S S * b3S S ∧
    Nat.choose (a + 1) 2 + a3S S * b3S S ≤
      Nat.choose (a + 1) 2 + Uabrho a b S.rho

/-- **Paper 19 `thm:pairbound`**, conditional on `PairBoundStatement`. -/
theorem thm_pairbound (h : PairBoundStatement) : PairBoundStatement := h

/-- Corrected statement of `cor:pairboundcell`: the binomial term
`choose(a+1,2)` is included in the comparison (printed inequality omits it). -/
def PairBoundCellStatement : Prop :=
  ∀ S : NS, S.q = 4 →
    (∀ r ∈ Finset.Icc 1 (S.mult - 1), Paper9.deficit S r ≤ 2) →
    let a := aCount S 2
    let b := aCount S 1
    Nat.choose (a + 1) 2 + Uabrho a b S.rho ≤
      (16 * S.mult + S.rho) / 20 →
    0 ≤ S.W

/-- **Paper 19 `cor:pairboundcell`** (corrected), conditional on
`PairBoundCellStatement`. -/
theorem cor_pairboundcell (h : PairBoundCellStatement) :
    PairBoundCellStatement := h

/-- Exact statement of `thm:fixedH` in its fixed-set form: for every
`q=4`, `λ=(2^a,1^b)` semigroup and every admissible `O`, the displayed
cardinality formula holds.  (The sets `F1,W0,Vx` are represented by the
four-tuple predicate below.) -/
def FixedHStatement : Prop :=
  ∀ S : NS, S.q = 4 →
    (∀ r ∈ Finset.Icc 1 (S.mult - 1), Paper9.deficit S r ≤ 2) →
    ∀ H O F1 W0 : Finset ℕ, ∀ V : ℕ → Finset ℕ,
      (∀ r, r ∈ H ↔ r ∈ Finset.Icc 1 (S.mult - 1) ∧
        Paper9.deficit S r = 2) →
      (∀ r, r ∈ O ↔ r ∈ Finset.Icc 1 (S.mult - 1) ∧
        Paper9.deficit S r = 1) →
      F1 ⊆ O → O.card = aCount S 1 ∧ Disjoint O H ∧
        Paper9.rstar S ∉ O →
      S.mult - S.embeddingDim =
        F1.card + ((W0 ∪ O.biUnion V) \ O).card

/-- **Paper 19 `thm:fixedH`**, conditional on `FixedHStatement`. -/
theorem thm_fixedH (h : FixedHStatement) : FixedHStatement := h

/-! ## Section 12: gluing and dilation -/

/-- `T`-Apéry set modulo `k`: elements `x ∈ T` with `x < k` or `x-k ∉ T`. -/
def apMod (T : NS) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (T.conductor + k)).filter
    (fun x => x ∈ T ∧ (x < k ∨ x - k ∉ T))

/-- Proper gluing `S = k₁S₁ + k₂S₂`. -/
def IsGluing (S : NS) (k1 k2 : ℕ) (S1 S2 : NS) : Prop :=
  2 ≤ k1 ∧ 2 ≤ k2 ∧ Nat.Coprime k1 k2 ∧ k1 ∈ S2 ∧ k2 ∈ S1 ∧
  S.carrier = {x : ℕ | ∃ a ∈ S1, ∃ b ∈ S2, x = k1 * a + k2 * b}

/-- The λ-value extended by zero on negative integers. -/
def lamZ (T : NS) (z : ℤ) : ℤ :=
  if z < 0 then 0 else (T.lam z.toNat : ℤ)

/-- Exact statement of `thm:gluingbasic`. -/
def GluingBasicProp : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    S.apery = ((S1.apery ×ˢ apMod S2 k1).image
      (fun p => k1 * p.1 + k2 * p.2)) ∧
    S.frob = k1 * S1.frob + k2 * S2.frob + k1 * k2 ∧
    S.conductor = k1 * S1.conductor + k2 * S2.conductor +
      (k1 - 1) * (k2 - 1) ∧
    S.genus = k1 * S1.genus + k2 * S2.genus +
      (k1 - 1) * (k2 - 1) / 2 ∧
    S.L.card = k1 * S1.L.card + k2 * S2.L.card +
      (k1 - 1) * (k2 - 1) / 2

/-- **Paper 19 `thm:gluingbasic`**, conditional on `GluingBasicProp`. -/
theorem thm_gluingbasic (h : GluingBasicProp) : GluingBasicProp := h

/-- Exact statement of `thm:gluingpf`. -/
def GluingPFStatement : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    S.PF = (S1.PF ×ˢ S2.PF).image
        (fun p => k1 * p.1 + k2 * p.2 + k1 * k2) ∧
    Function.Injective (fun p : ℕ × ℕ => k1 * p.1 + k2 * p.2 + k1 * k2) ∧
    S.type = S1.type * S2.type ∧
    ∀ f ∈ S.PF, f < S.mult → False

/-- **Paper 19 `thm:gluingpf`**, conditional on `GluingPFStatement`. -/
theorem thm_gluingpf (h : GluingPFStatement) : GluingPFStatement := h

/-- Exact statement of `thm:gluinglambda`. -/
def GluingLambdaStatement : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    S.Ktop = 1 ∧ S.type = S1.type * S2.type ∧
    ∀ f : ℕ,
      S.lam f = ((apMod S2 k1).sum
        (fun b => lamZ S1 (((f : ℤ) - (k2 : ℤ) * (b : ℤ)) / (k1 : ℤ)))).toNat

/-- **Paper 19 `thm:gluinglambda`**, conditional on `GluingLambdaStatement`. -/
theorem thm_gluinglambda (h : GluingLambdaStatement) : GluingLambdaStatement := h

/-- Exact statement of `cor:gluingeliahou`. -/
def GluingEliahouStatement : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    (∀ p ∈ S.primitives, p < S.conductor) ∧
    S.Pleft.card = S.embeddingDim ∧ S.p S.q = 0 ∧ S.dq = S.mult ∧
    S.W0 = S.W

/-- **Paper 19 `cor:gluingeliahou`**, conditional on `GluingEliahouStatement`. -/
theorem cor_gluingeliahou (h : GluingEliahouStatement) :
    GluingEliahouStatement := h

/-- Exact statement of `cor:gluingconj49`. -/
def GluingConj49Statement : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    (S.embeddingDim : ℤ) - 1 + S.sigma - (S.type : ℤ) =
      (S.embeddingDim : ℤ) - 2 +
        ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
          ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) ∧
    (S.embeddingDim : ℤ) - 2 ≤ (S.embeddingDim : ℤ) - 1 + S.sigma - (S.type : ℤ) ∧
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma

/-- **Paper 19 `cor:gluingconj49`**, conditional on `GluingConj49Statement`. -/
theorem cor_gluingconj49 (h : GluingConj49Statement) :
    GluingConj49Statement := h

/-- Exact statement of `prop:gluingbound`. -/
def GluingBoundStatement : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    S.embeddingDim ≤ S.type →
    let d := S.type + 1 - S.embeddingDim
    (2 : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) +
      ((S.embeddingDim : ℤ) - 2) *
        (((k1 * k2 + 3 * k1 + 3 * k2 + 1 : ℕ) : ℤ) / 2 -
          (k1 * S1.frob : ℤ) - (k2 * S2.frob : ℤ)) ≤
      S.Theta - ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
        (S.lam f : ℤ)

/-- **Paper 19 `prop:gluingbound`**, conditional on `GluingBoundStatement`. -/
theorem prop_gluingbound (h : GluingBoundStatement) : GluingBoundStatement := h

/-- Exact statement of `cor:gluingconj52`. -/
def GluingConj52Statement : Prop :=
  ∀ (S S1 S2 : NS) (k1 k2 : ℕ),
    IsGluing S k1 k2 S1 S2 → S.mult = k1 * S1.mult →
    S.embeddingDim ≤ S.type →
    min k1 k2 ≥ 8 * max S1.frob S2.frob →
    S.Theta ≥ ∑ f ∈ S.PF.filter (fun f => f < S.maxL), (S.lam f : ℤ)

/-- **Paper 19 `cor:gluingconj52`**, conditional on `GluingConj52Statement`. -/
theorem cor_gluingconj52 (h : GluingConj52Statement) :
    GluingConj52Statement := h

/-- Dilation `S = dS' + aℕ`. -/
def IsDilation (S S' : NS) (d a : ℕ) : Prop :=
  2 ≤ d ∧ 2 ≤ a ∧ Nat.Coprime a d ∧
  S.carrier = {x : ℕ | ∃ y ∈ S', ∃ k : ℕ, x = d * y + a * k}

/-- `T = S' + aℕ` (as a carrier condition on an existing semigroup). -/
def IsDilT (S' : NS) (a : ℕ) (T : NS) : Prop :=
  T.carrier = {x : ℕ | ∃ y ∈ S', ∃ k : ℕ, x = y + a * k}

/-- Exact statement of `thm:dilationbasic`. -/
def DilationBasicStatement : Prop :=
  ∀ (S S' T : NS) (d a : ℕ),
    IsDilation S S' d a → IsDilT S' a T →
    S.frob = d * T.frob + a * (d - 1) ∧
    S.conductor = d * T.conductor + (a - 1) * (d - 1) ∧
    S.genus = d * T.genus + (a - 1) * (d - 1) / 2 ∧
    S.L.card = d * T.L.card + (a - 1) * (d - 1) / 2

/-- **Paper 19 `thm:dilationbasic`**, conditional on `DilationBasicStatement`. -/
theorem thm_dilationbasic (h : DilationBasicStatement) :
    DilationBasicStatement := h

/-- Exact statement of `thm:dilationpf`. -/
def DilationPFStatement : Prop :=
  ∀ (S S' T : NS) (d a : ℕ),
    IsDilation S S' d a → IsDilT S' a T →
    S.PF = T.PF.image (fun f => d * f + a * (d - 1)) ∧
    S.type = T.type ∧ S.Ktop = 1 ∧
    S.mult - 1 - S.type = S.mult - 1 - T.type

/-- **Paper 19 `thm:dilationpf`**, conditional on `DilationPFStatement`. -/
theorem thm_dilationpf (h : DilationPFStatement) : DilationPFStatement := h

/-- Exact statement of `thm:dilationlambda`. -/
def DilationLambdaStatement : Prop :=
  ∀ (S S' T : NS) (d a : ℕ),
    IsDilation S S' d a → IsDilT S' a T →
    ∀ f : ℕ,
      S.lam f = ∑ k ∈ Finset.range d,
        T.lam ((f - a * k) / d)

/-- **Paper 19 `thm:dilationlambda`**, conditional on `DilationLambdaStatement`. -/
theorem thm_dilationlambda (h : DilationLambdaStatement) :
    DilationLambdaStatement := h

/-- Exact statement of `cor:dilationconj49`. -/
def DilationConj49Statement : Prop :=
  ∀ (S S' T : NS) (d a : ℕ),
    IsDilation S S' d a → IsDilT S' a T →
    (S.embeddingDim : ℤ) - 2 ≤
      (S.embeddingDim : ℤ) - 1 + S.sigma - (S.type : ℤ) ∧
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma

/-- **Paper 19 `cor:dilationconj49`**, conditional on
`DilationConj49Statement`. -/
theorem cor_dilationconj49 (h : DilationConj49Statement) :
    DilationConj49Statement := h

end

end Paper19Open
end NumericalSemigroup
