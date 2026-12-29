import NumericalSemigroup.Basic
import NumericalSemigroup.Paper7Core
import NumericalSemigroup.Paper7Identities
import NumericalSemigroup.Paper7Truncation
import NumericalSemigroup.Paper9Core
import NumericalSemigroup.Paper9Criterion
import NumericalSemigroup.Paper9LevelPair
import NumericalSemigroup.Paper9Sparse
import NumericalSemigroup.Paper12Boolean
import NumericalSemigroup.Paper14Core
import NumericalSemigroup.Paper14Macaulay
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.Paper31Core
import NumericalSemigroup.Depth4Concentrated
import NumericalSemigroup.Paper5Audit
import NumericalSemigroup.Paper5Done
import NumericalSemigroup.Paper6Corrected

/-!
# Paper 15 (`wilf-topheavy-boundary`, v23): core definitions

This module fixes the notation of Paper 15 on the project `NS` base and
reuses the established Paper 7/9/14 API.  It defines the closed-form profile
bound `Φ_q(n)`, the necessary conditions (N1)--(N5) in semigroup and
signature form, and the signature/type arithmetic used by the finite
enumeration and search bridges.  No new axiom, `sorry`, `admit` or
`native_decide` occurs.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper15

noncomputable section

/-! ## Notation and profile constant -/

/-- The paper's closed form `Φ_q(n) = n^2 - C(n+q-2, q-1)` for `q ≥ 4`. -/
def Phi (q n : ℕ) : ℤ := Paper12.phi q n

/-- `Φ_q(n)` agrees with the existing `FinalConditional.Phi` for `q ≥ 4`. -/
lemma Phi_eq_final (q n : ℕ) (hq : 4 ≤ q) :
    Phi q n = FinalConditional.Phi q n :=
  Paper12.phi_eq_final q n hq

/-- `|L(S)|`. -/
def Lcard (S : NS) : ℕ := S.L.card

/-- `n = |P ∩ L|` (`Pleft`). -/
def nLeft (S : NS) : ℕ := S.Pleft.card

/-- `e = |P|`. -/
def emb (S : NS) : ℕ := S.embeddingDim

/-- `H = ∑_{i=0}^{q-1} α_i`. -/
def Htot (S : NS) : ℕ := Paper7.H S

/-- `D_0 = H - n`. -/
def D0 (S : NS) : ℕ := Paper9.Dred S

/-- `m_0 = H + α_q`. -/
def m0 (S : NS) : ℕ := Paper9.m0S S

/-- `δ = |L(T)| - (q-1)`. -/
def delta (S : NS) (hq : 4 ≤ S.q) : ℕ := Paper9.delta S hq

/-- `p_1 = α_1 + 1`. -/
def p1 (S : NS) : ℕ := S.p 1

/-- `p_{q-1}(T) = p_{q-1} + p_q + α_q`. -/
def pPredT (S : NS) : ℕ := S.p (S.q - 1) + S.p S.q + S.alpha S.q

/-- `n(T) = n - p_{q-1}`. -/
def nTrunc (S : NS) : ℕ := nLeft S - S.p (S.q - 1)

/-- The unordered pair multiplicity `Π(j,k)` at levels `j ≤ k` for a
semigroup: `C(α_j+1,2)` if `j = k`, `α_j α_k` otherwise. -/
def pairPiNS (S : NS) (j k : ℕ) : ℕ :=
  if j = k then Nat.choose (S.alpha j + 1) 2 else S.alpha j * S.alpha k

/-- The pair sum over levels `j ≤ k` with `j + k = d`. -/
def pairCapNS (S : NS) (q d : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (q - 1),
    ∑ k ∈ Finset.Icc j (q - 1),
      if j + k = d then pairPiNS S j k else 0

/-- The carry capacity `cap_s` of condition (N5).  The pair `(1,1)` is
excluded from the `κ = -1` term as in the paper. -/
def capNS (S : NS) (s : ℕ) : ℕ :=
  let I1 := S.mult - S.rho - 1
  let pairm1 := if s + 1 = 2 then 0 else pairCapNS S S.q (s + 1)
  min S.rho pairm1 +
    min S.mult (pairCapNS S S.q s) +
    min I1 (pairCapNS S S.q (s - 1))

/-! ## Abstract signatures -/

/-- A signature tuple `(α_1,...,α_{q-1}, p_2,...,p_{q-1}, α_q, p_q, m, e)` of
Definition `def:signature`.  The arrays `a` and `p` are total functions of
the level; only indices in the ranges `1 ≤ i ≤ q-1` and `2 ≤ i ≤ q-1` are
used. -/
structure Sig where
  q : ℕ
  a : ℕ → ℕ
  p : ℕ → ℕ
  aq : ℕ
  pq : ℕ
  m : ℕ
  e : ℕ

namespace Sig

/-- `n = α_1 + 1 + ∑_{i=2}^{q-1} p_i`. -/
def n (s : Sig) : ℕ :=
  s.a 1 + 1 + ∑ i ∈ Finset.Icc 2 (s.q - 1), s.p i

/-- `D_0 = ∑_{i=2}^{q-1} (α_i - p_i)`. -/
def D0 (s : Sig) : ℕ :=
  ∑ i ∈ Finset.Icc 2 (s.q - 1), (s.a i - s.p i)

/-- `H = n + D_0`. -/
def H (s : Sig) : ℕ := s.n + s.D0

/-- `δ = ∑_{i=1}^{q-2} (q-1-i) α_i`. -/
def delta (s : Sig) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (s.q - 2), (s.q - 1 - i) * s.a i

/-- `|L| = q + ∑_{i=1}^{q-1} (q-i) α_i`. -/
def Lsum (s : Sig) : ℕ :=
  s.q + ∑ i ∈ Finset.Icc 1 (s.q - 1), (s.q - i) * s.a i

/-- `A_0 = (q-n) D_0 + q α_q - n(n-1+δ)`. -/
def A0 (s : Sig) : ℤ :=
  Paper9.A0 (s.q : ℤ) (s.n : ℤ) (s.D0 : ℤ) (s.delta : ℤ) (s.aq : ℤ)

/-- `B_0 = (q-1) D_0 - (n+α_q) δ`. -/
def B0 (s : Sig) : ℤ :=
  Paper9.B0 (s.q : ℤ) (s.n : ℤ) (s.D0 : ℤ) (s.delta : ℤ) (s.aq : ℤ)

/-- `p_{q-1}(T) = p_{q-1} + p_q + α_q`. -/
def pPredT (s : Sig) : ℕ := s.p (s.q - 1) + s.pq + s.aq

/-- `n(T) = n - p_{q-1}`. -/
def nT (s : Sig) : ℕ := s.n - s.p (s.q - 1)

/-- `A = A_0 - p_q (H+δ-1)`. -/
def A (s : Sig) : ℤ :=
  s.A0 - (s.pq : ℤ) * ((s.H : ℤ) + (s.delta : ℤ) - 1)

/-- `B = B_0 - p_q δ`. -/
def B (s : Sig) : ℤ := s.B0 - (s.pq : ℤ) * (s.delta : ℤ)

/-- `p_min` of Theorem `thm:criterion`. -/
def pmin (s : Sig) : ℤ :=
  Paper9.pMinGen (s.q : ℤ) (s.n : ℤ) (s.H : ℤ) (s.D0 : ℤ)
    (s.delta : ℤ) (s.aq : ℤ)

/-- `p_max` of Theorem `thm:criterion`. -/
def pmax (s : Sig) : ℤ :=
  Paper9.pMaxGen (s.q : ℤ) (s.n : ℤ) (s.H : ℤ) (s.D0 : ℤ)
    (s.delta : ℤ) (s.aq : ℤ)

/-- `W_0 = ρ - A_0` (equation `(eq:W0)`). -/
def W0 (s : Sig) (rho : ℕ) : ℤ := (rho : ℤ) - s.A0

/-- `W_0(T) = ρ - B - p_{q-1}(T) δ` (equation `(eq:W0)`). -/
def W0T (s : Sig) (rho : ℕ) : ℤ :=
  (rho : ℤ) - s.B - (s.pPredT : ℤ) * (s.delta : ℤ)

/-- The pair multiplicity for a signature. -/
def pairPi (s : Sig) (j k : ℕ) : ℕ :=
  if j = k then Nat.choose (s.a j + 1) 2 else s.a j * s.a k

/-- The pair sum over levels `j ≤ k` with `j + k = d`. -/
def pairCap (s : Sig) (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (s.q - 1),
    ∑ k ∈ Finset.Icc j (s.q - 1),
      if j + k = d then s.pairPi j k else 0

/-- The capacity `cap_s` for a signature and remainder `ρ`. -/
def cap (s : Sig) (rho : ℕ) (t : ℕ) : ℕ :=
  let I1 := s.m - rho - 1
  let pairm1 := if t + 1 = 2 then 0 else s.pairCap (t + 1)
  min rho pairm1 +
    min s.m (s.pairCap t) +
    min I1 (s.pairCap (t - 1))

end Sig

/-- The arithmetic signature/row conditions (N1)--(N5) of Section 3 for an
abstract signature `sig` and remainder `rho` at cell length `L0`. -/
def RowArith (L0 : ℕ) (sig : Sig) (rho : ℕ) : Prop :=
  4 ≤ sig.q ∧
  (∀ i, ¬ (1 ≤ i ∧ i ≤ sig.q - 1) → sig.a i = 0) ∧
  (∀ i, ¬ (2 ≤ i ∧ i ≤ sig.q - 1) → sig.p i = 0) ∧
  (∀ i, 2 ≤ i → i ≤ sig.q - 1 → sig.p i ≤ sig.a i) ∧
  sig.Lsum = L0 ∧
  sig.m = sig.H + sig.aq + sig.pq ∧
  sig.e = sig.n + sig.pq ∧
  5 ≤ sig.n ∧ 20 ≤ sig.m ∧ 3 * sig.e < sig.m ∧ rho ≤ sig.m - 2 ∧
  1 ≤ sig.aq ∧ 2 ≤ sig.nT ∧
  Phi sig.q sig.n ≤ sig.W0 rho ∧
  (if sig.q = 4 then (0 : ℤ) else Phi (sig.q - 1) sig.nT) ≤ sig.W0T rho ∧
  sig.pmin ≤ (sig.pq : ℤ) ∧ (sig.pq : ℤ) ≤ sig.pmax ∧
  (0 : ℤ) ≤ (rho : ℤ) ∧ sig.B ≤ (rho : ℤ) ∧ (rho : ℤ) ≤ sig.A - 1 ∧
  (rho : ℤ) ≤ (sig.m : ℤ) - 2 ∧
  (∀ t, 2 ≤ t → t ≤ sig.q - 1 → sig.a t - sig.p t ≤ sig.cap rho t) ∧
  sig.aq ≤ sig.cap rho sig.q

/-! ## Necessary conditions (N1)--(N5) for a numerical semigroup -/

/-- Conditions (N1)--(N5) at a chosen depth proof `4 ≤ S.q`. -/
def N1toN5At (S : NS) (hq : 4 ≤ S.q) : Prop :=
  let T := GeneralTruncation.truncNS S hq
  5 ≤ nLeft S ∧ 20 ≤ S.mult ∧ 3 * emb S < S.mult ∧ S.rho ≤ S.mult - 2 ∧
  1 ≤ S.alpha S.q ∧ 2 ≤ nTrunc S ∧
  Phi S.q (nLeft S) ≤ S.W0 ∧
  (if S.q = 4 then (0 : ℤ) else Phi (S.q - 1) (nTrunc S)) ≤ T.W0 ∧
  Paper9.pMin S hq ≤ (S.p S.q : ℤ) ∧ (S.p S.q : ℤ) ≤ Paper9.pMax S hq ∧
  (0 : ℤ) ≤ (S.rho : ℤ) ∧
  Paper9.Bparam S hq (S.p S.q : ℤ) ≤ (S.rho : ℤ) ∧
  (S.rho : ℤ) ≤ Paper9.Aparam S hq (S.p S.q : ℤ) - 1 ∧
  (S.rho : ℤ) ≤ (S.mult : ℤ) - 2 ∧
  (∀ s, 2 ≤ s → s ≤ S.q - 1 → S.alpha s - S.p s ≤ capNS S s) ∧
  S.alpha S.q ≤ capNS S S.q

/-- Conditions (N1)--(N5) for a numerical semigroup. -/
def N1toN5 (S : NS) : Prop := ∃ hq : 4 ≤ S.q, N1toN5At S hq

/-- `S` is a minimal-depth counterexample in the paper's sense:
`W(S) < 0` and the conductor truncation has nonnegative Wilf number. -/
def IsMinimalCounterexample (S : NS) : Prop :=
  S.W < 0 ∧ ∃ hq : 4 ≤ S.q, 0 ≤ (GeneralTruncation.truncNS S hq).W

namespace IsMinimalCounterexample

lemma W_neg {S : NS} (h : IsMinimalCounterexample S) : S.W < 0 := h.1

lemma q_ge_four (h3 : Paper7.RecQ3W0Nonneg) {S : NS}
    (h : IsMinimalCounterexample S) : 4 ≤ S.q :=
  Paper7.depth_ge_four_of_W_neg h3 S h.1

lemma trunc_W_nonneg {S : NS} (hq : 4 ≤ S.q)
    (h : IsMinimalCounterexample S) :
    0 ≤ (GeneralTruncation.truncNS S hq).W := by
  obtain ⟨hq', hW⟩ := h.2
  simpa using hW

end IsMinimalCounterexample

/-- A counterexample of globally minimal depth (Paper 7's stronger notion:
no counterexample has smaller depth).  This implies the preceding local
minimal-depth property and is used where the paper invokes minimality
against an arbitrary lower-depth counterexample. -/
def IsGlobalMinimalCounterexample (S : NS) : Prop :=
  Paper7.IsMinimalCounterexample S

lemma IsGlobalMinimalCounterexample.toLocal (h3 : Paper7.RecQ3W0Nonneg) {S : NS}
    (h : IsGlobalMinimalCounterexample S) : IsMinimalCounterexample S := by
  rcases h with ⟨hW, hmin⟩
  have hq : 4 ≤ S.q := Paper7.depth_ge_four_of_W_neg h3 S hW
  refine ⟨hW, hq, ?_⟩
  by_contra hnot
  have hTneg : (GeneralTruncation.truncNS S hq).W < 0 := lt_of_not_ge hnot
  have hle := hmin (GeneralTruncation.truncNS S hq) hTneg
  have hTq := GeneralTruncation.truncNS_q S hq
  omega

/-- Concentrated profile of Paper 15 (all levels `2 ≤ j ≤ q-1` have `p_j = 0`). -/
def IsConcentrated (S : NS) : Prop := Paper9.IsConcentrated S

end

end Paper15
end NumericalSemigroup
