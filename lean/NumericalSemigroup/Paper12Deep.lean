import NumericalSemigroup.Paper12Core

set_option maxHeartbeats 800000

/-!
# Paper 12: depths 16--28 and finite scan interfaces

This candidate separates proved structural reductions from finite certificates.
A `DepthReduction` is the analytic/certificate input for the interior cases
`3 ≤ n ≤ q`; it is never asserted globally.  The induction through the small
`n`, top-layer, and large-`n` cases is proved from the existing project API.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- The corrected general-profile bound at one depth. -/
def CorrectedBound (q : ℕ) : Prop :=
  ∀ S : NS, S.q = q → 1 ≤ S.Pleft.card → Bq q S.Pleft.card ≤ S.W0

/-- The all-depth positive-top-layer theorem, retained as an explicit input. -/
def TopLayerAllQ : Prop :=
  ∀ S : NS, 10 ≤ S.q → 0 < S.p (S.q - 1) → 2 ≤ S.Pleft.card →
    Bq S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ)

/-- Support in levels one and two, with the exact cardinality convention used
at the boundary. -/
def IsSupport12 (S : NS) : Prop :=
  S.p 1 + S.p 2 = S.Pleft.card ∧
    ∀ j, 3 ≤ j → j < S.q → S.p j = 0

/-- The non-exceptional boundary theorem.  Its previous-depth input is kept
explicit, just as in the proof of `thm:qboundary`. -/
def BoundaryAllQ : Prop :=
  ∀ S : NS, 11 ≤ S.q → S.p (S.q - 1) = 0 →
    (S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q) →
    ¬ (IsSupport12 S ∧ 1 ≤ S.p 2) → CorrectedBound (S.q - 1) →
    Bq S.q S.Pleft.card ≤ S.W0

/-- All interior inputs at depth `q`: cap/boolean/margin/residual certificates,
the boundary theorem, and the concentrated bound.  Finite packages below are
used to establish instances of this predicate; no instance is postulated here. -/
def DepthReduction (q : ℕ) : Prop :=
  CorrectedBound (q - 1) →
    ∀ S : NS, S.q = q → 3 ≤ S.Pleft.card → S.Pleft.card ≤ q →
      S.p (q - 1) = 0 → Bq q S.Pleft.card ≤ S.W0

/-- A corrected bound at depth `q-1` discharges the all-profile induction
input used by the existing large-`n` theorem at depth `q`. -/
theorem deepLargeNInductionAt_of_correctedBound (q : ℕ) (hq : 5 ≤ q)
    (hprev : CorrectedBound (q - 1)) : Paper8.LargeNInductionAt q := by
  intro T hT hn
  have hn1 : 1 ≤ T.Pleft.card := by omega
  have hb := hprev T hT hn1
  have heq : Bq (q - 1) T.Pleft.card = Phi (q - 1) T.Pleft.card :=
    (lem_criterion (q - 1) T.Pleft.card (by omega) hn1).2
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  change Phi (q - 1) T.Pleft.card ≤ T.W0
  rwa [← heq]

/-- The common five-case induction used by depths sixteen through twenty-eight. -/
theorem correctedBound_of_depthReduction {q : ℕ} (hq : 11 ≤ q)
    (htop : TopLayerAllQ) (hred : DepthReduction q)
    (hprev : CorrectedBound (q - 1)) : CorrectedBound q := by
  intro S hSq hn
  by_cases hn1 : S.Pleft.card = 1
  · have hb : Bq q 1 = 0 := Bq_one q (by omega)
    rw [hn1, hb, N2General.n1_W0_eq_rho S hn1]
    exact Int.natCast_nonneg S.rho
  by_cases hn2 : S.Pleft.card = 2
  · have hb : Bq q S.Pleft.card ≤ 0 := by
      rw [hn2]
      exact Bq_nonpos (by omega) (by omega)
    exact hb.trans (Paper8.thm_n2 S (by omega) hn2)
  have hn3 : 3 ≤ S.Pleft.card := by omega
  by_cases hp : S.p (q - 1) = 0
  · by_cases hle : S.Pleft.card ≤ q
    · exact hred hprev S hSq hn3 hle hp
    · have hnlarge : S.q + 1 ≤ S.Pleft.card := by omega
      have hpS : S.p (S.q - 1) = 0 := by simpa [hSq] using hp
      have hpi : 9 ≤ S.q → Paper8.LargeNInductionAt S.q := by
        intro _
        rw [hSq]
        exact deepLargeNInductionAt_of_correctedBound q (by omega) hprev
      have hl := cor_largen S (by omega) hpS hnlarge hpi
      have heq : Bq q S.Pleft.card = Phi q S.Pleft.card :=
        (lem_criterion q S.Pleft.card (by omega) (by omega)).2
          (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      rw [heq]
      simpa [hSq] using hl
  · have hpS : 0 < S.p (S.q - 1) := by
      have hp' : S.p (S.q - 1) ≠ 0 := by simpa [hSq] using hp
      exact Nat.pos_of_ne_zero hp'
    have ht := htop S (by omega) hpS (by omega)
    have ht' : Bq q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
      simpa [hSq] using ht
    linarith [Int.natCast_nonneg S.rho]

/-- Conditional `thm:q16all`; the depth-fifteen input comes from the preceding
package and `h16` packages the depth-sixteen interior reduction. -/
theorem thm_q16all (htop : TopLayerAllQ) (h16 : DepthReduction 16)
    (h15 : CorrectedBound 15) : CorrectedBound 16 :=
  correctedBound_of_depthReduction (by omega) htop h16 h15

/-- Conditional `thm:q17all`. -/
theorem thm_q17all (htop : TopLayerAllQ) (h17red : DepthReduction 17)
    (h16 : CorrectedBound 16) : CorrectedBound 17 :=
  correctedBound_of_depthReduction (by omega) htop h17red h16

/-- Conditional `cor:q18boundary`.  The source proof mentions only
`thm:qboundary`; the positive-top-layer branch additionally requires
`thm:toplayerallq`, represented by `htop`. -/
theorem cor_q18boundary (htop : TopLayerAllQ) (hb : BoundaryAllQ)
    (h17 : CorrectedBound 17) (S : NS) (hSq : S.q = 18)
    (hn : S.Pleft.card = 17 ∨ S.Pleft.card = 18)
    (hex : ¬ (IsSupport12 S ∧ 1 ≤ S.p 2)) : Bq 18 S.Pleft.card ≤ S.W0 := by
  by_cases hp : S.p 17 = 0
  · have hb' := hb S (by omega) (by simpa [hSq] using hp)
      (by simpa [hSq] using hn) hex (by simpa [hSq] using h17)
    simpa [hSq] using hb'
  · have hpS : 0 < S.p (S.q - 1) := by
      have hp' : S.p (S.q - 1) ≠ 0 := by simpa [hSq] using hp
      exact Nat.pos_of_ne_zero hp'
    have ht := htop S (by omega) hpS (by omega)
    have ht' : Bq 18 S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
      simpa [hSq] using ht
    linarith [Int.natCast_nonneg S.rho]

/-- Conditional `thm:q18to22`, with each depth reduction explicit. -/
theorem thm_q18to22 (htop : TopLayerAllQ)
    (hred : ∀ q, 18 ≤ q → q ≤ 22 → DepthReduction q)
    (h17 : CorrectedBound 17) :
    CorrectedBound 18 ∧ CorrectedBound 19 ∧ CorrectedBound 20 ∧
      CorrectedBound 21 ∧ CorrectedBound 22 := by
  have h18 := correctedBound_of_depthReduction (q := 18) (by omega) htop
    (hred 18 (by omega) (by omega)) h17
  have h19 := correctedBound_of_depthReduction (q := 19) (by omega) htop
    (hred 19 (by omega) (by omega)) h18
  have h20 := correctedBound_of_depthReduction (q := 20) (by omega) htop
    (hred 20 (by omega) (by omega)) h19
  have h21 := correctedBound_of_depthReduction (q := 21) (by omega) htop
    (hred 21 (by omega) (by omega)) h20
  have h22 := correctedBound_of_depthReduction (q := 22) (by omega) htop
    (hred 22 (by omega) (by omega)) h21
  exact ⟨h18, h19, h20, h21, h22⟩

/-- Conditional `thm:q2325` (which in v20 also includes depth twenty-six). -/
theorem thm_q2325 (htop : TopLayerAllQ)
    (hred : ∀ q, 23 ≤ q → q ≤ 26 → DepthReduction q)
    (h22 : CorrectedBound 22) :
    CorrectedBound 23 ∧ CorrectedBound 24 ∧ CorrectedBound 25 ∧
      CorrectedBound 26 := by
  have h23 := correctedBound_of_depthReduction (q := 23) (by omega) htop
    (hred 23 (by omega) (by omega)) h22
  have h24 := correctedBound_of_depthReduction (q := 24) (by omega) htop
    (hred 24 (by omega) (by omega)) h23
  have h25 := correctedBound_of_depthReduction (q := 25) (by omega) htop
    (hred 25 (by omega) (by omega)) h24
  have h26 := correctedBound_of_depthReduction (q := 26) (by omega) htop
    (hred 26 (by omega) (by omega)) h25
  exact ⟨h23, h24, h25, h26⟩

/-- Conditional `thm:q27all`. -/
theorem thm_q27all (htop : TopLayerAllQ) (h27 : DepthReduction 27)
    (h26 : CorrectedBound 26) : CorrectedBound 27 :=
  correctedBound_of_depthReduction (by omega) htop h27 h26

/-- Conditional `thm:q28all`. -/
theorem thm_q28all (htop : TopLayerAllQ) (h28 : DepthReduction 28)
    (h27 : CorrectedBound 27) : CorrectedBound 28 :=
  correctedBound_of_depthReduction (by omega) htop h28 h27

/-! ## Exact diagonal-chain table -/

/-- The prefix-sum value `H_r` of the diagonal-chain calculation. -/
def deepChainH (q n r : ℕ) : ℚ :=
  (q : ℚ) * (Nat.choose (n + r - 2) r : ℚ) -
    ((n : ℚ) - 1) * (Nat.choose (n + r - 2) (r - 1) : ℚ) +
      (n : ℚ) * ((n : ℚ) - 1)

/-- `M_r = max(0,H_2,...,H_r)`, computed by an exact finite fold. -/
def chainPrefixMax (q n r : ℕ) : ℚ :=
  (List.range (r + 1)).foldl
    (fun m s => if 2 ≤ s then max m (deepChainH q n s) else m) 0

/-- The chain cap, including `theta_{q+1}=0`. -/
def deepChainTheta (q n J r : ℕ) : ℚ :=
  if r = q + 1 then 0
  else if r ≤ q + 1 - J then 1
  else ((n : ℚ) - 2) / ((n : ℚ) + (r : ℚ) - 2)

/-- The exact rational `CH(q,n,J)` from `lem:capchaintable`. -/
def chainValue (q n J : ℕ) : ℚ :=
  -((n : ℚ) - 1) * (n : ℚ) - (Nat.choose (n + q - 3) (q - 1) : ℚ) +
    chainPrefixMax q n (q + 1 - J) * (1 - deepChainTheta q n J (q + 1 - J + 1)) +
    Finset.sum (Finset.Icc (q + 1 - J + 1) q) (fun r =>
      chainPrefixMax q n r * (deepChainTheta q n J r - deepChainTheta q n J (r + 1)))

/-- One row of the exact chain table. -/
structure CapChainEntry where
  q : ℕ
  n : ℕ
  J : ℕ
  deriving DecidableEq, Repr

/-- The 19,228 table coordinates `(q,n)`. -/
def IsCapChainCell (q n : ℕ) : Prop :=
  17 ≤ q ∧ q ≤ 200 ∧ 3 ≤ n ∧ n ≤ q - 2

/-- Exact finite predicate for the independent diagonal-chain table.  In
addition to every stored inequality it requires precisely one row per table
coordinate and the published row count. -/
def CapChainTableCheck (entries : List CapChainEntry) : Prop :=
  entries.length = 19228 ∧ entries.Nodup ∧
    (∀ e ∈ entries, IsCapChainCell e.q e.n ∧ 2 ≤ e.J ∧ e.J ≤ e.q - 1 ∧
      chainValue e.q e.n e.J ≤ (Slack e.q e.n : ℚ) ∧
      (3 ≤ e.J → (Slack e.q e.n : ℚ) < chainValue e.q e.n (e.J - 1))) ∧
    ∀ q n, IsCapChainCell q n →
      ∃ e ∈ entries, e.q = q ∧ e.n = n ∧
        ∀ e' ∈ entries, e'.q = q → e'.n = n → e' = e

/-- Conditional `lem:capchaintable`: recover every least chain-table entry and
its two defining inequalities from the explicit finite table predicate. -/
theorem lem_capchaintable (entries : List CapChainEntry)
    (h : CapChainTableCheck entries) :
    entries.length = 19228 ∧
      ∀ q n, 17 ≤ q → q ≤ 200 → 3 ≤ n → n ≤ q - 2 →
        ∃ J, 2 ≤ J ∧ J ≤ q - 1 ∧ chainValue q n J ≤ (Slack q n : ℚ) ∧
          (3 ≤ J → (Slack q n : ℚ) < chainValue q n (J - 1)) := by
  refine ⟨h.1, ?_⟩
  intro q n hq17 hq200 hn3 hnq
  rcases h.2.2.2 q n ⟨hq17, hq200, hn3, hnq⟩ with ⟨e, he, heq, hen, -⟩
  have he' := h.2.2.1 e he
  subst q
  subst n
  exact ⟨e.J, he'.2.1, he'.2.2.1, he'.2.2.2.1, he'.2.2.2.2⟩

/-- The `q ≤ 26` restriction of the chain table.  This is the chain-bound form
used by the depth reductions; rational LP duals have a separate predicate in
`Paper12DeepCertificates.lean`. -/
theorem lem_captable_chain_bounds (entries : List CapChainEntry)
    (h : CapChainTableCheck entries) :
    ∀ q n, 17 ≤ q → q ≤ 26 → 3 ≤ n → n ≤ q - 2 →
      ∃ J, 2 ≤ J ∧ J ≤ q - 1 ∧ chainValue q n J ≤ (Slack q n : ℚ) ∧
        (3 ≤ J → (Slack q n : ℚ) < chainValue q n (J - 1)) := by
  intro q n hq17 hq26 hn3 hnq
  exact (lem_capchaintable entries h).2 q n hq17 (by omega) hn3 hnq

/-! ## Coarse-cell arithmetic -/

/-- A rational cell `(lambda,mu,open)`. -/
structure AlphaCell where
  lam : ℚ
  mu : ℚ
  isOpen : Bool
  deriving DecidableEq, Repr

/-- The four cells used by `lem:coarsecell`. -/
def coarseCells : List AlphaCell :=
  [⟨0, 0, false⟩, ⟨0, 1 / 2, true⟩,
    ⟨1 / 2, 1 / 2, false⟩, ⟨1 / 2, 1, true⟩]

/-- Exact window lower bound from the checker. -/
def cellTmin (c1 : ℤ) (lam mu : ℚ) : ℤ :=
  if 0 ≤ c1 then ⌊(c1 : ℚ) * lam⌋ else ⌊(c1 : ℚ) * mu⌋

/-- Exact window upper bound from the checker. -/
def cellTmax (r : ℕ) (lam : ℚ) : ℤ :=
  ⌈(r : ℚ) - ((r - 1 : ℕ) : ℚ) * lam⌉ - 1

/-- Open-cell integrality correction in the objective constant. -/
def cellExtra (lam : ℚ) (isOpen : Bool) : ℚ :=
  if isOpen then (if lam = 0 then 1 else 1 / (lam.den : ℚ)) else 0

/-- Exact interval, window, and objective containment for one fine/coarse pair. -/
def CoarseCellSound (q : ℕ) (fine coarse : AlphaCell) : Prop :=
  ((fine.lam = fine.mu ∧ fine.isOpen = false) →
      coarse.lam ≤ fine.lam ∧ fine.lam ≤ coarse.mu ∧
        (coarse.isOpen = true → coarse.lam < fine.lam ∧ fine.lam < coarse.mu)) ∧
    (¬ (fine.lam = fine.mu ∧ fine.isOpen = false) →
      coarse.lam ≤ fine.lam ∧ fine.mu ≤ coarse.mu) ∧
    (∀ r ∈ Finset.Icc 2 q,
      (∀ c1 ∈ Finset.Icc (1 - (r : ℤ)) 1,
        cellTmin c1 coarse.lam coarse.mu ≤ cellTmin c1 fine.lam fine.mu) ∧
      cellTmax r fine.lam ≤ cellTmax r coarse.lam) ∧
    ∀ n, n = q - 1 ∨ n = q →
      coarse.lam * (n : ℚ) + cellExtra coarse.lam coarse.isOpen ≤
        fine.lam * (n : ℚ) + cellExtra fine.lam fine.isOpen

/-- Every fine cell has a containing coarse cell with all exact inequalities. -/
def CoarseContainmentCheck (q : ℕ) (fineCells : List AlphaCell) : Prop :=
  ∀ fine ∈ fineCells, ∃ coarse ∈ coarseCells, CoarseCellSound q fine coarse

/-- The complete finite containment scan through depth twenty-eight. -/
def CoarseScanCheck (fineCells : ℕ → List AlphaCell) : Prop :=
  (∀ q ∈ Finset.Icc 5 28, CoarseContainmentCheck q (fineCells q)) ∧
    (∑ q ∈ Finset.Icc 5 28, (fineCells q).length) = 4440

/-- Conditional `lem:coarsecell`: exact containment on all 4,440 fine cells. -/
theorem lem_coarsecell (fineCells : ℕ → List AlphaCell)
    (h : CoarseScanCheck fineCells) :
    (∀ q ∈ Finset.Icc 5 28, CoarseContainmentCheck q (fineCells q)) ∧
      (∑ q ∈ Finset.Icc 5 28, (fineCells q).length) = 4440 := h

/-! ## The boundary counterexample family -/

/-- `K = 2q+1`. -/
def boundaryK (q : ℕ) : ℕ := 2 * q + 1

/-- `m_q = 2(q-1)K^(q-2)+3`. -/
def boundaryM (q : ℕ) : ℕ := 2 * (q - 1) * boundaryK q ^ (q - 2) + 3

/-- `rho_q = m_q-2`. -/
def boundaryRho (q : ℕ) : ℕ := boundaryM q - 2

/-- `c_q = (q-1)m_q+2`. -/
def boundaryC (q : ℕ) : ℕ := (q - 1) * boundaryM q + 2

/-- The common binomial value `d_q = C(2q-2,q-1)`. -/
def boundaryD (q : ℕ) : ℕ := Nat.choose (2 * q - 2) (q - 1)

/-- Semigroup invariants needed from the explicit generator construction.  The
last field is the exact identity `q(|L|-d_q)=q-d_q`; no inequality is hidden
in this record. -/
structure BoundaryFamilyData (q : ℕ) where
  S : NS
  hq : S.q = q
  hmult : S.mult = boundaryM q
  hrho : S.rho = boundaryRho q
  hc : S.conductor = boundaryC q
  hn : S.Pleft.card = q
  hp1 : S.p 1 = 1
  hp2 : S.p 2 = q - 1
  htail : ∀ j, 3 ≤ j → j < q → S.p j = 0
  hdq : S.dq = boundaryD q
  hscale : (q : ℤ) * ((S.L.card : ℤ) - (S.dq : ℤ)) =
    (q : ℤ) - (boundaryD q : ℤ)

/-- The large-multiplicity estimate used for `W_0(S_q)>B_q(q)`. -/
theorem boundaryM_gt (q : ℕ) (hq : 4 ≤ q) :
    q * (q - 1) + 2 < boundaryM q := by
  have hp : (2 * q + 1) ^ 1 ≤ (2 * q + 1) ^ (q - 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  simp only [pow_one] at hp
  unfold boundaryM boundaryK
  nlinarith

/-- `B_q(q)=q^2-C(2q-2,q-1)` for `q≥4`. -/
theorem boundaryFamily_Bq (q : ℕ) (hq : 4 ≤ q) :
    Bq q q = (q : ℤ) ^ 2 - (boundaryD q : ℤ) := by
  have heq : Bq q q = Phi q q :=
    (lem_criterion q q hq (by omega)).2
      (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  rw [heq]
  change FinalConditional.Phi q q = (q : ℤ) ^ 2 - (boundaryD q : ℤ)
  rw [GeneralProfileBands.Phi_closed_form q q hq]
  have harg : q + q - 2 = 2 * q - 2 := by omega
  rw [harg]
  rfl

/-- The exact shifted value of the boundary family. -/
theorem boundaryFamily_W0_sub_rho (data : BoundaryFamilyData q) :
    data.S.W0 - (data.S.rho : ℤ) = (q : ℤ) - (boundaryD q : ℤ) := by
  calc
    data.S.W0 - (data.S.rho : ℤ) =
        (q : ℤ) * ((data.S.L.card : ℤ) - (data.S.dq : ℤ)) := by
      unfold NS.W0
      rw [data.hn, data.hq, data.hdq]
      ring
    _ = (q : ℤ) - (boundaryD q : ℤ) := data.hscale

/-- Conditional `thm:boundaryfamily`.  From the explicit semigroup invariants
we prove the shifted identity, failure of the stronger shifted inequality, and
positivity of the unshifted surplus. -/
theorem thm_boundaryfamily (q : ℕ) (hq : 4 ≤ q) (data : BoundaryFamilyData q) :
    data.S.q = q ∧ data.S.Pleft.card = q ∧ data.S.p 1 = 1 ∧
      data.S.p 2 = q - 1 ∧ data.S.dq = boundaryD q ∧
      data.S.W0 - (data.S.rho : ℤ) =
        (q : ℤ) - (boundaryD q : ℤ) ∧
      data.S.W0 - (data.S.rho : ℤ) = Bq q q - (q : ℤ) * ((q : ℤ) - 1) ∧
      data.S.W0 - (data.S.rho : ℤ) < Bq q q ∧ Bq q q < data.S.W0 := by
  have hw := boundaryFamily_W0_sub_rho data
  have hb := boundaryFamily_Bq q hq
  have hm := boundaryM_gt q hq
  have hmZ : ((q * (q - 1) + 2 : ℕ) : ℤ) < (boundaryM q : ℤ) := by
    exact_mod_cast hm
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at hmZ
  norm_num at hmZ
  have hrho : (data.S.rho : ℤ) = (boundaryM q : ℤ) - 2 := by
    rw [data.hrho]
    unfold boundaryRho
    rw [Nat.cast_sub (by omega : 2 ≤ boundaryM q)]
    norm_num
  refine ⟨data.hq, data.hn, data.hp1, data.hp2, data.hdq, hw, ?_, ?_, ?_⟩
  · rw [hw, hb]
    ring
  · rw [hw, hb]
    have hqpos : 0 < (q : ℤ) * ((q : ℤ) - 1) := by nlinarith
    linarith
  · rw [hb]
    have hw' : data.S.W0 = (data.S.rho : ℤ) + (q : ℤ) - (boundaryD q : ℤ) := by
      linarith
    rw [hw', hrho]
    linarith

/-! ## Exact finite Kunz scans -/

/-- Kunz coordinate `k_i`, with the list storing `k_1,...,k_{m-1}`. -/
def kunzCoord (k : List ℕ) (i : ℕ) : ℕ := k.getD (i - 1) 0

/-- Apéry representative `w_i=i+m*k_i`. -/
def kunzApery (m : ℕ) (k : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else i + m * kunzCoord k i

/-- Direct value-closure Kunz validity and exact depth `max k_i=q`. -/
def KunzVectorValid (m q : ℕ) (k : List ℕ) : Prop :=
  k.length = m - 1 ∧
    (∀ i ∈ Finset.Icc 1 (m - 1), 1 ≤ kunzCoord k i ∧ kunzCoord k i ≤ q) ∧
    (∀ i ∈ Finset.Icc 1 (m - 1), ∀ j ∈ Finset.Icc 1 (m - 1),
      kunzApery m k ((i + j) % m) ≤ kunzApery m k i + kunzApery m k j) ∧
    k.foldl max 0 = q

/-- Exact arithmetic outcome attached to one enumerated Kunz vector. -/
structure KunzScanRow where
  q : ℕ
  m : ℕ
  k : List ℕ
  n : ℕ
  L : ℕ
  dq : ℕ
  rho : ℕ
  e : ℕ
  c : ℕ
  W0 : ℤ
  W : ℤ
  deriving Repr

/-- The listed scan box: `q=26,27,28`, `2≤m≤7`, or `q=29`, `2≤m≤6`. -/
def InKunzScanScope (q m : ℕ) : Prop :=
  ((q = 26 ∨ q = 27 ∨ q = 28) ∧ 2 ≤ m ∧ m ≤ 7) ∨
    (q = 29 ∧ 2 ≤ m ∧ m ≤ 6)

/-- Exact row arithmetic plus both target inequalities. -/
def KunzScanRowValid (r : KunzScanRow) : Prop :=
  InKunzScanScope r.q r.m ∧ KunzVectorValid r.m r.q r.k ∧
    r.W0 = (r.n : ℤ) * (r.L : ℤ) - (r.q : ℤ) * (r.dq : ℤ) + (r.rho : ℤ) ∧
    r.W = (r.e : ℤ) * (r.L : ℤ) - (r.c : ℤ) ∧
    Bq r.q r.n ≤ r.W0 ∧ 0 ≤ r.W

/-- Published census total at one depth. -/
def kunzExpectedCount (q : ℕ) : ℕ :=
  if q = 26 then 5397481 else if q = 27 then 6456743
  else if q = 28 then 7678385 else if q = 29 then 518229 else 0

/-- Exhaustiveness and exact arithmetic for the finite Kunz package.  The
comprehension over vectors is bounded by length and by `1≤k_i≤q`. -/
def KunzScanCheck (rows : List KunzScanRow) : Prop :=
  rows.Nodup ∧
    (∀ r ∈ rows, KunzScanRowValid r) ∧
    (∀ q, q = 26 ∨ q = 27 ∨ q = 28 ∨ q = 29 →
      (rows.filter (fun r => r.q = q)).length = kunzExpectedCount q) ∧
    ∀ q m k, InKunzScanScope q m → KunzVectorValid m q k →
      ∃ r ∈ rows, r.q = q ∧ r.m = m ∧ r.k = k

/-- The semigroup-to-Kunz-row representation needed to apply the finite scan. -/
def KunzRowMatches (S : NS) (r : KunzScanRow) : Prop :=
  S.q = r.q ∧ S.mult = r.m ∧ S.Pleft.card = r.n ∧ S.L.card = r.L ∧
    S.dq = r.dq ∧ S.rho = r.rho ∧ S.embeddingDim = r.e ∧
    S.conductor = r.c ∧ S.W0 = r.W0 ∧ S.W = r.W

/-- Explicit semantic interface for the external enumerator. -/
def KunzScanSemantics (rows : List KunzScanRow) : Prop :=
  KunzScanCheck rows → ∀ S : NS, InKunzScanScope S.q S.mult →
    ∃ r ∈ rows, KunzRowMatches S r

/-- Conditional `thm:kunzscans`: exhaustive finite arithmetic plus the Kunz
representation yields both inequalities for every semigroup in the scan box. -/
theorem thm_kunzscans (rows : List KunzScanRow) (hcheck : KunzScanCheck rows)
    (hsem : KunzScanSemantics rows) (S : NS) (hscope : InKunzScanScope S.q S.mult) :
    Bq S.q S.Pleft.card ≤ S.W0 ∧ 0 ≤ S.W := by
  rcases hsem hcheck S hscope with ⟨r, hr, hmatch⟩
  have hv := hcheck.2.1 r hr
  rcases hmatch with ⟨hq, hm, hn, hL, hdq, hrho, he, hc, hW0, hW⟩
  rw [hq, hn, hW0, hW]
  exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.deepLargeNInductionAt_of_correctedBound
#print axioms NumericalSemigroup.Paper12.correctedBound_of_depthReduction
#print axioms NumericalSemigroup.Paper12.thm_q16all
#print axioms NumericalSemigroup.Paper12.thm_q17all
#print axioms NumericalSemigroup.Paper12.cor_q18boundary
#print axioms NumericalSemigroup.Paper12.thm_q18to22
#print axioms NumericalSemigroup.Paper12.thm_q2325
#print axioms NumericalSemigroup.Paper12.thm_q27all
#print axioms NumericalSemigroup.Paper12.thm_q28all
#print axioms NumericalSemigroup.Paper12.lem_capchaintable
#print axioms NumericalSemigroup.Paper12.lem_coarsecell
#print axioms NumericalSemigroup.Paper12.boundaryM_gt
#print axioms NumericalSemigroup.Paper12.thm_boundaryfamily
#print axioms NumericalSemigroup.Paper12.thm_kunzscans


/-!
## Rational LP certificates and profile-package predicates

The following declarations are in a second namespace block only to keep the
source organized; they are exported from the same `NumericalSemigroup.Paper12`
module.  A model builder is explicit data.  Its semigroup interpretation is a
separate `ProfilePackageSound` hypothesis, so finite dual arithmetic is not
confused with the analytic semigroup-to-LP reduction.
-/

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- A finite rational linear program `A x ≤ u`, `x ≥ 0`, with affine objective. -/
structure LPModel where
  N : ℕ
  M : ℕ
  const : ℚ
  c : Fin N → ℚ
  A : Fin M → Fin N → ℚ
  u : Fin M → ℚ

/-- The sign and column inequalities of a nonpositive dual vector. -/
def DualValid (model : LPModel) (y : Fin model.M → ℚ) : Prop :=
  (∀ i, y i ≤ 0) ∧
    ∀ j, ∑ i, y i * model.A i j ≤ model.c j

/-- Weak duality for the certificate convention used by the exact checkers. -/
theorem dual_bound {model : LPModel} (y : Fin model.M → ℚ)
    (hy : DualValid model y) (x : Fin model.N → ℚ)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, ∑ j, model.A i j * x j ≤ model.u i) :
    model.const + ∑ i, y i * model.u i ≤ model.const + ∑ j, model.c j * x j := by
  have hstep1 : ∑ i, y i * model.u i ≤
      ∑ i, y i * (∑ j, model.A i j * x j) := by
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonpos_left (hAx i) (hy.1 i)
  have hstep2 : ∑ i, y i * (∑ j, model.A i j * x j) =
      ∑ j, (∑ i, y i * model.A i j) * x j := by
    calc
      ∑ i, y i * (∑ j, model.A i j * x j) =
          ∑ i, ∑ j, y i * (model.A i j * x j) := by
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ j, ∑ i, y i * (model.A i j * x j) := Finset.sum_comm
      _ = ∑ j, (∑ i, y i * model.A i j) * x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hstep3 : ∑ j, (∑ i, y i * model.A i j) * x j ≤
      ∑ j, model.c j * x j := by
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hy.2 j) (hx j)
  calc
    model.const + ∑ i, y i * model.u i ≤
        model.const + ∑ i, y i * (∑ j, model.A i j * x j) := by linarith
    _ = model.const + ∑ j, (∑ i, y i * model.A i j) * x j := by rw [hstep2]
    _ ≤ model.const + ∑ j, model.c j * x j := by linarith

/-- The integrality step used for every stored lower bound greater than `-1`. -/
theorem nonneg_of_gt_neg_one (z : ℤ) (r : ℚ) (hz : r ≤ (z : ℚ)) (hr : -1 < r) :
    (0 : ℤ) ≤ z := by
  by_contra h
  have hle : z ≤ -1 := by omega
  have hcast : (z : ℚ) ≤ (-1 : ℚ) := by exact_mod_cast hle
  linarith

/-- Nonnegative cap-dual feasibility, with the opposite sign convention from
`DualValid`: `c ≤ Aᵀy` and `y≥0`. -/
def CapDualValid (model : LPModel) (y : Fin model.M → ℚ) : Prop :=
  (∀ i, 0 ≤ y i) ∧
    ∀ j, model.c j ≤ ∑ i, y i * model.A i j

/-- Weak duality for nonnegative cap certificates. -/
theorem cap_dual_bound {model : LPModel} (y : Fin model.M → ℚ)
    (hy : CapDualValid model y) (x : Fin model.N → ℚ)
    (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, ∑ j, model.A i j * x j ≤ model.u i) :
    model.const + ∑ j, model.c j * x j ≤ model.const + ∑ i, y i * model.u i := by
  have hstep1 : ∑ i, y i * (∑ j, model.A i j * x j) ≤
      ∑ i, y i * model.u i := by
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hAx i) (hy.1 i)
  have hstep2 : ∑ i, y i * (∑ j, model.A i j * x j) =
      ∑ j, (∑ i, y i * model.A i j) * x j := by
    calc
      ∑ i, y i * (∑ j, model.A i j * x j) =
          ∑ i, ∑ j, y i * (model.A i j * x j) := by
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ j, ∑ i, y i * (model.A i j * x j) := Finset.sum_comm
      _ = ∑ j, (∑ i, y i * model.A i j) * x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hstep3 : ∑ j, model.c j * x j ≤
      ∑ j, (∑ i, y i * model.A i j) * x j := by
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hy.2 j) (hx j)
  calc
    model.const + ∑ j, model.c j * x j ≤
        model.const + ∑ j, (∑ i, y i * model.A i j) * x j := by linarith
    _ = model.const + ∑ i, y i * (∑ j, model.A i j * x j) := by rw [hstep2]
    _ ≤ model.const + ∑ i, y i * model.u i := by linarith

/-- A stored cap dual and its recomputed exact bound. -/
structure CapDualRecord where
  q : ℕ
  n : ℕ
  J : ℕ
  model : LPModel
  y : Fin model.M → ℚ
  bound : ℚ

/-- Exact validity of one stored cap record against an independently supplied
cap-model builder. -/
def CapDualRecordValid (capModel : ℕ → ℕ → ℕ → LPModel)
    (r : CapDualRecord) : Prop :=
  r.model = capModel r.q r.n r.J ∧ CapDualValid r.model r.y ∧
    r.bound = r.model.const + ∑ i, r.y i * r.model.u i ∧
    r.bound ≤ (Slack r.q r.n : ℚ)

/-- The 175 cap records at depths seventeen through twenty-six.  `selectedJ`
is the independently recomputed selected column; positive dual checks alone do
not prove infeasibility at a smaller `J`, so minimality is intentionally not
smuggled into this predicate. -/
def CapTableCheck (capModel : ℕ → ℕ → ℕ → LPModel)
    (selectedJ : ℕ → ℕ → ℕ) (records : List CapDualRecord) : Prop :=
  records.length = 175 ∧ records.Nodup ∧
    (∀ r ∈ records, CapDualRecordValid capModel r ∧
      17 ≤ r.q ∧ r.q ≤ 26 ∧ 3 ≤ r.n ∧ r.n ≤ r.q - 2 ∧
      r.J = selectedJ r.q r.n ∧ 2 ≤ r.J ∧ r.J ≤ r.q - 1) ∧
    ∀ q n, 17 ≤ q → q ≤ 26 → 3 ≤ n → n ≤ q - 2 →
      ∃ r ∈ records, r.q = q ∧ r.n = n ∧
        ∀ r' ∈ records, r'.q = q → r'.n = n → r' = r

/-- Conditional `lem:captable`: exact dual feasibility and a bound at most the
slack at every one of the 175 coordinates. -/
theorem lem_captable (capModel : ℕ → ℕ → ℕ → LPModel)
    (selectedJ : ℕ → ℕ → ℕ) (records : List CapDualRecord)
    (h : CapTableCheck capModel selectedJ records) :
    records.length = 175 ∧
      ∀ q n, 17 ≤ q → q ≤ 26 → 3 ≤ n → n ≤ q - 2 →
        ∃ r ∈ records, r.q = q ∧ r.n = n ∧ r.J = selectedJ q n ∧
          CapDualRecordValid capModel r := by
  refine ⟨h.1, ?_⟩
  intro q n hq17 hq26 hn3 hnq
  rcases h.2.2.2 q n hq17 hq26 hn3 hnq with ⟨r, hr, rq, rn, -⟩
  have hv := h.2.2.1 r hr
  have hJ := hv.2.2.2.2.2.1
  rw [rq, rn] at hJ
  exact ⟨r, hr, rq, rn, hJ, hv.1⟩

/-! ## Type-window records and exact profile coverage -/

/-- Independent model builders for free profiles, cells, and the two margin
variants. -/
structure TypeWindowModelBuilder where
  free : ℕ → List ℕ → LPModel
  cell : ℕ → List ℕ → AlphaCell → LPModel
  marginJ : ℕ → ℕ → ℕ → ℚ
  marginProfile : ℕ → List ℕ → ℚ

/-- One free or cell-wise type-window dual record. -/
structure ProfileDualRecord where
  q : ℕ
  profile : List ℕ
  cell : Option AlphaCell
  model : LPModel
  y : Fin model.M → ℚ
  lb : ℚ

/-- Exact arithmetic of a stored profile record, including the objective shift
`Delta_q(n)=Phi_q(n)-B_q(n)` and the strict integrality margin. -/
def ProfileDualRecordValid (builder : TypeWindowModelBuilder)
    (r : ProfileDualRecord) : Prop :=
  r.profile.length = r.q - 2 ∧ 1 ≤ r.profile.getD 0 0 ∧
    r.model = (match r.cell with
      | none => builder.free r.q r.profile
      | some c => builder.cell r.q r.profile c) ∧
    DualValid r.model r.y ∧
    r.lb = r.model.const + (∑ i, r.y i * r.model.u i) +
      (Delta r.q r.profile.sum : ℚ) ∧
    -1 < r.lb

/-- A finite package with one common complete cell list. -/
structure ProfileDualPackage where
  q : ℕ
  builder : TypeWindowModelBuilder
  cells : List AlphaCell
  expected : List (List ℕ)
  records : List ProfileDualRecord

/-- A profile has a free record in a package. -/
def HasFreeProfile (pkg : ProfileDualPackage) (p : List ℕ) : Prop :=
  ∃ r ∈ pkg.records, r.profile = p ∧ r.cell = none

/-- Full profile coverage: either exactly one free record, or exactly one
record for every cell and no record outside the complete cell list. -/
def ProfilePackageValid (pkg : ProfileDualPackage) : Prop :=
  pkg.expected.Nodup ∧ pkg.cells.Nodup ∧
    (∀ r ∈ pkg.records, r.q = pkg.q ∧ ProfileDualRecordValid pkg.builder r) ∧
    (∀ r ∈ pkg.records, r.profile ∈ pkg.expected) ∧
    ∀ p ∈ pkg.expected,
      (∃ free ∈ pkg.records, free.profile = p ∧ free.cell = none ∧
        ∀ r ∈ pkg.records, r.profile = p → r = free) ∨
      ((∀ c ∈ pkg.cells, ∃ r ∈ pkg.records, r.profile = p ∧ r.cell = some c ∧
          ∀ s ∈ pkg.records, s.profile = p → s.cell = some c → s = r) ∧
        ∀ r ∈ pkg.records, r.profile = p → ∃ c ∈ pkg.cells, r.cell = some c)

/-- Exact lower-bound minimum, including attainment. -/
def PackageMinLB (pkg : ProfileDualPackage) (x : ℚ) : Prop :=
  (∀ r ∈ pkg.records, x ≤ r.lb) ∧ ∃ r ∈ pkg.records, r.lb = x

/-- Basic profile shape `(p_1,...,p_{q-2})`, with `p_1≥1`. -/
def IsProfileForQ (q : ℕ) (p : List ℕ) : Prop :=
  p.length = q - 2 ∧ 1 ≤ p.getD 0 0

/-- Only level one is occupied. -/
def IsConcentratedProfile (p : List ℕ) : Prop :=
  ∀ i, 1 ≤ i → p.getD i 0 = 0

/-- Only levels one and two are occupied. -/
def IsSupport12Profile (p : List ℕ) : Prop :=
  ∀ i, 2 ≤ i → p.getD i 0 = 0

/-- Boundary support-`{1,2}` with `p_2≥1`. -/
def IsBoundaryProfile (q : ℕ) (p : List ℕ) : Prop :=
  IsProfileForQ q p ∧ (p.sum = q - 1 ∨ p.sum = q) ∧
    IsSupport12Profile p ∧ 1 ≤ p.getD 1 0

/-- A non-concentrated residual composition supported below `selectedJ(q,n)`. -/
def IsResidualProfile (selectedJ : ℕ → ℕ → ℕ) (q : ℕ) (p : List ℕ) : Prop :=
  IsProfileForQ q p ∧ 3 ≤ p.sum ∧ p.sum ≤ q - 2 ∧
    (∀ i, selectedJ q p.sum ≤ i + 1 → p.getD i 0 = 0) ∧
    ¬ IsConcentratedProfile p

/-- The residual/boundary residualUniverse used at depths eighteen through twenty-six. -/
def IsDeepExpectedProfile (selectedJ : ℕ → ℕ → ℕ) (q : ℕ)
    (p : List ℕ) : Prop :=
  IsResidualProfile selectedJ q p ∨ IsBoundaryProfile q p

/-- Extensional exactness of a stored finite profile residualUniverse. -/
def ExactProfileUniverse (expected : List (List ℕ))
    (P : List ℕ → Prop) : Prop :=
  ∀ p, p ∈ expected ↔ P p

/-- Exact cell-profile list, complementary to the free profiles. -/
def ExactCellProfiles (pkg : ProfileDualPackage)
    (cellProfiles : List (List ℕ)) : Prop :=
  cellProfiles.Nodup ∧
    ∀ p, p ∈ cellProfiles ↔ p ∈ pkg.expected ∧ ¬ HasFreeProfile pkg p

/-- Base slices at depths sixteen and seventeen. -/
def BaseCertificateCheck (pkg : ProfileDualPackage) (q : ℕ)
    (allowedN : List ℕ) (profileCount recordCount : ℕ) (minLB : ℚ) : Prop :=
  pkg.q = q ∧ ProfilePackageValid pkg ∧
    ExactProfileUniverse pkg.expected
      (fun p => IsProfileForQ q p ∧ p.sum ∈ allowedN) ∧
    pkg.expected.length = profileCount ∧ pkg.records.length = recordCount ∧
    PackageMinLB pkg minLB

/-- Depth-sixteen boundary package (fine Farey cells, not the later four-cell
coarse package). -/
def BoundaryCertificateCheck (pkg : ProfileDualPackage) (q : ℕ)
    (profileCount recordCount : ℕ) (minLB : ℚ) : Prop :=
  pkg.q = q ∧ ProfilePackageValid pkg ∧
    ExactProfileUniverse pkg.expected (IsBoundaryProfile q) ∧
    pkg.expected.length = profileCount ∧ pkg.records.length = recordCount ∧
    PackageMinLB pkg minLB

/-- The exact aggregate predicates behind `lem:q1617certs`. -/
def Q16BaseCertificates (pkg : ProfileDualPackage) : Prop :=
  BaseCertificateCheck pkg 16 [3, 4, 5, 6, 8] 89133 90134 12

def Q17BaseCertificates (pkg : ProfileDualPackage) : Prop :=
  BaseCertificateCheck pkg 17 [3, 4, 5, 6, 8] 131768 140990 16

def Q16BoundaryCertificates (pkg : ProfileDualPackage) : Prop :=
  BoundaryCertificateCheck pkg 16 29 3175 0

/-- Conditional `lem:q1617certs`, exposing the three exact package counts and
minima rather than asserting the external files without data. -/
theorem lem_q1617certs (q16 q17 q16b : ProfileDualPackage)
    (h16 : Q16BaseCertificates q16) (h17 : Q17BaseCertificates q17)
    (h16b : Q16BoundaryCertificates q16b) :
    (q16.expected.length = 89133 ∧ q16.records.length = 90134 ∧
      PackageMinLB q16 12) ∧
    (q17.expected.length = 131768 ∧ q17.records.length = 140990 ∧
      PackageMinLB q17 16) ∧
    (q16b.expected.length = 29 ∧ q16b.records.length = 3175 ∧
      PackageMinLB q16b 0) := by
  exact ⟨⟨h16.2.2.2.1, h16.2.2.2.2.1, h16.2.2.2.2.2⟩,
    ⟨h17.2.2.2.1, h17.2.2.2.2.1, h17.2.2.2.2.2⟩,
    ⟨h16b.2.2.2.1, h16b.2.2.2.2.1, h16b.2.2.2.2.2⟩⟩

/-- The special depth-seventeen residual/boundary residualUniverse. -/
def IsQ17ExpectedProfile (p : List ℕ) : Prop :=
  (IsProfileForQ 17 p ∧ p.sum = 9 ∧
      (∀ i, 4 ≤ i → p.getD i 0 = 0) ∧ ¬ IsConcentratedProfile p) ∨
    IsBoundaryProfile 17 p

/-- Exact depth-seventeen package: 195 profiles, 5,442 records, 162 free and
33 complete 160-cell bundles, with exact minimum nine. -/
def Q17ProfileCertificates (pkg : ProfileDualPackage) : Prop :=
  pkg.q = 17 ∧ ProfilePackageValid pkg ∧
    ExactProfileUniverse pkg.expected IsQ17ExpectedProfile ∧
    pkg.expected.length = 195 ∧ pkg.records.length = 5442 ∧
    pkg.cells.length = 160 ∧ PackageMinLB pkg 9 ∧
    ∃ freeProfiles cellProfiles : List (List ℕ),
      freeProfiles.length = 162 ∧ cellProfiles.length = 33 ∧
      freeProfiles.Nodup ∧ ExactCellProfiles pkg cellProfiles ∧
      ∀ p, p ∈ freeProfiles ↔ p ∈ pkg.expected ∧ HasFreeProfile pkg p

/-- Conditional `lem:q17profiles`. -/
theorem lem_q17profiles (pkg : ProfileDualPackage)
    (h : Q17ProfileCertificates pkg) :
    pkg.expected.length = 195 ∧ pkg.records.length = 5442 ∧
      pkg.cells.length = 160 ∧ PackageMinLB pkg 9 := by
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- A fleet of packages, one for each depth in the requested interval. -/
def PackageFleetValid (selectedJ : ℕ → ℕ → ℕ) (lo hi : ℕ)
    (pkgs : List ProfileDualPackage) : Prop :=
  pkgs.Nodup ∧
    (∀ pkg ∈ pkgs, lo ≤ pkg.q ∧ pkg.q ≤ hi ∧ ProfilePackageValid pkg ∧
      ExactProfileUniverse pkg.expected (IsDeepExpectedProfile selectedJ pkg.q)) ∧
    ∀ q, lo ≤ q → q ≤ hi → ∃ pkg ∈ pkgs, pkg.q = q ∧
      ∀ other ∈ pkgs, other.q = q → other = pkg

/-- Aggregate counts for depths eighteen through twenty-two. -/
def Q18To22Certificates (selectedJ : ℕ → ℕ → ℕ)
    (pkgs : List ProfileDualPackage) : Prop :=
  PackageFleetValid selectedJ 18 22 pkgs ∧
    (pkgs.foldl (fun a pkg => a + pkg.expected.length) 0) = 6989 ∧
    (pkgs.foldl (fun a pkg => a + pkg.records.length) 0) = 40885 ∧
    (pkgs.foldl (fun a pkg => a +
      (pkg.records.filter (fun r => r.cell.isNone)).length) 0) = 6845 ∧
    (pkgs.foldl (fun a pkg => a +
      (pkg.records.filter (fun r => r.cell.isSome)).length) 0) = 34040

/-- Per-depth certificate totals at depths twenty-three through twenty-six. -/
def q2325ProfileCount (q : ℕ) : ℕ :=
  if q = 23 then 2247 else if q = 24 then 2687
  else if q = 25 then 3655 else if q = 26 then 2965 else 0

def q2325RecordCount (q : ℕ) : ℕ :=
  if q = 23 then 12413 else if q = 24 then 14349
  else if q = 25 then 16579 else if q = 26 then 5107 else 0

def q2325FreeRecordCount (q : ℕ) : ℕ :=
  if q = 23 then 2213 else if q = 24 then 2653
  else if q = 25 then 3619 else if q = 26 then 2911 else 0

def q2325CellRecordCount (q : ℕ) : ℕ :=
  if q = 23 then 10200 else if q = 24 then 11696
  else if q = 25 then 12960 else if q = 26 then 2196 else 0

def q2325MinLB (q : ℕ) : ℚ :=
  if q = 23 ∨ q = 24 then 24 else if q = 25 ∨ q = 26 then 26 else 0

/-- Exact per-depth package predicates behind `lem:q2325certs`. -/
def Q2325Certificates (selectedJ : ℕ → ℕ → ℕ)
    (pkgs : List ProfileDualPackage) : Prop :=
  PackageFleetValid selectedJ 23 26 pkgs ∧
    ∀ q, 23 ≤ q → q ≤ 26 → ∃ pkg ∈ pkgs, pkg.q = q ∧
      pkg.expected.length = q2325ProfileCount q ∧
      pkg.records.length = q2325RecordCount q ∧
      (pkg.records.filter (fun r => r.cell.isNone)).length = q2325FreeRecordCount q ∧
      (pkg.records.filter (fun r => r.cell.isSome)).length = q2325CellRecordCount q ∧
      PackageMinLB pkg (q2325MinLB q)

/-- Conditional `lem:q2325certs`. -/
theorem lem_q2325certs (selectedJ : ℕ → ℕ → ℕ)
    (pkgs : List ProfileDualPackage) (h : Q2325Certificates selectedJ pkgs) :
    ∀ q, 23 ≤ q → q ≤ 26 → ∃ pkg ∈ pkgs, pkg.q = q ∧
      pkg.expected.length = q2325ProfileCount q ∧
      pkg.records.length = q2325RecordCount q ∧
      PackageMinLB pkg (q2325MinLB q) := by
  intro q hq23 hq26
  rcases h.2 q hq23 hq26 with ⟨pkg, hp, hq, hprof, hrec, -, -, hmin⟩
  exact ⟨pkg, hp, hq, hprof, hrec, hmin⟩

/-- `J` is the last occupied level of a profile list. -/
def HasMaxSupport (p : List ℕ) (J : ℕ) : Prop :=
  1 ≤ J ∧ 0 < p.getD (J - 1) 0 ∧
    ∀ j, J < j → p.getD (j - 1) 0 = 0

/-- Three disjoint finite sets partitioning a residual residualUniverse. -/
def ExactResidualPartition (certified marginJ marginProfile residualUniverse : List (List ℕ)) : Prop :=
  certified.Nodup ∧ marginJ.Nodup ∧ marginProfile.Nodup ∧ residualUniverse.Nodup ∧
    (∀ p, p ∈ residualUniverse ↔ p ∈ certified ∨ p ∈ marginJ ∨ p ∈ marginProfile) ∧
    (∀ p, p ∈ certified → p ∉ marginJ ∧ p ∉ marginProfile) ∧
    (∀ p, p ∈ marginJ → p ∉ marginProfile)

/-- All data for a margin-split residual package. -/
structure ResidualCertificateData where
  pkg : ProfileDualPackage
  residualUniverse : List (List ℕ)
  marginJ : List (List ℕ)
  marginProfile : List (List ℕ)
  marginCells : List (ℕ × ℕ)
  cellProfiles : List (List ℕ)

/-- Generic exact residual coverage and nonnegative margins. -/
def ResidualCertificateCheck (selectedJ : ℕ → ℕ → ℕ)
    (d : ResidualCertificateData) : Prop :=
  ProfilePackageValid d.pkg ∧
    ExactProfileUniverse d.residualUniverse (IsResidualProfile selectedJ d.pkg.q) ∧
    ExactResidualPartition d.pkg.expected d.marginJ d.marginProfile d.residualUniverse ∧
    ExactCellProfiles d.pkg d.cellProfiles ∧ d.marginCells.Nodup ∧
    (∀ p ∈ d.marginJ, ∃ key ∈ d.marginCells,
      p.sum = key.1 ∧ HasMaxSupport p key.2 ∧
        0 ≤ d.pkg.builder.marginJ d.pkg.q key.1 key.2) ∧
    (∀ key ∈ d.marginCells, ∃ p ∈ d.marginJ,
      p.sum = key.1 ∧ HasMaxSupport p key.2) ∧
    ∀ p ∈ d.marginProfile, 0 ≤ d.pkg.builder.marginProfile d.pkg.q p

/-- The profile attaining the depth-twenty-seven minimum. -/
def q27MinimumProfile : List ℕ := [5, 9] ++ List.replicate 23 0

/-- The profile attaining the depth-twenty-eight minimum. -/
def q28MinimumProfile : List ℕ := [5, 9] ++ List.replicate 24 0

/-- Exact published depth-twenty-seven package statistics. -/
def Q27CertificateStats (d : ResidualCertificateData) : Prop :=
  d.pkg.q = 27 ∧ d.residualUniverse.length = 4048 ∧ d.pkg.expected.length = 2092 ∧
    d.marginJ.length = 1956 ∧ d.marginProfile.length = 0 ∧
    d.pkg.records.length = 4630 ∧
    (d.pkg.records.filter (fun r => r.cell.isNone)).length = 2086 ∧
    d.cellProfiles.length = 6 ∧ d.pkg.cells.length = 424 ∧
    d.marginCells.length = 12 ∧ PackageMinLB d.pkg 14 ∧
    ∃ r ∈ d.pkg.records, r.profile = q27MinimumProfile ∧ r.profile.sum = 14 ∧ r.lb = 14

/-- Conditional `lem:q27certs`. -/
def Q27Certificates (selectedJ : ℕ → ℕ → ℕ)
    (d : ResidualCertificateData) : Prop :=
  ResidualCertificateCheck selectedJ d ∧ Q27CertificateStats d

/-- Exact published depth-twenty-eight package statistics. -/
def Q28CertificateStats (d : ResidualCertificateData) : Prop :=
  d.pkg.q = 28 ∧ d.residualUniverse.length = 4984 ∧ d.pkg.expected.length = 2651 ∧
    d.marginJ.length = 2282 ∧ d.marginProfile.length = 51 ∧
    d.pkg.records.length = 4946 ∧
    (d.pkg.records.filter (fun r => r.cell.isNone)).length = 2646 ∧
    d.cellProfiles.length = 5 ∧ d.pkg.cells.length = 460 ∧
    d.marginCells.length = 15 ∧
    PackageMinLB d.pkg (52110783413 / 10000000000 : ℚ) ∧
    ∃ r ∈ d.pkg.records, r.profile = q28MinimumProfile ∧ r.profile.sum = 14 ∧
      r.lb = (52110783413 / 10000000000 : ℚ)

/-- Conditional `lem:q28certs`. -/
def Q28Certificates (selectedJ : ℕ → ℕ → ℕ)
    (d : ResidualCertificateData) : Prop :=
  ResidualCertificateCheck selectedJ d ∧ Q28CertificateStats d

theorem lem_q27certs (selectedJ : ℕ → ℕ → ℕ)
    (d : ResidualCertificateData) (h : Q27Certificates selectedJ d) :
    Q27CertificateStats d := h.2

theorem lem_q28certs (selectedJ : ℕ → ℕ → ℕ)
    (d : ResidualCertificateData) (h : Q28Certificates selectedJ d) :
    Q28CertificateStats d := h.2

/-! ## Applying finite packages to semigroups -/

/-- Equality of a stored profile with the actual level profile through level
`q-2`. -/
def ProfileMatches (S : NS) (p : List ℕ) : Prop :=
  p.length = S.q - 2 ∧
    ∀ i, i < p.length → p.getD i 0 = S.p (i + 1)

/-- The missing analytic bridge is explicit: a valid finite package implies
the corrected bound for every represented semigroup. -/
def ProfilePackageSound (pkg : ProfileDualPackage) : Prop :=
  ProfilePackageValid pkg →
    ∀ S : NS, S.q = pkg.q → S.p (S.q - 1) = 0 →
      (∃ p ∈ pkg.expected, ProfileMatches S p) →
      Bq pkg.q S.Pleft.card ≤ S.W0

/-- A four-coarse-cell package at one of the twelve boundary depths. -/
def InCoarseBoundaryDepths (q : ℕ) : Prop :=
  (8 ≤ q ∧ q ≤ 16) ∨ q = 26 ∨ q = 27 ∨ q = 28

/-- Exact four-cell coverage and dual validity for one boundary depth. -/
def CoarseBoundaryPackageCheck (pkg : ProfileDualPackage) : Prop :=
  InCoarseBoundaryDepths pkg.q ∧ pkg.cells = coarseCells ∧
    ProfilePackageValid pkg ∧
    ExactProfileUniverse pkg.expected (IsBoundaryProfile pkg.q) ∧
    pkg.expected.length = 2 * pkg.q - 3 ∧
    pkg.records.length = 4 * (2 * pkg.q - 3)

/-- Construction of the finite profile representative of an actual semigroup.
This is separate from the LP-model semantic bridge. -/
def CoarseBoundaryRepresentation (pkg : ProfileDualPackage) : Prop :=
  ∀ S : NS, S.q = pkg.q → S.p (S.q - 1) = 0 →
    (S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q) →
    IsSupport12 S → 1 ≤ S.p 2 →
    ∃ p ∈ pkg.expected, ProfileMatches S p

/-- Conditional `thm:boundarycoarse`: finite duals, profile representation,
and the model-soundness bridge yield the stated semigroup bound. -/
theorem thm_boundarycoarse (pkg : ProfileDualPackage)
    (hcheck : CoarseBoundaryPackageCheck pkg)
    (hsound : ProfilePackageSound pkg)
    (hrep : CoarseBoundaryRepresentation pkg)
    (S : NS) (hq : S.q = pkg.q) (hp : S.p (S.q - 1) = 0)
    (hn : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q)
    (hsupport : IsSupport12 S) (hp2 : 1 ≤ S.p 2) :
    Bq pkg.q S.Pleft.card ≤ S.W0 := by
  apply hsound hcheck.2.2.1 S hq hp
  exact hrep S hq hp hn hsupport hp2

/-- Fleet-wide coarse-boundary certificate predicate, including the published
342 profiles and 1,368 records. -/
def CoarseBoundaryFleetCheck (pkgs : List ProfileDualPackage) : Prop :=
  pkgs.Nodup ∧
    (∀ pkg ∈ pkgs, CoarseBoundaryPackageCheck pkg) ∧
    (∀ q, InCoarseBoundaryDepths q →
      ∃ pkg ∈ pkgs, pkg.q = q ∧
        ∀ other ∈ pkgs, other.q = q → other = pkg) ∧
    (pkgs.foldl (fun a pkg => a + pkg.expected.length) 0) = 342 ∧
    (pkgs.foldl (fun a pkg => a + pkg.records.length) 0) = 1368

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.dual_bound
#print axioms NumericalSemigroup.Paper12.cap_dual_bound
#print axioms NumericalSemigroup.Paper12.nonneg_of_gt_neg_one
#print axioms NumericalSemigroup.Paper12.lem_captable
#print axioms NumericalSemigroup.Paper12.lem_q1617certs
#print axioms NumericalSemigroup.Paper12.lem_q17profiles
#print axioms NumericalSemigroup.Paper12.lem_q2325certs
#print axioms NumericalSemigroup.Paper12.lem_q27certs
#print axioms NumericalSemigroup.Paper12.lem_q28certs
#print axioms NumericalSemigroup.Paper12.thm_boundarycoarse


/-!
## From finite packages to depth reductions
-/

namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- Exact Boolean propagation check at one `(q,n)`. -/
def BooleanPointCheck (q n : ℕ) : Prop :=
  (∀ k ∈ Finset.Icc 2 q, Fq q n k ≤ Slack q n) ∧ MnegNoB q n ≤ Slack q n

/-- Finite Boolean checks on an explicit list of `n` values. -/
def BooleanPropagationCheck (q : ℕ) (ns : List ℕ) : Prop :=
  ∀ n ∈ ns, BooleanPointCheck q n

/-- The analytic `lem:boolval`/`lem:gaprec` bridge consuming a Boolean point
check and the preceding depth bound. -/
def BooleanDefectSound : Prop :=
  ∀ q n, 11 ≤ q → 3 ≤ n → n ≤ q - 2 → BooleanPointCheck q n →
    CorrectedBound (q - 1) →
    ∀ S : NS, S.q = q → S.p (S.q - 1) = 0 → Bq q n ≤ S.W0

/-- Construction of a base-package representative for every actual semigroup
in the listed `n` slices. -/
def BasePackageRepresentation (pkg : ProfileDualPackage)
    (allowedN : List ℕ) : Prop :=
  ∀ S : NS, S.q = pkg.q → S.p (S.q - 1) = 0 →
    S.Pleft.card ∈ allowedN → ∃ p ∈ pkg.expected, ProfileMatches S p

/-- The depth-sixteen interior reduction from its two dual packages, the exact
Boolean checks, and the analytic boundary bridge. -/
theorem depth16Reduction (base boundary : ProfileDualPackage)
    (hbase : Q16BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hbaseRep : BasePackageRepresentation base [3, 4, 5, 6, 8])
    (hboundary : Q16BoundaryCertificates boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboundaryRep : CoarseBoundaryRepresentation boundary)
    (hbool : BooleanDefectSound)
    (hboolcheck : BooleanPropagationCheck 16 [7, 9, 10, 11, 12, 13, 14])
    (hb : BoundaryAllQ) : DepthReduction 16 := by
  intro hprev S hSq hn3 hn16 hp
  have hpS : S.p (S.q - 1) = 0 := by simpa [hSq] using hp
  by_cases hbaseN : S.Pleft.card ∈ [3, 4, 5, 6, 8]
  · have hSb : S.q = base.q := hSq.trans hbase.1.symm
    have h := hbaseSound hbase.2.1 S hSb hpS (hbaseRep S hSb hpS hbaseN)
    simpa [hbase.1] using h
  by_cases hboolN : S.Pleft.card ∈ [7, 9, 10, 11, 12, 13, 14]
  · have hnle : S.Pleft.card ≤ 14 := by
      have h := hboolN
      simp at h
      omega
    exact hbool 16 S.Pleft.card (by omega) hn3 hnle
      (hboolcheck S.Pleft.card hboolN) (by simpa [hSq] using hprev) S hSq hpS
  have hn : S.Pleft.card = 15 ∨ S.Pleft.card = 16 := by
    simp at hbaseN hboolN
    omega
  have hnS : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q := by
    simpa [hSq] using hn
  by_cases hex : IsSupport12 S ∧ 1 ≤ S.p 2
  · have hSb : S.q = boundary.q := hSq.trans hboundary.1.symm
    have h := hboundarySound hboundary.2.1 S hSb hpS
      (hboundaryRep S hSb hpS hnS hex.1 hex.2)
    simpa [hboundary.1] using h
  · have hb' := hb S (by omega) hpS hnS hex (by simpa [hSq] using hprev)
    simpa [hSq] using hb'

/-- Full depth-sixteen theorem assembled from finite packages and analytic
bridges, rather than from a bare `DepthReduction` assumption. -/
theorem thm_q16all_of_certificates (htop : TopLayerAllQ)
    (base boundary : ProfileDualPackage)
    (hbase : Q16BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hbaseRep : BasePackageRepresentation base [3, 4, 5, 6, 8])
    (hboundary : Q16BoundaryCertificates boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboundaryRep : CoarseBoundaryRepresentation boundary)
    (hbool : BooleanDefectSound)
    (hboolcheck : BooleanPropagationCheck 16 [7, 9, 10, 11, 12, 13, 14])
    (hb : BoundaryAllQ) (h15 : CorrectedBound 15) : CorrectedBound 16 :=
  thm_q16all htop
    (depth16Reduction base boundary hbase hbaseSound hbaseRep hboundary
      hboundarySound hboundaryRep hbool hboolcheck hb) h15

/-- A three-way interior split: analytic cap/margin, concentrated profile, or a
profile represented in the finite residual package. -/
def CapPackageSplit (q n : ℕ) (pkg : ProfileDualPackage)
    (capCase : NS → Prop) : Prop :=
  pkg.q = q ∧ ProfilePackageValid pkg ∧
    (CorrectedBound (q - 1) →
      ∀ S : NS, S.q = q → S.Pleft.card = n → S.p (S.q - 1) = 0 →
        capCase S → Bq q n ≤ S.W0) ∧
    ∀ S : NS, S.q = q → S.Pleft.card = n → S.p (S.q - 1) = 0 →
      capCase S ∨ Paper6Corrected.IsConcentrated S ∨
        ∃ p ∈ pkg.expected, ProfileMatches S p

/-- Apply a `CapPackageSplit` to an actual semigroup. -/
theorem bound_of_capPackageSplit {q n : ℕ} (hq : 4 ≤ q)
    (pkg : ProfileDualPackage) (capCase : NS → Prop)
    (hsplit : CapPackageSplit q n pkg capCase)
    (hsound : ProfilePackageSound pkg) (hprev : CorrectedBound (q - 1))
    (hn1 : 1 ≤ n) (S : NS) (hSq : S.q = q) (hn : S.Pleft.card = n)
    (hp : S.p (S.q - 1) = 0) : Bq q n ≤ S.W0 := by
  rcases hsplit.2.2.2 S hSq hn hp with hcap | hconc | hrep
  · exact hsplit.2.2.1 hprev S hSq hn hp hcap
  · have hc := thm_concband S (by omega) hconc (by omega : 1 ≤ S.Pleft.card)
    have hc' : Bq q n ≤ S.W0 - (S.rho : ℤ) := by simpa [hSq, hn] using hc
    linarith [Int.natCast_nonneg S.rho]
  · have hSpkg : S.q = pkg.q := hSq.trans hsplit.1.symm
    have h := hsound hsplit.2.1 S hSpkg hp hrep
    simpa [hsplit.1, hn] using h

/-- Generic reduction at depths at least eighteen.  `residual` may contain
only dual-certified profiles: high-support, margin-covered, and concentrated
profiles belong to the other branches.  Boundary support-`{1,2}` profiles use
`boundary`, and every other boundary profile uses `hb`. -/
theorem depthReduction_of_capAndBoundaryPackages {q : ℕ} (hq : 18 ≤ q)
    (residual boundary : ProfileDualPackage) (hboundaryQ : boundary.q = q)
    (hresSound : ProfilePackageSound residual)
    (hboundaryValid : ProfilePackageValid boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboundaryRep : CoarseBoundaryRepresentation boundary)
    (capCase : ℕ → NS → Prop)
    (hcap : ∀ n, 3 ≤ n → n ≤ q - 2 →
      CapPackageSplit q n residual (capCase n))
    (hb : BoundaryAllQ) : DepthReduction q := by
  intro hprev S hSq hn3 hnq hp
  have hpS : S.p (S.q - 1) = 0 := by simpa [hSq] using hp
  by_cases hnBoundary : S.Pleft.card = q - 1 ∨ S.Pleft.card = q
  · have hnS : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q := by
      simpa [hSq] using hnBoundary
    by_cases hex : IsSupport12 S ∧ 1 ≤ S.p 2
    · have hSb : S.q = boundary.q := hSq.trans hboundaryQ.symm
      have h := hboundarySound hboundaryValid S hSb hpS
        (hboundaryRep S hSb hpS hnS hex.1 hex.2)
      simpa [hboundaryQ] using h
    · have hb' := hb S (by omega) hpS hnS hex (by simpa [hSq] using hprev)
      simpa [hSq] using hb'
  · have hnle : S.Pleft.card ≤ q - 2 := by omega
    exact bound_of_capPackageSplit (q := q) (n := S.Pleft.card) (by omega)
      residual (capCase S.Pleft.card) (hcap S.Pleft.card hn3 hnle)
      hresSound hprev (by omega) S hSq rfl hpS

/-- The depth-seventeen interior reduction.  At `n=9`, `capCase 9` is the
high-support cap case; its complement splits into concentrated profiles and
the 164 represented residual profiles.  The same package represents the 31
boundary support-`{1,2}` profiles. -/
theorem depth17Reduction (base profiles : ProfileDualPackage)
    (hbase : Q17BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hbaseRep : BasePackageRepresentation base [3, 4, 5, 6, 8])
    (hprofiles : Q17ProfileCertificates profiles)
    (hprofilesSound : ProfilePackageSound profiles)
    (hprofilesRep : CoarseBoundaryRepresentation profiles)
    (hbool : BooleanDefectSound)
    (hboolcheck : BooleanPropagationCheck 17 [7, 10, 11, 12, 13, 14, 15])
    (capCase : NS → Prop)
    (hcap : CapPackageSplit 17 9 profiles capCase)
    (hb : BoundaryAllQ) : DepthReduction 17 := by
  intro hprev S hSq hn3 hn17 hp
  have hpS : S.p (S.q - 1) = 0 := by simpa [hSq] using hp
  by_cases hbaseN : S.Pleft.card ∈ [3, 4, 5, 6, 8]
  · have hSb : S.q = base.q := hSq.trans hbase.1.symm
    have h := hbaseSound hbase.2.1 S hSb hpS (hbaseRep S hSb hpS hbaseN)
    simpa [hbase.1] using h
  by_cases hboolN : S.Pleft.card ∈ [7, 10, 11, 12, 13, 14, 15]
  · have hnle : S.Pleft.card ≤ 15 := by
      have h := hboolN
      simp at h
      omega
    exact hbool 17 S.Pleft.card (by omega) hn3 hnle
      (hboolcheck S.Pleft.card hboolN) (by simpa [hSq] using hprev) S hSq hpS
  by_cases hn9 : S.Pleft.card = 9
  · rcases hcap.2.2.2 S hSq hn9 hpS with hcapS | hconc | hrep
    · simpa [hn9] using hcap.2.2.1 hprev S hSq hn9 hpS hcapS
    · have hc := thm_concband S (by omega) hconc (by omega : 1 ≤ S.Pleft.card)
      have hc' : Bq 17 9 ≤ S.W0 - (S.rho : ℤ) := by simpa [hSq, hn9] using hc
      rw [hn9]
      linarith [Int.natCast_nonneg S.rho]
    · have hSp : S.q = profiles.q := hSq.trans hcap.1.symm
      have h := hprofilesSound hcap.2.1 S hSp hpS hrep
      simpa [hcap.1] using h
  have hn : S.Pleft.card = 16 ∨ S.Pleft.card = 17 := by
    simp at hbaseN hboolN
    omega
  have hnS : S.Pleft.card = S.q - 1 ∨ S.Pleft.card = S.q := by
    simpa [hSq] using hn
  by_cases hex : IsSupport12 S ∧ 1 ≤ S.p 2
  · have hSp : S.q = profiles.q := hSq.trans hprofiles.1.symm
    have h := hprofilesSound hprofiles.2.1 S hSp hpS
      (hprofilesRep S hSp hpS hnS hex.1 hex.2)
    simpa [hprofiles.1] using h
  · have hb' := hb S (by omega) hpS hnS hex (by simpa [hSq] using hprev)
    simpa [hSq] using hb'

/-- Full depth-seventeen theorem from its finite packages and analytic inputs. -/
theorem thm_q17all_of_certificates (htop : TopLayerAllQ)
    (base profiles : ProfileDualPackage)
    (hbase : Q17BaseCertificates base)
    (hbaseSound : ProfilePackageSound base)
    (hbaseRep : BasePackageRepresentation base [3, 4, 5, 6, 8])
    (hprofiles : Q17ProfileCertificates profiles)
    (hprofilesSound : ProfilePackageSound profiles)
    (hprofilesRep : CoarseBoundaryRepresentation profiles)
    (hbool : BooleanDefectSound)
    (hboolcheck : BooleanPropagationCheck 17 [7, 10, 11, 12, 13, 14, 15])
    (capCase : NS → Prop) (hcap : CapPackageSplit 17 9 profiles capCase)
    (hb : BoundaryAllQ) (h16 : CorrectedBound 16) : CorrectedBound 17 :=
  thm_q17all htop
    (depth17Reduction base profiles hbase hbaseSound hbaseRep hprofiles
      hprofilesSound hprofilesRep hbool hboolcheck capCase hcap hb) h16

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.depth16Reduction
#print axioms NumericalSemigroup.Paper12.thm_q16all_of_certificates
#print axioms NumericalSemigroup.Paper12.bound_of_capPackageSplit
#print axioms NumericalSemigroup.Paper12.depthReduction_of_capAndBoundaryPackages
#print axioms NumericalSemigroup.Paper12.depth17Reduction
#print axioms NumericalSemigroup.Paper12.thm_q17all_of_certificates


namespace NumericalSemigroup
namespace Paper12

noncomputable section

/-- Depth twenty-seven assembled directly from residual and coarse-boundary
packages and the analytic cap/margin split. -/
theorem thm_q27all_of_capPackages (htop : TopLayerAllQ)
    (residual boundary : ProfileDualPackage) (hboundaryQ : boundary.q = 27)
    (hresSound : ProfilePackageSound residual)
    (hboundaryValid : ProfilePackageValid boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboundaryRep : CoarseBoundaryRepresentation boundary)
    (capCase : ℕ → NS → Prop)
    (hcap : ∀ n, 3 ≤ n → n ≤ 25 → CapPackageSplit 27 n residual (capCase n))
    (hb : BoundaryAllQ) (h26 : CorrectedBound 26) : CorrectedBound 27 :=
  thm_q27all htop
    (depthReduction_of_capAndBoundaryPackages (by omega) residual boundary
      hboundaryQ hresSound hboundaryValid hboundarySound hboundaryRep
      capCase (fun n hn3 hn => hcap n hn3 (by omega)) hb) h26

/-- Depth twenty-eight assembled directly from residual and coarse-boundary
packages and the analytic cap/margin split. -/
theorem thm_q28all_of_capPackages (htop : TopLayerAllQ)
    (residual boundary : ProfileDualPackage) (hboundaryQ : boundary.q = 28)
    (hresSound : ProfilePackageSound residual)
    (hboundaryValid : ProfilePackageValid boundary)
    (hboundarySound : ProfilePackageSound boundary)
    (hboundaryRep : CoarseBoundaryRepresentation boundary)
    (capCase : ℕ → NS → Prop)
    (hcap : ∀ n, 3 ≤ n → n ≤ 26 → CapPackageSplit 28 n residual (capCase n))
    (hb : BoundaryAllQ) (h27 : CorrectedBound 27) : CorrectedBound 28 :=
  thm_q28all htop
    (depthReduction_of_capAndBoundaryPackages (by omega) residual boundary
      hboundaryQ hresSound hboundaryValid hboundarySound hboundaryRep
      capCase (fun n hn3 hn => hcap n hn3 (by omega)) hb) h27

end

end Paper12
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper12.thm_q27all_of_capPackages
#print axioms NumericalSemigroup.Paper12.thm_q28all_of_capPackages
