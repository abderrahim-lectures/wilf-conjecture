import NumericalSemigroup.Paper11LP
import NumericalSemigroup.Paper11FullMacBounds

/-!
# Paper 12: cap polytope and its unconditional semantic lemmas
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper12

noncomputable section

/-- The artificial profile prefix used by the cap polytope: `n-1` before
`J`, and `n` from `J` onwards. -/
def capPrefix (n J w : ℕ) : ℕ := if w < J then n - 1 else n

/-- The normalized cap `C(P*_w+r-2,r) / C(n+r-2,r)`. -/
noncomputable def capEta (n J r w : ℕ) : ℚ :=
  (Nat.choose (capPrefix n J w + r - 2) r : ℚ) /
    (Nat.choose (n + r - 2) r : ℚ)

/-- **Definition `def:cap`.**  Only entries in the stated staircase are
constrained; values outside it are irrelevant. -/
def CapArray (q n J : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
    0 ≤ lam r w ∧ lam r w ≤ 1 ∧ lam r w ≤ capEta n J r w) ∧
  (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ rowW q r →
    lam r w ≤ lam r (w + 1)) ∧
  (∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
    lam r w ≤ lam (r - 1) w)

/-- `Delta_q(n) = Phi_q(n)-B_q(n)`. -/
noncomputable abbrev profileDelta (q n : ℕ) : ℤ := Paper11.LP.profileDelta q n

/-- `Slack_q(n) = Delta_q(n)-Delta_(q-1)(n)`. -/
noncomputable def profileSlack (q n : ℕ) : ℤ :=
  profileDelta q n - profileDelta (q - 1) n

/-- On the uncapped part the artificial ratio is one (for `n≥2`). -/
lemma capEta_eq_one {n J r w : ℕ} (hn : 2 ≤ n) (hw : ¬ w < J) :
    capEta n J r w = 1 := by
  have hr : r ≤ n + r - 2 := by omega
  have hne : (Nat.choose (n + r - 2) r : ℚ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hr
  simp [capEta, capPrefix, hw, hne]

/-- On the capped part the artificial ratio simplifies to
`(n-2)/(n+r-2)`. -/
lemma capEta_eq_ratio {n J r w : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hw : w < J) :
    capEta n J r w = ((n : ℚ) - 2) / ((n : ℚ) + r - 2) := by
  have hNp : n - 1 + r - 2 = n + r - 3 := by omega
  have hD : n + r - 2 = (n + r - 3) + 1 := by omega
  have hchoose := Nat.choose_mul_succ_eq (n + r - 3) r
  have hsub : n + r - 3 + 1 - r = n - 2 := by omega
  rw [hsub, ← hD] at hchoose
  have hcast : (Nat.choose (n + r - 3) r : ℚ) * ((n + r - 2 : ℕ) : ℚ) =
      (Nat.choose (n + r - 2) r : ℚ) * ((n - 2 : ℕ) : ℚ) := by
    exact_mod_cast hchoose
  have hN1 : ((n + r - 2 : ℕ) : ℚ) = (n : ℚ) + r - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n + r)]
    push_cast
    ring
  have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hN1, hn2] at hcast
  have hposD : (0 : ℚ) < (Nat.choose (n + r - 2) r : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ n + r - 2 by omega)
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hrQ : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hden : ((n : ℚ) + r - 2) ≠ 0 := ne_of_gt (by linarith)
  unfold capEta capPrefix
  simp only [hw, ↓reduceIte]
  rw [hNp, div_eq_div_iff (ne_of_gt hposD) hden]
  calc
    (Nat.choose (n + r - 3) r : ℚ) * ((n : ℚ) + r - 2) =
        (Nat.choose (n + r - 2) r : ℚ) * ((n : ℚ) - 2) := hcast
    _ = ((n : ℚ) - 2) * (Nat.choose (n + r - 2) r : ℚ) := by ring

/-- **Lemma `lem:capsound`.** -/
theorem lem_capsound (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (J : ℕ) (hJ : 2 ≤ J)
    (hprefix : ∀ w, 1 ≤ w → w < J → Paper11.P_w S w ≤ S.Pleft.card - 1) :
    CapArray S.q S.Pleft.card J (gLam S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r w hr2 hrq hw1 hwW
    have hnonneg := gLam_nonneg S hn r w
    have hone := gLam_le_one S (by omega) hn hr2 w
    refine ⟨hnonneg, hone, ?_⟩
    have heta := Paper11.FullMac.gLam_le_eta S (by omega) hn
      (show 1 ≤ r by omega) hw1
    apply heta.trans
    unfold Paper11.eta capEta
    apply div_le_div_of_nonneg_right _ (le_of_lt (gB_cast_pos hn))
    have hPw : Paper11.P_w S w ≤ capPrefix S.Pleft.card J w := by
      by_cases hwJ : w < J
      · simpa [capPrefix, hwJ] using hprefix w hw1 hwJ
      · simp only [capPrefix, hwJ, ↓reduceIte]
        exact Paper11.FullMac.P_w_le_card S (by omega) w
    exact_mod_cast Nat.choose_le_choose r (show
      Paper11.P_w S w + r - 2 ≤ capPrefix S.Pleft.card J w + r - 2 by omega)
  · intro r w hr2 hrq hw1 hwW
    exact gLam_mono_w S hn hr2 w
  · intro r w hr3 hrq hw1 hwW
    exact gLam_mono_r S (by omega) hn hr3

/-- The two diagonal entries used by the chain reduction. -/
noncomputable abbrev chainB (lam : ℕ → ℕ → ℚ) (q r : ℕ) : ℚ :=
  lam r (rowW q r)

noncomputable abbrev chainA (lam : ℕ → ℕ → ℚ) (q r : ℕ) : ℚ :=
  lam r (q - r)

/-- **Lemma `lem:chain`, order and caps.** -/
theorem lem_chain_order_and_caps {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hJ2 : 2 ≤ J) (hJq : J ≤ q - 1) {lam : ℕ → ℕ → ℚ}
    (hlam : CapArray q n J lam) :
    (∀ r, 2 ≤ r → r ≤ q - 1 → chainA lam q r ≤ chainB lam q r) ∧
    (∀ r, 2 ≤ r → r ≤ q - 1 → chainB lam q (r + 1) ≤ chainA lam q r) ∧
    (∀ r, 2 ≤ r → r ≤ q → 0 ≤ chainB lam q r) ∧
    (∀ r, 2 ≤ r → r ≤ q →
      chainB lam q r ≤ if r ≤ q + 1 - J then 1 else ((n : ℚ) - 2) / (n + r - 2)) ∧
    (∀ r, 2 ≤ r → r ≤ q - 1 →
      chainA lam q r ≤ if r ≤ q - J then 1 else ((n : ℚ) - 2) / (n + r - 2)) := by
  have hW : ∀ r, 2 ≤ r → r ≤ q → 1 ≤ rowW q r := by
    intro r hr2 hrq
    unfold rowW
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr2 hrq
    have hw1 : 1 ≤ q - r := by omega
    have hwnext : q - r + 1 ≤ rowW q r := by
      unfold rowW
      omega
    have hmono := hlam.2.1 r (q - r) hr2 (by omega) hw1 hwnext
    have hwr : q - r + 1 = rowW q r := by unfold rowW; omega
    rw [hwr] at hmono
    exact hmono
  · intro r hr2 hrq
    have hw1 : 1 ≤ rowW q (r + 1) := hW (r + 1) (by omega) (by omega)
    have hwle : rowW q (r + 1) ≤ rowW q r := by
      unfold rowW
      omega
    have hvert := hlam.2.2 (r + 1) (rowW q (r + 1)) (by omega) (by omega)
      (by unfold rowW; omega) le_rfl
    have hwr : rowW q (r + 1) = q - r := by
      unfold rowW
      omega
    rw [hwr] at hvert
    have hr1 : r + 1 - 1 = r := by omega
    rw [hr1] at hvert
    simpa [chainA, chainB, hwr] using hvert
  · intro r hr2 hrq
    exact (hlam.1 r (rowW q r) hr2 hrq (hW r hr2 hrq) le_rfl).1
  · intro r hr2 hrq
    have hc := (hlam.1 r (rowW q r) hr2 hrq (hW r hr2 hrq) le_rfl).2.2
    by_cases hr : rowW q r < J
    · rw [capEta_eq_ratio hn (by omega) hr] at hc
      have hr' : ¬ r ≤ q + 1 - J := by
        unfold rowW at hr
        omega
      simpa [chainB, hr'] using hc
    · rw [capEta_eq_one hn hr] at hc
      have hr' : r ≤ q + 1 - J := by
        unfold rowW at hr
        omega
      simpa [chainB, hr'] using hc
  · intro r hr2 hrq
    have hw1 : 1 ≤ q - r := by omega
    have hwle : q - r ≤ rowW q r := by unfold rowW; omega
    have hc := (hlam.1 r (q - r) hr2 (by omega) hw1 hwle).2.2
    by_cases hr : q - r < J
    · rw [capEta_eq_ratio hn (by omega) hr] at hc
      have hr' : ¬ r ≤ q - J := by omega
      simpa [chainA, hr'] using hc
    · rw [capEta_eq_one hn hr] at hc
      have hr' : r ≤ q - J := by omega
      simpa [chainA, hr'] using hc

/-- The constant and the two diagonal sums in the chain objective. -/
noncomputable def capObjective (q n : ℕ) (lam : ℕ → ℕ → ℚ) : ℚ :=
  -((n : ℚ) - 1) * n - (Nat.choose (n + q - 3) (q - 1) : ℚ) +
    (q : ℚ) * ∑ r ∈ Finset.Icc 2 q,
      (GeneralProfileBands.gB n r : ℚ) * chainB lam q r -
    ((q : ℚ) + n - 1) * ∑ r ∈ Finset.Icc 2 (q - 1),
      (GeneralProfileBands.gB n r : ℚ) * chainA lam q r

/-- The affine chain identity.  The dummy-column hypothesis is essential:
`defectF` reads `lam q 0`, whereas the cap domain starts at width one. -/
theorem defectF_eq_capObjective {q n : ℕ} (hq : 4 ≤ q)
    {lam : ℕ → ℕ → ℚ} (hzero : lam q 0 = 0) :
    Paper11.LP.defectF q n lam = capObjective q n lam := by
  have hsplit := Finset.sum_Icc_succ_top (a := 2) (b := q - 1)
    (by omega) (fun r => (GeneralProfileBands.gB n r : ℚ) * lam r (q - r))
  have hqq : q - 1 + 1 = q := by omega
  rw [hqq] at hsplit
  unfold Paper11.LP.defectF Paper11.LP.tableAlpha Paper11.LP.tableC capObjective
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hsplit]
  have hq0 : q - q = 0 := by omega
  rw [hq0, hzero]
  change _ = -((n : ℚ) - 1) * n - _ + _ -
    ((q : ℚ) + n - 1) * ∑ r ∈ Finset.Icc 2 (q - 1),
      (GeneralProfileBands.gB n r : ℚ) * lam r (q - r)
  ring

/-- Prefix sums for the finite chain calculation. -/
noncomputable def capPrefixSum (gamma : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 k, gamma j

/-- Running maximum of the prefix sums, with the empty prefix included. -/
noncomputable def capPrefixMax (gamma : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => max (capPrefixMax gamma k) (capPrefixSum gamma (k + 1))

lemma capPrefixSum_succ (gamma : ℕ → ℚ) (k : ℕ) :
    capPrefixSum gamma (k + 1) = capPrefixSum gamma k + gamma (k + 1) := by
  unfold capPrefixSum
  exact Finset.sum_Icc_succ_top (by omega) gamma

lemma capPrefixSum_le_max (gamma : ℕ → ℚ) (k : ℕ) :
    capPrefixSum gamma k ≤ capPrefixMax gamma k := by
  cases k with
  | zero => simp [capPrefixSum, capPrefixMax]
  | succ k => exact le_max_right _ _

lemma capPrefixMax_mono (gamma : ℕ → ℚ) : Monotone (capPrefixMax gamma) := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_max_left _ _

/-- First Abel telescope, with its endpoint correction kept explicit. -/
lemma sum_capPrefixSum_mul_sub (gamma y : ℕ → ℚ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (N + 1),
      capPrefixSum gamma k * (y k - y (k + 1))) =
    (∑ k ∈ Finset.Icc 1 (N + 1), gamma k * y k) -
      capPrefixSum gamma (N + 1) * y (N + 2) := by
  induction N with
  | zero => simp [capPrefixSum]; ring
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (a := 1) (b := N + 1) (by omega)]
      rw [Finset.sum_Icc_succ_top (a := 1) (b := N + 1) (by omega)
        (fun k => gamma k * y k)]
      rw [ih]
      have h2 := capPrefixSum_succ gamma (N + 1)
      linear_combination (y (N + 1 + 1)) * h2

/-- The same telescope after replacing prefix sums by their running maxima. -/
lemma sum_capPrefixMax_mul_sub (gamma y : ℕ → ℚ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (N + 1),
      capPrefixMax gamma k * (y k - y (k + 1))) =
    (∑ k ∈ Finset.Icc 1 (N + 1),
      (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * y k) -
      capPrefixMax gamma (N + 1) * y (N + 2) := by
  induction N with
  | zero => simp [capPrefixMax]; ring
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (a := 1) (b := N + 1) (by omega)]
      rw [Finset.sum_Icc_succ_top (a := 1) (b := N + 1) (by omega)
        (fun k => (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * y k)]
      rw [ih]
      simp only [Nat.add_comm 1 N, Nat.add_comm 2 N, Nat.add_comm 3 N,
        Nat.add_sub_cancel]
      ring

/-- Generic finite layer-cake bound for a decreasing capped chain. -/
theorem capped_chain_bound (N : ℕ) (gamma y c : ℕ → ℚ)
    (hgamma : gamma (N + 1) = 0)
    (hyN : y (N + 1) = 0) (hyN2 : y (N + 2) = 0)
    (hcN : c (N + 1) = 0) (hcN2 : c (N + 2) = 0)
    (hymono : ∀ k, 1 ≤ k → k ≤ N → y (k + 1) ≤ y k)
    (hyc : ∀ k, 1 ≤ k → k ≤ N → y k ≤ c k) :
    (∑ k ∈ Finset.Icc 1 N, gamma k * y k) ≤
      ∑ k ∈ Finset.Icc 1 N,
        capPrefixMax gamma k * (c k - c (k + 1)) := by
  have hMstep : capPrefixMax gamma (N + 1) = capPrefixMax gamma N := by
    have hS : capPrefixSum gamma (N + 1) = capPrefixSum gamma N := by
      rw [capPrefixSum_succ, hgamma, add_zero]
    simp [capPrefixMax, hS, le_max_left,
      capPrefixSum_le_max gamma N]
  have hdy : ∀ k ∈ Finset.Icc 1 (N + 1), 0 ≤ y k - y (k + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hkN : k = N + 1
    · subst k
      simp [hyN, hyN2]
    · exact sub_nonneg.mpr (hymono k hk.1 (by omega))
  have hsumSM : (∑ k ∈ Finset.Icc 1 (N + 1),
      capPrefixSum gamma k * (y k - y (k + 1))) ≤
      ∑ k ∈ Finset.Icc 1 (N + 1),
        capPrefixMax gamma k * (y k - y (k + 1)) := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (capPrefixSum_le_max gamma k) (hdy k hk)
  have hinc : ∀ k, 0 ≤ capPrefixMax gamma k - capPrefixMax gamma (k - 1) := by
    intro k
    cases k with
    | zero => simp [capPrefixMax]
    | succ k =>
        exact sub_nonneg.mpr (capPrefixMax_mono gamma (Nat.le_succ k))
  have hincyc : (∑ k ∈ Finset.Icc 1 N,
      (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * y k) ≤
      ∑ k ∈ Finset.Icc 1 N,
        (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * c k := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact mul_le_mul_of_nonneg_left (hyc k hk.1 hk.2) (hinc k)
  have hstart : (∑ k ∈ Finset.Icc 1 N, gamma k * y k) =
      ∑ k ∈ Finset.Icc 1 (N + 1),
        capPrefixSum gamma k * (y k - y (k + 1)) := by
    rw [sum_capPrefixSum_mul_sub]
    rw [Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega)
      (fun k => gamma k * y k)]
    simp [hgamma, hyN2]
  have hmiddle : (∑ k ∈ Finset.Icc 1 (N + 1),
      capPrefixMax gamma k * (y k - y (k + 1))) =
      ∑ k ∈ Finset.Icc 1 N,
        (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * y k := by
    rw [sum_capPrefixMax_mul_sub]
    rw [Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega)
      (fun k => (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * y k)]
    simp [hMstep, hyN2]
  have hfinish : (∑ k ∈ Finset.Icc 1 N,
      (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * c k) =
      ∑ k ∈ Finset.Icc 1 N,
        capPrefixMax gamma k * (c k - c (k + 1)) := by
    have htel := sum_capPrefixMax_mul_sub gamma c N
    rw [hcN2] at htel
    simp only [mul_zero, sub_zero] at htel
    rw [Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega)
      (fun k => (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * c k)] at htel
    rw [Finset.sum_Icc_succ_top (a := 1) (b := N) (by omega)
      (fun k => capPrefixMax gamma k * (c k - c (k + 1)))] at htel
    simp [hMstep, hcN, hcN2, Nat.add_assoc] at htel
    linarith
  calc
    (∑ k ∈ Finset.Icc 1 N, gamma k * y k) =
        ∑ k ∈ Finset.Icc 1 (N + 1),
          capPrefixSum gamma k * (y k - y (k + 1)) := hstart
    _ ≤ ∑ k ∈ Finset.Icc 1 (N + 1),
          capPrefixMax gamma k * (y k - y (k + 1)) := hsumSM
    _ = ∑ k ∈ Finset.Icc 1 N,
          (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * y k := hmiddle
    _ ≤ ∑ k ∈ Finset.Icc 1 N,
          (capPrefixMax gamma k - capPrefixMax gamma (k - 1)) * c k := hincyc
    _ = ∑ k ∈ Finset.Icc 1 N,
          capPrefixMax gamma k * (c k - c (k + 1)) := hfinish

/-- Interleave two sequences as `fb 2, fa 2, fb 3, fa 3, ...`. -/
noncomputable def interleave (fb fa : ℕ → ℚ) (k : ℕ) : ℚ :=
  if k % 2 = 1 then fb (k / 2 + 2) else fa (k / 2 + 1)

/-- Reindex an interleaved finite sum as a sum of pairs. -/
lemma sum_interleave (fb fa : ℕ → ℚ) (q : ℕ) (hq : 2 ≤ q) :
    (∑ k ∈ Finset.Icc 1 (2 * q - 2), interleave fb fa k) =
      ∑ r ∈ Finset.Icc 2 q, (fb r + fa r) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num [Finset.sum_Icc_succ_top, interleave]
  | succ q hq ih =>
      have he : 2 * (q + 1) - 2 = (2 * q - 1) + 1 := by omega
      rw [he, Finset.sum_Icc_succ_top (a := 1) (b := 2 * q - 1) (by omega)]
      rw [show 2 * q - 1 = (2 * q - 2) + 1 by omega,
        Finset.sum_Icc_succ_top (a := 1) (b := 2 * q - 2) (by omega), ih]
      rw [Finset.sum_Icc_succ_top (a := 2) (b := q) (by omega)]
      have hmod1 : (2 * q - 1) % 2 = 1 := by omega
      have hmod2 : (2 * q) % 2 = 0 := by omega
      have hdiv1 : (2 * q - 1) / 2 + 2 = q + 1 := by omega
      have hdiv2 : (2 * q) / 2 + 1 = q + 1 := by omega
      have hfb : interleave fb fa (2 * q - 1) = fb (q + 1) := by
        simp [interleave, hmod1, hdiv1]
      have hfa : interleave fb fa (2 * q) = fa (q + 1) := by
        simp [interleave, hmod2, hdiv2]
      rw [show 2 * q - 2 + 1 = 2 * q - 1 by omega,
        show 2 * q - 1 + 1 = 2 * q by omega, hfb, hfa]
      ring

/-- Positive coefficient of `b_r`. -/
noncomputable def chainGammaB (q n r : ℕ) : ℚ :=
  (q : ℚ) * (GeneralProfileBands.gB n r : ℚ)

/-- Negative coefficient of `a_r`; the excluded dummy `a_q` is zero. -/
noncomputable def chainGammaA (q n r : ℕ) : ℚ :=
  if r = q then 0 else -((q : ℚ) + n - 1) * (GeneralProfileBands.gB n r : ℚ)

/-- The excluded dummy `a_q` is zero. -/
noncomputable def chainValA (lam : ℕ → ℕ → ℚ) (q r : ℕ) : ℚ :=
  if r = q then 0 else chainA lam q r

/-- Coefficients on the interleaved chain, extended by zero. -/
noncomputable def chainGamma (q n k : ℕ) : ℚ :=
  if k ≤ 2 * q - 2 then
    interleave (chainGammaB q n) (chainGammaA q n) k
  else 0

/-- Values on the interleaved chain, extended by zero. -/
noncomputable def chainY (lam : ℕ → ℕ → ℚ) (q k : ℕ) : ℚ :=
  if k ≤ 2 * q - 2 then
    interleave (chainB lam q) (chainValA lam q) k
  else 0

/-- The cap `theta_r`, including `theta_(q+1)=0`. -/
noncomputable def chainTheta (q n r : ℕ) : ℚ :=
  if r = q + 1 then 0 else ((n : ℚ) - 2) / (n + r - 2)

/-- Cap of the `b_r` entry. -/
noncomputable def chainBCap (q n J r : ℕ) : ℚ :=
  if r ≤ q + 1 - J then 1 else chainTheta q n r

/-- Cap of the `a_r` entry, with zero at the excluded `a_q`. -/
noncomputable def chainACap (q n J r : ℕ) : ℚ :=
  if r = q then 0 else if r ≤ q - J then 1 else ((n : ℚ) - 2) / (n + r - 2)

/-- Caps on the interleaved chain, extended by zero. -/
noncomputable def chainCap (q n J k : ℕ) : ℚ :=
  if k ≤ 2 * q - 2 then interleave (chainBCap q n J) (chainACap q n J) k else 0

/-- Running prefix maximum at `b_r`; this is `max(0,H_2,...,H_r)`. -/
noncomputable def chainM (q n r : ℕ) : ℚ :=
  capPrefixMax (chainGamma q n) (2 * r - 3)

/-- The explicit diagonal-chain bound `CH(q,n,J)`. -/
noncomputable def chainCH (q n J : ℕ) : ℚ :=
  -((n : ℚ) - 1) * n - (Nat.choose (n + q - 3) (q - 1) : ℚ) +
    ∑ r ∈ Finset.Icc 2 q,
      chainM q n r * (chainBCap q n J r - chainBCap q n J (r + 1))

lemma chainGamma_apply {q n k : ℕ} (hk : k ≤ 2 * q - 2) :
    chainGamma q n k = interleave (chainGammaB q n) (chainGammaA q n) k := by
  simp [chainGamma, hk]

lemma chainY_apply {lam : ℕ → ℕ → ℚ} {q k : ℕ} (hk : k ≤ 2 * q - 2) :
    chainY lam q k = interleave (chainB lam q) (chainValA lam q) k := by
  simp [chainY, hk]

lemma chainCap_apply {q n J k : ℕ} (hk : k ≤ 2 * q - 2) :
    chainCap q n J k = interleave (chainBCap q n J) (chainACap q n J) k := by
  simp [chainCap, hk]

lemma interleave_mul (fb fa gb ga : ℕ → ℚ) (k : ℕ) :
    interleave fb fa k * interleave gb ga k =
      interleave (fun r => fb r * gb r) (fun r => fa r * ga r) k := by
  by_cases hk : k % 2 = 1 <;> simp [interleave, hk]

/-- The interleaved objective is exactly the two-sum chain objective. -/
lemma chain_sum_objective (lam : ℕ → ℕ → ℚ) (q n : ℕ) (hq : 4 ≤ q) :
    (∑ k ∈ Finset.Icc 1 (2 * q - 2), chainGamma q n k * chainY lam q k) =
      (q : ℚ) * ∑ r ∈ Finset.Icc 2 q,
        (GeneralProfileBands.gB n r : ℚ) * chainB lam q r -
      ((q : ℚ) + n - 1) * ∑ r ∈ Finset.Icc 2 (q - 1),
        (GeneralProfileBands.gB n r : ℚ) * chainA lam q r := by
  calc
    (∑ k ∈ Finset.Icc 1 (2 * q - 2), chainGamma q n k * chainY lam q k) =
        ∑ k ∈ Finset.Icc 1 (2 * q - 2),
          interleave (fun r => chainGammaB q n r * chainB lam q r)
            (fun r => chainGammaA q n r * chainValA lam q r) k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [chainGamma_apply hk.2, chainY_apply hk.2, interleave_mul]
    _ = ∑ r ∈ Finset.Icc 2 q,
          (chainGammaB q n r * chainB lam q r +
            chainGammaA q n r * chainValA lam q r) :=
      sum_interleave _ _ q (by omega)
    _ = _ := by
      have hsplit := Finset.sum_Icc_succ_top (a := 2) (b := q - 1)
        (by omega) (fun r => chainGammaA q n r * chainValA lam q r)
      have hqq : q - 1 + 1 = q := by omega
      rw [hqq] at hsplit
      rw [Finset.sum_add_distrib, hsplit, Finset.mul_sum, Finset.mul_sum]
      have hAr : (∑ r ∈ Finset.Icc 2 (q - 1),
          chainGammaA q n r * chainValA lam q r) =
          -((q : ℚ) + n - 1) * ∑ r ∈ Finset.Icc 2 (q - 1),
            (GeneralProfileBands.gB n r : ℚ) * chainA lam q r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hrq : r ≠ q := by omega
        simp [chainGammaA, chainValA, hrq]
        ring
      rw [hAr]
      simp [chainGammaA, chainValA, chainGammaB]
      have hB : (∑ x ∈ Finset.Icc 2 q,
          (q : ℚ) * (GeneralProfileBands.gB n x : ℚ) * chainB lam q x) =
          ∑ x ∈ Finset.Icc 2 q,
            (q : ℚ) * ((GeneralProfileBands.gB n x : ℚ) * chainB lam q x) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      have hA : (1 - ((q : ℚ) + n)) *
          (∑ x ∈ Finset.Icc 2 (q - 1),
            (GeneralProfileBands.gB n x : ℚ) * chainA lam q x) =
          -∑ x ∈ Finset.Icc 2 (q - 1),
            ((q : ℚ) + n - 1) * ((GeneralProfileBands.gB n x : ℚ) * chainA lam q x) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      rw [hB, hA]
      ring

lemma capPrefixMax_even {q n r : ℕ} (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    capPrefixMax (chainGamma q n) (2 * r - 2) = chainM q n r := by
  have hidx : 2 * r - 2 = (2 * r - 3) + 1 := by omega
  have hmod : (2 * r - 2) % 2 = 0 := by omega
  have hdiv : (2 * r - 2) / 2 + 1 = r := by omega
  have hg : chainGamma q n (2 * r - 2) = chainGammaA q n r := by
    rw [chainGamma_apply (by omega)]
    simp [interleave, hmod, hdiv]
  have hgn : chainGamma q n (2 * r - 2) ≤ 0 := by
    rw [hg]
    unfold chainGammaA
    split_ifs
    · exact le_rfl
    · have hqQ : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact neg_nonpos.mpr (by linarith)
      · positivity
  have hs := capPrefixSum_succ (chainGamma q n) (2 * r - 3)
  rw [← hidx, hg] at hs
  have hle : capPrefixSum (chainGamma q n) (2 * r - 2) ≤
      capPrefixMax (chainGamma q n) (2 * r - 3) := by
    have hsum : capPrefixSum (chainGamma q n) (2 * r - 2) ≤
        capPrefixSum (chainGamma q n) (2 * r - 3) := by linarith
    exact hsum.trans (capPrefixSum_le_max _ _)
  unfold chainM
  rw [hidx]
  apply max_eq_left
  rw [← hidx]
  exact hle

lemma chainY_b {lam : ℕ → ℕ → ℚ} {q r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    chainY lam q (2 * r - 3) = chainB lam q r := by
  have hmod : (2 * r - 3) % 2 = 1 := by omega
  have hdiv : (2 * r - 3) / 2 + 2 = r := by omega
  rw [chainY_apply (by omega)]
  simp [interleave, hmod, hdiv]

lemma chainY_a {lam : ℕ → ℕ → ℚ} {q r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    chainY lam q (2 * r - 2) = chainValA lam q r := by
  have hmod : (2 * r - 2) % 2 = 0 := by omega
  have hdiv : (2 * r - 2) / 2 + 1 = r := by omega
  rw [chainY_apply (by omega)]
  simp [interleave, hmod, hdiv]

lemma chainY_next_b {lam : ℕ → ℕ → ℚ} {q r : ℕ} (hr2 : 2 ≤ r) (hrq : r < q) :
    chainY lam q (2 * r - 1) = chainB lam q (r + 1) := by
  have hmod : (2 * r - 1) % 2 = 1 := by omega
  have hdiv : (2 * r - 1) / 2 + 2 = r + 1 := by omega
  rw [chainY_apply (by omega)]
  simp [interleave, hmod, hdiv]

lemma chainCap_b {q n J r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    chainCap q n J (2 * r - 3) = chainBCap q n J r := by
  have hmod : (2 * r - 3) % 2 = 1 := by omega
  have hdiv : (2 * r - 3) / 2 + 2 = r := by omega
  rw [chainCap_apply (by omega)]
  simp [interleave, hmod, hdiv]

lemma chainCap_a {q n J r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    chainCap q n J (2 * r - 2) = chainACap q n J r := by
  have hmod : (2 * r - 2) % 2 = 0 := by omega
  have hdiv : (2 * r - 2) / 2 + 1 = r := by omega
  rw [chainCap_apply (by omega)]
  simp [interleave, hmod, hdiv]

lemma chainCap_next_b {q n J r : ℕ} (hJ : 2 ≤ J) (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    chainCap q n J (2 * r - 1) = chainBCap q n J (r + 1) := by
  by_cases hr : r = q
  · subst r
    have hnot : ¬ 2 * q - 1 ≤ 2 * q - 2 := by omega
    have hcap : ¬ q + 1 ≤ q + 1 - J := by omega
    simp [chainCap, hnot, chainBCap, hcap, chainTheta]
  · have hmod : (2 * r - 1) % 2 = 1 := by omega
    have hdiv : (2 * r - 1) / 2 + 2 = r + 1 := by omega
    rw [chainCap_apply (by omega)]
    simp [interleave, hmod, hdiv]

/-- Reindex the cap-difference sum produced by the generic chain theorem. -/
lemma chain_sum_cap_bound (q n J : ℕ) (hq : 4 ≤ q) (hJ : 2 ≤ J) :
    (∑ k ∈ Finset.Icc 1 (2 * q - 2),
      capPrefixMax (chainGamma q n) k * (chainCap q n J k - chainCap q n J (k + 1))) =
    ∑ r ∈ Finset.Icc 2 q,
      chainM q n r * (chainBCap q n J r - chainBCap q n J (r + 1)) := by
  calc
    (∑ k ∈ Finset.Icc 1 (2 * q - 2),
      capPrefixMax (chainGamma q n) k * (chainCap q n J k - chainCap q n J (k + 1))) =
      ∑ k ∈ Finset.Icc 1 (2 * q - 2),
        interleave
          (fun r => chainM q n r * (chainBCap q n J r - chainACap q n J r))
          (fun r => chainM q n r * (chainACap q n J r - chainBCap q n J (r + 1))) k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hodd : k % 2 = 1
      · let r := k / 2 + 2
        have hr2 : 2 ≤ r := by dsimp [r]; omega
        have hrq : r ≤ q := by dsimp [r]; omega
        have hkval : k = 2 * r - 3 := by dsimp [r]; omega
        have hknext : k + 1 = 2 * r - 2 := by dsimp [r]; omega
        have hdiv : k / 2 + 2 = r := rfl
        rw [hkval, show 2 * r - 3 + 1 = 2 * r - 2 by omega,
          chainCap_b hr2 hrq, chainCap_a hr2 hrq]
        simp [interleave, show (2 * r - 3) % 2 = 1 by omega,
          show (2 * r - 3) / 2 + 2 = r by omega, chainM]
      · have heven : k % 2 = 0 := by omega
        let r := k / 2 + 1
        have hr2 : 2 ≤ r := by dsimp [r]; omega
        have hrq : r ≤ q := by dsimp [r]; omega
        have hkval : k = 2 * r - 2 := by dsimp [r]; omega
        have hknext : k + 1 = 2 * r - 1 := by dsimp [r]; omega
        have hdiv : k / 2 + 1 = r := rfl
        rw [hkval, show 2 * r - 2 + 1 = 2 * r - 1 by omega,
          capPrefixMax_even hq hr2 hrq,
          chainCap_a hr2 hrq, chainCap_next_b hJ hr2 hrq]
        simp [interleave, show (2 * r - 2) % 2 = 0 by omega,
          show (2 * r - 2) / 2 + 1 = r by omega]
    _ = ∑ r ∈ Finset.Icc 2 q,
          (chainM q n r * (chainBCap q n J r - chainACap q n J r) +
            chainM q n r * (chainACap q n J r - chainBCap q n J (r + 1))) :=
      sum_interleave _ _ q (by omega)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      ring

/-- **Theorem `thm:chainbound`**: the canonical cap objective is bounded by
`CH(q,n,J)`. -/
theorem thm_chainbound {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hJ2 : 2 ≤ J) (hJq : J ≤ q - 1) {lam : ℕ → ℕ → ℚ}
    (hlam : CapArray q n J lam) :
    capObjective q n lam ≤ chainCH q n J := by
  obtain ⟨hAB, hBA, hB0, hBcap, hAcap⟩ :=
    lem_chain_order_and_caps hq hn hJ2 hJq hlam
  have hymono : ∀ k, 1 ≤ k → k ≤ 2 * q - 2 →
      chainY lam q (k + 1) ≤ chainY lam q k := by
    intro k hk1 hkN
    by_cases hklast : k = 2 * q - 2
    · subst k
      have hlast : chainY lam q (2 * q - 2) = 0 := by
        rw [chainY_a (q := q) (r := q) (by omega) le_rfl]
        simp [chainValA]
      have hout : chainY lam q (2 * q - 2 + 1) = 0 := by
        simp [chainY, show ¬ 2 * q - 2 + 1 ≤ 2 * q - 2 by omega]
      rw [hout, hlast]
    · have hklt : k < 2 * q - 2 := by omega
      have hkdiv := Nat.div_add_mod k 2
      by_cases hodd : k % 2 = 1
      · let r := k / 2 + 2
        have hr2 : 2 ≤ r := by dsimp [r]; omega
        have hrq : r ≤ q := by dsimp [r]; omega
        have hkval : k = 2 * r - 3 := by dsimp [r]; omega
        rw [hkval, show 2 * r - 3 + 1 = 2 * r - 2 by omega,
          chainY_b hr2 (by omega), chainY_a hr2 (by omega)]
        by_cases hr : r = q
        · simpa [chainValA, hr] using hB0 r hr2 hrq
        · have hrq' : r ≤ q - 1 := by omega
          simpa [chainValA, hr] using hAB r hr2 hrq'
      · have heven : k % 2 = 0 := by omega
        let r := k / 2 + 1
        have hr2 : 2 ≤ r := by dsimp [r]; omega
        have hrq : r < q := by dsimp [r]; omega
        have hkval : k = 2 * r - 2 := by dsimp [r]; omega
        rw [hkval, show 2 * r - 2 + 1 = 2 * r - 1 by omega,
          chainY_a hr2 (by omega), chainY_next_b hr2 hrq]
        have hrne : r ≠ q := by omega
        simpa [chainValA, hrne] using hBA r hr2 (by omega)
  have hyc : ∀ k, 1 ≤ k → k ≤ 2 * q - 2 →
      chainY lam q k ≤ chainCap q n J k := by
    intro k hk1 hkN
    by_cases hodd : k % 2 = 1
    · let r := k / 2 + 2
      have hr2 : 2 ≤ r := by dsimp [r]; omega
      have hrq : r ≤ q := by dsimp [r]; omega
      have hkval : k = 2 * r - 3 := by dsimp [r]; omega
      rw [hkval, chainY_b hr2 hrq, chainCap_b hr2 hrq]
      have hc := hBcap r hr2 hrq
      have hrne : r ≠ q + 1 := by omega
      simpa [chainBCap, chainTheta, hrne] using hc
    · have heven : k % 2 = 0 := by omega
      let r := k / 2 + 1
      have hr2 : 2 ≤ r := by dsimp [r]; omega
      have hrq : r ≤ q := by dsimp [r]; omega
      have hkval : k = 2 * r - 2 := by dsimp [r]; omega
      rw [hkval, chainY_a hr2 hrq, chainCap_a hr2 hrq]
      by_cases hr : r = q
      · simp [chainValA, chainACap, hr]
      · have hc := hAcap r hr2 (by omega)
        simpa [chainValA, chainACap, hr] using hc
  have hbound := capped_chain_bound (2 * q - 2) (chainGamma q n)
    (chainY lam q) (chainCap q n J)
    (by simp [chainGamma, show ¬ 2 * q - 2 + 1 ≤ 2 * q - 2 by omega])
    (by simp [chainY, show ¬ 2 * q - 2 + 1 ≤ 2 * q - 2 by omega])
    (by simp [chainY, show ¬ 2 * q - 2 + 2 ≤ 2 * q - 2 by omega])
    (by simp [chainCap, show ¬ 2 * q - 2 + 1 ≤ 2 * q - 2 by omega])
    (by simp [chainCap, show ¬ 2 * q - 2 + 2 ≤ 2 * q - 2 by omega])
    hymono hyc
  rw [chain_sum_objective lam q n hq, chain_sum_cap_bound q n J hq hJ2] at hbound
  unfold capObjective chainCH
  linarith

/-- The `defectF` form of `thm:chainbound`, with the conventional dummy
column made explicit. -/
theorem thm_chainbound_defect {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hJ2 : 2 ≤ J) (hJq : J ≤ q - 1) {lam : ℕ → ℕ → ℚ}
    (hlam : CapArray q n J lam) (hzero : lam q 0 = 0) :
    Paper11.LP.defectF q n lam ≤ chainCH q n J := by
  rw [defectF_eq_capObjective hq hzero]
  exact thm_chainbound hq hn hJ2 hJq hlam

/-- The cap inequality follows when `CH` is at most the truncation slack. -/
theorem cap_inequality_of_chainCH {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hJ2 : 2 ≤ J) (hJq : J ≤ q - 1)
    (hCH : chainCH q n J ≤ (profileSlack q n : ℚ))
    {lam : ℕ → ℕ → ℚ} (hlam : CapArray q n J lam) (hzero : lam q 0 = 0) :
    Paper11.LP.defectF q n lam ≤ (profileSlack q n : ℚ) :=
  (thm_chainbound_defect hq hn hJ2 hJq hlam hzero).trans hCH

/-- The prefix sum at `b_r`, in the paper's explicit binomial form. -/
noncomputable def chainH (q n r : ℕ) : ℚ :=
  (q : ℚ) * (Nat.choose (n + r - 2) r : ℚ) -
    ((n : ℚ) - 1) * (Nat.choose (n + r - 2) (r - 1) : ℚ) +
    (n : ℚ) * (n - 1)

/-- The paper's `M_r=max(0,H_2,...,H_r)`. -/
noncomputable def chainPaperM (q n : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | r + 2 => max (chainPaperM q n (r + 1)) (chainH q n (r + 2))

lemma chainH_succ {q n r : ℕ} (hn : 2 ≤ n) (hr2 : 2 ≤ r) (hrq : r < q) :
    chainH q n (r + 1) = chainH q n r + chainGammaA q n r + chainGammaB q n (r + 1) := by
  have hrne : r ≠ q := by omega
  have hp := Nat.choose_succ_succ' (n + r - 2) (r - 1)
  have hpQ : (Nat.choose (n + (r + 1) - 2) r : ℚ) =
      (Nat.choose (n + r - 2) (r - 1) : ℚ) +
        (Nat.choose (n + r - 2) r : ℚ) := by
    have harg1 : n + r - 2 + 1 = n + (r + 1) - 2 := by omega
    have harg2 : r - 1 + 1 = r := by omega
    rw [harg1, harg2] at hp
    exact_mod_cast hp
  have hH : chainH q n (r + 1) =
      (q : ℚ) * (Nat.choose (n + (r + 1) - 2) (r + 1) : ℚ) -
        ((n : ℚ) - 1) * (Nat.choose (n + (r + 1) - 2) r : ℚ) +
        (n : ℚ) * (n - 1) := by
    unfold chainH
    congr 2 <;> omega
  rw [hH, hpQ]
  unfold chainH chainGammaA chainGammaB GeneralProfileBands.gB
  simp only [hrne, ↓reduceIte]
  ring

lemma capPrefixSum_at_b {q n r : ℕ} (hn : 2 ≤ n) (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    capPrefixSum (chainGamma q n) (2 * r - 3) = chainH q n r := by
  induction r, hr2 using Nat.le_induction with
  | base =>
      have hB : (Nat.choose n 1 : ℚ) = (n : ℚ) := by simp
      have harg : n + 2 - 2 = n := by omega
      have hq1 : 1 ≤ 2 * q - 2 := by omega
      simp [capPrefixSum, chainGamma, interleave, chainGammaB, chainH,
        GeneralProfileBands.gB, harg, hq1]
      ring
  | succ r hr2 ih =>
      have hrq' : r < q := by omega
      have hidx1 : 2 * (r + 1) - 3 = (2 * r - 2) + 1 := by omega
      have hidx2 : 2 * r - 2 = (2 * r - 3) + 1 := by omega
      have hmodA : (2 * r - 2) % 2 = 0 := by omega
      have hdivA : (2 * r - 2) / 2 + 1 = r := by omega
      have hmodB : (2 * r - 1) % 2 = 1 := by omega
      have hdivB : (2 * r - 1) / 2 + 2 = r + 1 := by omega
      rw [hidx1, capPrefixSum_succ]
      have hprev : capPrefixSum (chainGamma q n) (2 * r - 2) =
          chainH q n r + chainGammaA q n r := by
        have hgA0 : chainGamma q n (2 * r - 2) = chainGammaA q n r := by
          rw [chainGamma_apply (by omega)]
          simp [interleave, hmodA, hdivA]
        calc
          capPrefixSum (chainGamma q n) (2 * r - 2) =
              capPrefixSum (chainGamma q n) (2 * r - 3) + chainGamma q n (2 * r - 2) := by
            have hs2 := capPrefixSum_succ (chainGamma q n) (2 * r - 3)
            rw [← hidx2] at hs2
            exact hs2
          _ = chainH q n r + chainGammaA q n r := by rw [ih (by omega), hgA0]
      rw [hprev]
      have hgA : chainGamma q n (2 * r - 2) = chainGammaA q n r := by
        rw [chainGamma_apply (by omega)]
        simp [interleave, hmodA, hdivA]
      have hgB : chainGamma q n (2 * r - 1) = chainGammaB q n (r + 1) := by
        rw [chainGamma_apply (by omega)]
        simp [interleave, hmodB, hdivB]
      rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega, hgB,
        chainH_succ hn hr2 hrq']

lemma chainM_eq_paperM {q n r : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n) (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    chainM q n r = chainPaperM q n r := by
  induction r, hr2 using Nat.le_induction with
  | base =>
      have h2 := capPrefixSum_at_b (q := q) (n := n) hn (r := 2) (by omega) (by omega)
      simp [chainM, chainPaperM, capPrefixMax, h2]
  | succ r hr2 ih =>
      have hrq' : r < q := by omega
      have hidx : 2 * (r + 1) - 3 = (2 * r - 2) + 1 := by omega
      have hpM : chainPaperM q n (r + 1) =
          max (chainPaperM q n r) (chainH q n (r + 1)) := by
        rw [show r + 1 = (r - 1) + 2 by omega, chainPaperM]
        congr 2 <;> omega
      have hsnew : capPrefixSum (chainGamma q n) (2 * r - 2 + 1) =
          chainH q n (r + 1) := by
        rw [← hidx]
        exact capPrefixSum_at_b hn (by omega) (by omega)
      rw [chainM, hidx, capPrefixMax, capPrefixMax_even hq hr2 (by omega),
        ih (by omega), hsnew, hpM]

/-- A row inequality valid on every cap array. -/
def CapValidRow (q n J : ℕ) (A : ℕ → ℚ) (b : ℚ) : Prop :=
  ∀ lam : ℕ → ℕ → ℚ, CapArray q n J lam →
    (∑ k ∈ Finset.Icc 1 (2 * q - 2), A k * chainY lam q k) ≤ b

/-- **Definition `def:capcert`, finite-row form.**  The canonical cap-matrix
rows are included through `rowsValid`; additional valid rows are harmless. -/
structure CapCertificate (q n J : ℕ) where
  Row : Type
  [rowFintype : Fintype Row]
  A : Row → ℕ → ℚ
  b : Row → ℚ
  mu : Row → ℚ
  mu_nonneg : ∀ i, 0 ≤ mu i
  dual : ∀ k ∈ Finset.Icc 1 (2 * q - 2),
    chainGamma q n k ≤ ∑ i, mu i * A i k
  bound : -((n : ℚ) - 1) * n - (Nat.choose (n + q - 3) (q - 1) : ℚ) +
    (∑ i, mu i * b i) ≤ (profileSlack q n : ℚ)
  rowsValid : ∀ i, CapValidRow q n J (A i) (b i)

lemma chainY_nonneg {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℚ} (hlam : CapArray q n J lam)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ 2 * q - 2) : 0 ≤ chainY lam q k := by
  by_cases hodd : k % 2 = 1
  · let r := k / 2 + 2
    have hr2 : 2 ≤ r := by dsimp [r]; omega
    have hrq : r ≤ q := by dsimp [r]; omega
    have hkval : k = 2 * r - 3 := by dsimp [r]; omega
    rw [hkval, chainY_b hr2 hrq]
    exact (hlam.1 r (rowW q r) hr2 hrq (by unfold rowW; omega) le_rfl).1
  · have heven : k % 2 = 0 := by omega
    let r := k / 2 + 1
    have hr2 : 2 ≤ r := by dsimp [r]; omega
    have hrq : r ≤ q := by dsimp [r]; omega
    have hkval : k = 2 * r - 2 := by dsimp [r]; omega
    rw [hkval, chainY_a hr2 hrq]
    by_cases hr : r = q
    · simp [chainValA, hr]
    · have hw1 : 1 ≤ q - r := by omega
      have hwle : q - r ≤ rowW q r := by unfold rowW; omega
      simpa [chainValA, hr] using (hlam.1 r (q - r) hr2 (by omega) hw1 hwle).1

/-- **Lemma `lem:capcert`**: exact weak duality for a cap certificate. -/
theorem lem_capcert {q n J : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (cert : CapCertificate q n J) {lam : ℕ → ℕ → ℚ}
    (hlam : CapArray q n J lam) :
    capObjective q n lam ≤ (profileSlack q n : ℚ) := by
  classical
  letI := cert.rowFintype
  let N := 2 * q - 2
  have hnonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤ chainY lam q k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact chainY_nonneg hq hn hlam hk.1 hk.2
  have hfirst : (∑ k ∈ Finset.Icc 1 N, chainGamma q n k * chainY lam q k) ≤
      ∑ k ∈ Finset.Icc 1 N, (∑ i, cert.mu i * cert.A i k) * chainY lam q k := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (cert.dual k hk) (hnonneg k hk)
  have hswap : (∑ k ∈ Finset.Icc 1 N,
      (∑ i, cert.mu i * cert.A i k) * chainY lam q k) =
      ∑ i, cert.mu i * (∑ k ∈ Finset.Icc 1 N, cert.A i k * chainY lam q k) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hsecond : (∑ i, cert.mu i *
      (∑ k ∈ Finset.Icc 1 N, cert.A i k * chainY lam q k)) ≤
      ∑ i, cert.mu i * cert.b i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (cert.rowsValid i lam hlam) (cert.mu_nonneg i)
  have hobj := chain_sum_objective lam q n hq
  have hbound := cert.bound
  have hchain : -((n : ℚ) - 1) * n - (Nat.choose (n + q - 3) (q - 1) : ℚ) +
      (∑ k ∈ Finset.Icc 1 (2 * q - 2), chainGamma q n k * chainY lam q k) ≤
      (profileSlack q n : ℚ) := by
    dsimp [N] at hfirst hswap hsecond
    linarith
  unfold capObjective
  rw [hobj] at hchain
  linarith

/-- **Lemma `lem:capdefect`**, in the range supported by the existing exact
`Phi`-recurrence (`q≥5`). -/
theorem lem_capdefect (S : NS) (hq : 5 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) (hn : 2 ≤ S.Pleft.card)
    (J : ℕ) (hJ : 2 ≤ J)
    (hprefix : ∀ w, 1 ≤ w → w < J → Paper11.P_w S w ≤ S.Pleft.card - 1)
    (hprev : Bq (S.q - 1) S.Pleft.card ≤
      (GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)).W0)
    (hcap : ∀ lam, CapArray S.q S.Pleft.card J lam →
      Paper11.LP.defectF S.q S.Pleft.card lam ≤ (profileSlack S.q S.Pleft.card : ℚ)) :
    Bq S.q S.Pleft.card ≤ S.W0 := by
  let T := GeneralTruncation.truncNS S (by omega : 4 ≤ S.q)
  have hsound := lem_capsound S (by omega) hn J hJ hprefix
  have hF := hcap (gLam S) hsound
  have hR : -profileSlack S.q S.Pleft.card ≤ GeneralTruncation.truncDefect S :=
    Paper11.LP.truncDefect_ge_neg_of_defectF_le S (profileSlack S.q S.Pleft.card)
      (by omega) hn hF
  have hrec : GeneralTruncation.gapG S = GeneralTruncation.gapG T +
      GeneralTruncation.truncDefect S := by
    simpa [T] using GeneralTruncation.truncNS_gap_rec S hq hplast
  have hTq : T.q = S.q - 1 := by
    dsimp [T]
    exact GeneralTruncation.truncNS_q S (by omega)
  have hTP : T.Pleft.card = S.Pleft.card := by
    dsimp [T]
    exact congrArg Finset.card (GeneralTruncation.truncNS_Pleft S (by omega) hplast)
  have hprev' : Bq (S.q - 1) S.Pleft.card ≤ T.W0 := by
    simpa [T] using hprev
  unfold GeneralTruncation.gapG at hrec
  rw [hTq, hTP, Paper11.LP.truncPhi_eq_final] at hrec
  rw [Paper11.LP.truncPhi_eq_final (S.q - 1) S.Pleft.card] at hrec
  unfold profileSlack profileDelta Paper11.LP.profileDelta at hR
  linarith

end

end NumericalSemigroup.Paper12

#print axioms NumericalSemigroup.Paper12.lem_capsound
#print axioms NumericalSemigroup.Paper12.lem_chain_order_and_caps
#print axioms NumericalSemigroup.Paper12.defectF_eq_capObjective
#print axioms NumericalSemigroup.Paper12.capped_chain_bound
#print axioms NumericalSemigroup.Paper12.sum_interleave
#print axioms NumericalSemigroup.Paper12.chain_sum_objective
#print axioms NumericalSemigroup.Paper12.capPrefixMax_even
#print axioms NumericalSemigroup.Paper12.chain_sum_cap_bound
#print axioms NumericalSemigroup.Paper12.thm_chainbound
#print axioms NumericalSemigroup.Paper12.thm_chainbound_defect
#print axioms NumericalSemigroup.Paper12.capPrefixSum_at_b
#print axioms NumericalSemigroup.Paper12.chainM_eq_paperM
#print axioms NumericalSemigroup.Paper12.lem_capcert
#print axioms NumericalSemigroup.Paper12.cap_inequality_of_chainCH
#print axioms NumericalSemigroup.Paper12.lem_capdefect
