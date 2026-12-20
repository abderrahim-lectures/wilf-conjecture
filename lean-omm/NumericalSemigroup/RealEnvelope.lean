import NumericalSemigroup.EnvelopeBoolean
import NumericalSemigroup.BandIdentity
import NumericalSemigroup.N2FinalConditional
import NumericalSemigroup.ConcentratedAudit

/-!
# The real-table large-n band envelope (Theorem A) and semigroup instantiation
-/

open scoped BigOperators
open Finset MeasureTheory
open scoped ENNReal
open NumericalSemigroup Section5 NumericalSemigroup.BandIdentity

namespace RealEnvelope

open EnvelopeBoolean

/-- `B_r = C(n+r-2, r)` over `ℝ`. -/
noncomputable def BR (n r : ℕ) : ℝ := ((n + r - 2).choose r : ℝ)

/-- The shifted-family bound `Phi_q(n)` in its binomial form. -/
noncomputable def PhiR (n q : ℕ) : ℝ :=
  -((n.choose 3 : ℕ) : ℝ) -
    ∑ r ∈ Finset.Ico 4 q, (((n + r - 2).choose r : ℕ) : ℝ)

/-- The compact closed form `n^2 - C(n+q-2, q-1)` of `Phi_q(n)`. -/
noncomputable def PhiSimple (n q : ℕ) : ℝ :=
  (n : ℝ) ^ 2 - ((n + q - 2).choose (q - 1) : ℝ)

lemma B_rat_eq_BR (n r : ℕ) : ((B n r : ℚ) : ℝ) = BR n r := by
  unfold BR B
  push_cast
  rfl

/-- Base identity at `q = 4` for `PhiSimple = PhiR`. -/
lemma phi_base (n : ℕ) (hn : 2 ≤ n) : PhiSimple n 4 = PhiR n 4 := by
  unfold PhiSimple PhiR
  have hIco : Finset.Ico 4 4 = (∅ : Finset ℕ) := by simp
  rw [hIco, Finset.sum_empty]
  have hH4 : (((n + 4 - 2).choose (4 - 1) : ℕ) : ℝ) =
      (n : ℝ) + ((n.choose 2 : ℕ) : ℝ) + (((n + 1).choose 3 : ℕ) : ℝ) := by
    have harg : n + 4 - 2 = n + 2 := by omega
    rw [harg]
    have hp2 : (n + 2).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 := by
      simpa using Nat.choose_succ_succ (n + 1) 2
    have hp1 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := by
      simpa using Nat.choose_succ_succ n 1
    have hn1 : n.choose 1 = n := by simp
    rw [hp2, hp1, hn1]
    push_cast
    ring
  rw [hH4]
  have h2 : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have := ConcentratedAudit.cast_choose_two n
    have hcast : (((n.choose 2 : ℕ) : ℚ) : ℝ) = ((n.choose 2 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [← hcast, this]; push_cast; ring
  have h3 : (((n + 1).choose 3 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) / 6 := by
    have := ConcentratedAudit.cast_choose_three (n + 1)
    have hcast : ((((n + 1).choose 3 : ℕ) : ℚ) : ℝ) =
        (((n + 1).choose 3 : ℕ) : ℝ) := by push_cast; rfl
    rw [← hcast, this]; push_cast; ring
  have h4 : ((n.choose 3 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have := ConcentratedAudit.cast_choose_three n
    have hcast : (((n.choose 3 : ℕ) : ℚ) : ℝ) = ((n.choose 3 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [← hcast, this]; push_cast; ring
  rw [h2, h3, h4]
  ring

/-- `PhiSimple` agrees with the binomial `PhiR` for every `q ≥ 4`. -/
lemma phiSimple_eq_phiR (n q : ℕ) (hn : 2 ≤ n) (hq : 4 ≤ q) :
    PhiSimple n q = PhiR n q := by
  induction q, hq using Nat.le_induction with
  | base => exact phi_base n hn
  | succ q hq ih =>
      have hR : PhiR n (q + 1) = PhiR n q - BR n q := by
        unfold PhiR
        have hIco : Finset.Ico 4 (q + 1) = insert q (Finset.Ico 4 q) := by
          ext r
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : q ∉ Finset.Ico 4 q := by simp
        rw [hIco, Finset.sum_insert hnot]
        have hterm : (((n + q - 2).choose q : ℕ) : ℝ) = BR n q := by
          unfold BR; rfl
        rw [hterm]
        ring
      have hS : PhiSimple n (q + 1) = PhiSimple n q - BR n q := by
        unfold PhiSimple BR
        have hpascal := Nat.choose_succ_succ (n + q - 2) (q - 1)
        -- C(n+q-1,q) = C(n+q-2,q-1)+C(n+q-2,q)
        have h1 : n + (q + 1) - 2 = n + q - 1 := by omega
        have h2 : n + q - 2 + 1 = n + q - 1 := by omega
        have hp := hpascal
        have hnsucc : (n + q - 2).succ = n + q - 1 := by omega
        have hqsucc : (q - 1).succ = q := by omega
        rw [hnsucc, hqsucc] at hp
        have hcast : (((n + q - 1).choose q : ℕ) : ℝ) =
            (((n + q - 2).choose (q - 1) : ℕ) : ℝ) +
              (((n + q - 2).choose q : ℕ) : ℝ) := by
          exact_mod_cast hp
        have hqeq : q + 1 - 1 = q := by omega
        rw [h1, hqeq, hcast]
        ring
      rw [hS, hR, ih]


/-- Normalized band-table constraints from `results/key-lemma.md` (Theorem A). -/
structure IsBandTable (n q : ℕ) (lam : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 → 0 ≤ lam r w
  le_one : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 → lam r w ≤ 1
  deg : ∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 →
    lam r w ≤ lam (r - 1) w
  wmono : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ q - r + 1 →
    lam r w ≤ lam r (w + 1)
  stab : ∀ r w, 2 ≤ r → r ≤ q → r ≤ w → w + 1 ≤ q - r + 1 →
    lam r w = lam r (w + 1)

/-- Thresholded (Boolean) table at level `θ`. -/
noncomputable def boolTable (lam : ℕ → ℕ → ℝ) (θ : ℝ) (r w : ℕ) : ℝ :=
  if θ ≤ lam r w then 1 else 0

lemma boolTable_zero_or_one (lam : ℕ → ℕ → ℝ) (θ : ℝ) (r w : ℕ) :
    boolTable lam θ r w = 0 ∨ boolTable lam θ r w = 1 := by
  unfold boolTable
  split_ifs <;> simp

lemma isBandTable_boolTable {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTable n q lam) (θ : ℝ) :
    IsBandTable n q (boolTable lam θ) ∧
      (∀ r w, boolTable lam θ r w = 0 ∨ boolTable lam θ r w = 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, boolTable_zero_or_one lam θ⟩
  · intro r w hr2 hrq hw1 hwq
    unfold boolTable
    split_ifs <;> norm_num
  · intro r w hr2 hrq hw1 hwq
    unfold boolTable
    split_ifs <;> norm_num
  · intro r w hr3 hrq hw1 hwq
    have hle := hlam.deg r w hr3 hrq hw1 hwq
    unfold boolTable
    by_cases h : θ ≤ lam r w
    · rw [if_pos h, if_pos (le_trans h hle)]
    · rw [if_neg h]
      split_ifs <;> norm_num
  · intro r w hr2 hrq hw1 hwq
    have hle := hlam.wmono r w hr2 hrq hw1 hwq
    unfold boolTable
    by_cases h : θ ≤ lam r w
    · rw [if_pos h, if_pos (le_trans h hle)]
    · rw [if_neg h]
      split_ifs <;> norm_num
  · intro r w hr2 hrq hrw hwq
    have heq := hlam.stab r w hr2 hrq hrw hwq
    unfold boolTable
    rw [heq]

/-- The linear band objective of a normalized table. -/
noncomputable def tableValue (n q : ℕ) (lam : ℕ → ℕ → ℝ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1)
    + ∑ r ∈ Finset.Icc 2 q,
      (-(q : ℝ) * BR n r * lam r (q - r + 1)
        + (n : ℝ) * BR n r *
          ∑ w ∈ Finset.Icc 1 (q - r), lam r w)

/-- The canonical shifted Boolean table: active from width `2` for `r < q`,
inactive at `r = q`. -/
noncomputable def canonTable (q : ℕ) (r w : ℕ) : ℝ :=
  if r ≤ q - 1 ∧ 2 ≤ w then 1 else 0

/-- Boolean table associated to an activation sequence. -/
noncomputable def actTable (a : ℕ → ℕ) (r w : ℕ) : ℝ :=
  if a r ≤ w then 1 else 0

lemma sum_Icc_indicator_le (a L : ℕ) (ha : 1 ≤ a) :
    (∑ w ∈ Finset.Icc 1 L, (if a ≤ w then (1 : ℝ) else 0)) =
      if a ≤ L then ((L + 1 - a : ℕ) : ℝ) else 0 := by
  classical
  have hfilter : (Finset.Icc 1 L).filter (fun w => a ≤ w) =
      if a ≤ L then Finset.Icc a L else ∅ := by
    split_ifs with h
    · ext w
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · ext w
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
  have hsum : (∑ w ∈ Finset.Icc 1 L, (if a ≤ w then (1 : ℝ) else 0)) =
      (((Finset.Icc 1 L).filter (fun w => a ≤ w)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    split_ifs <;> norm_num
  rw [hsum, hfilter]
  split_ifs with h
  · rw [Nat.card_Icc]
  · simp


/-- The first active width of a Boolean table (`q+1` encodes `∞`). -/
noncomputable def activationOf (q : ℕ) (b : ℕ → ℕ → ℝ) (r : ℕ) : ℕ := by
  classical
  exact if r ≤ 1 then 1
    else if h : ∃ w, 1 ≤ w ∧ w ≤ q - r + 1 ∧ b r w = 1 then Nat.find h
      else q + 1

lemma activationOf_le_q_add_one (q : ℕ) (b : ℕ → ℕ → ℝ) (r : ℕ) :
    activationOf q b r ≤ q + 1 := by
  classical
  unfold activationOf
  split_ifs with h1 h
  · omega
  · have hs := Nat.find_spec h
    omega
  · exact le_rfl

lemma activationOf_ge_one (q : ℕ) (b : ℕ → ℕ → ℝ) (r : ℕ) :
    1 ≤ activationOf q b r := by
  classical
  unfold activationOf
  split_ifs with h1 h
  · omega
  · exact (Nat.find_spec h).1
  · omega

lemma activationOf_one (q : ℕ) (b : ℕ → ℕ → ℝ) : activationOf q b 1 = 1 := by
  classical
  unfold activationOf
  simp

lemma activationOf_spec {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTable n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    activationOf q b r = q + 1 ∨
      (1 ≤ activationOf q b r ∧ activationOf q b r ≤ q - r + 1 ∧
        b r (activationOf q b r) = 1) := by
  classical
  unfold activationOf
  rw [if_neg (by omega : ¬ r ≤ 1)]
  split_ifs with h
  · exact Or.inr (Nat.find_spec h)
  · exact Or.inl rfl

lemma activationOf_le_iff {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTable n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) (hw1 : 1 ≤ w) (hwq : w ≤ q - r + 1) :
    activationOf q b r ≤ w ↔ b r w = 1 := by
  classical
  constructor
  · intro hle
    have hspec := activationOf_spec hb hbool hr2 hrq
    rcases hspec with hinf | ⟨ha1, haq, hactive⟩
    · omega
    · have hmono_le : ∀ v, activationOf q b r ≤ v → v ≤ q - r + 1 →
          b r (activationOf q b r) ≤ b r v := by
        intro v huv
        induction v, huv using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ v huv ih =>
            intro hvq
            have hstep := hb.wmono r v hr2 hrq (by omega) (by omega)
            have ih' := ih (by omega)
            exact le_trans ih' hstep
      have hge : b r (activationOf q b r) ≤ b r w := hmono_le w hle hwq
      have hle1 : b r w ≤ 1 := hb.le_one r w hr2 hrq hw1 hwq
      rw [hactive] at hge
      rcases hbool r w with h0 | h1
      · rw [h0] at hge; norm_num at hge
      · exact h1
  · intro hbw
    unfold activationOf
    rw [if_neg (by omega : ¬ r ≤ 1)]
    have hex : ∃ u, 1 ≤ u ∧ u ≤ q - r + 1 ∧ b r u = 1 := ⟨w, hw1, hwq, hbw⟩
    rw [dif_pos hex]
    exact Nat.find_min' hex ⟨hw1, hwq, hbw⟩

lemma activationOf_le_self {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTable n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q)
    (hfin : activationOf q b r ≠ q + 1) :
    activationOf q b r ≤ r := by
  classical
  have hspec := activationOf_spec hb hbool hr2 hrq
  rcases hspec with hinf | ⟨ha1, haq, hactive⟩
  · exact absurd hinf hfin
  · by_contra hgt
    have hlt : r < activationOf q b r := by omega
    have hw1 : 1 ≤ activationOf q b r - 1 := by omega
    have hwq : activationOf q b r - 1 + 1 ≤ q - r + 1 := by omega
    have hstab := hb.stab r (activationOf q b r - 1) hr2 hrq (by omega) hwq
    have heq : b r (activationOf q b r - 1) = 1 := by
      rw [hstab]
      have hsucc : activationOf q b r - 1 + 1 = activationOf q b r := by omega
      rw [hsucc]
      exact hactive
    have hle := (activationOf_le_iff hb hbool hr2 hrq hw1 (by omega)).2 heq
    omega

lemma activationOf_isActivation {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTable n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1) :
    IsActivation q (activationOf q b) := by
  classical
  refine ⟨activationOf_one q b, ?_, ?_⟩
  · intro r hr1 hrq
    by_cases hr1eq : r = 1
    · subst r
      rw [activationOf_one]
      exact activationOf_ge_one q b 2
    · have hr2 : 2 ≤ r := by omega
      by_cases hnext : activationOf q b (r + 1) = q + 1
      · rw [hnext]
        exact activationOf_le_q_add_one q b r
      · have hspec' := activationOf_spec hb hbool (by omega : 2 ≤ r + 1) (by omega : r + 1 ≤ q)
        rcases hspec' with hinf' | ⟨hb1, hbq', hactive'⟩
        · exact absurd hinf' hnext
        · have hdeg := hb.deg (r + 1) (activationOf q b (r + 1))
            (by omega) (by omega) hb1 (by omega)
          have hbw : b r (activationOf q b (r + 1)) = 1 := by
            have hle1 := hb.le_one r (activationOf q b (r + 1)) hr2 (by omega)
              hb1 (by omega)
            have hge : (1 : ℝ) ≤ b r (activationOf q b (r + 1)) := by
              rw [← hactive']; exact hdeg
            linarith
          exact (activationOf_le_iff hb hbool hr2 (by omega) hb1 (by omega)).2 hbw
  · intro r hr2 hrq
    refine ⟨activationOf_le_q_add_one q b r, ?_⟩
    by_cases hinf : activationOf q b r = q + 1
    · exact Or.inl hinf
    · right
      have hspec := activationOf_spec hb hbool hr2 hrq
      rcases hspec with h | h
      · exact absurd h hinf
      · exact le_min (activationOf_le_self hb hbool hr2 hrq hinf) h.2.1


/-- Conversion of the canonical band sum to the compact closed form, over `ℚ`. -/
lemma canon_band_Q {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1)
      + (∑ r ∈ Finset.Icc 2 (q - 1),
          B n r * ((n : ℚ) * ((q - r - 1 : ℕ) : ℚ) - (q : ℚ)))
      = (n : ℚ) ^ 2 - H n (q - 1) := by
  have hsplitB : (∑ r ∈ Finset.Icc 2 (q - 1), B n r) =
      (∑ r ∈ Finset.Icc 2 (q - 2), B n r) + B n (q - 1) := by
    have h := Finset.sum_Icc_succ_top (a := 2) (b := q - 2)
      (by omega : 2 ≤ (q - 2) + 1) (fun r => B n r)
    have hqeq : q - 2 + 1 = q - 1 := by omega
    rw [hqeq] at h
    rw [h]
  have hsplitW : (∑ r ∈ Finset.Icc 2 (q - 1),
        B n r * ((q - r - 1 : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Icc 2 (q - 2),
        B n r * ((q - r - 1 : ℕ) : ℚ) := by
    have h := Finset.sum_Icc_succ_top (a := 2) (b := q - 2)
      (by omega : 2 ≤ (q - 2) + 1)
      (fun r => B n r * ((q - r - 1 : ℕ) : ℚ))
    have hqeq : q - 2 + 1 = q - 1 := by omega
    rw [hqeq] at h
    rw [h]
    have hzero : B n (q - 1) * ((q - (q - 1) - 1 : ℕ) : ℚ) = 0 := by
      have : q - (q - 1) - 1 = 0 := by omega
      rw [this]; simp
    rw [hzero, add_zero]
  -- the two `Icc 2 (q-2)` sums in terms of H and the weighted range identity
  have hS := H_sub_first_two (n := n) (q := q) hn hq
  have hW := weighted_range_eq (n := n) (q := q) hn hq
  -- remove r=0,1 from weighted_range_eq
  have hWsub : (∑ r ∈ Finset.Icc 2 (q - 2),
        B n r * ((q - r - 1 : ℕ) : ℚ)) =
      (∑ r ∈ Finset.range (q - 1), ((q - r - 1 : ℕ) : ℚ) * B n r) -
        (B n 0 * ((q - 1 : ℕ) : ℚ) + B n 1 * ((q - 2 : ℕ) : ℚ)) := by
    have hset : Finset.range (q - 1) =
        ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (q - 2) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (q - 2)) := by
      rw [Finset.disjoint_left]
      intro r hr hr2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [Finset.mem_Icc] at hr2
      omega
    have h01 : (∑ r ∈ ({0, 1} : Finset ℕ), ((q - r - 1 : ℕ) : ℚ) * B n r) =
        B n 0 * ((q - 1 : ℕ) : ℚ) + B n 1 * ((q - 2 : ℕ) : ℚ) := by
      have hqsub : q - 1 - 1 = q - 2 := by omega
      simp [Finset.sum_insert, hqsub, mul_comm]
    have hcomm : (∑ r ∈ Finset.Icc 2 (q - 2),
          B n r * ((q - r - 1 : ℕ) : ℚ)) =
        ∑ r ∈ Finset.Icc 2 (q - 2), ((q - r - 1 : ℕ) : ℚ) * B n r := by
      apply Finset.sum_congr rfl
      intro r hr; ring
    rw [hcomm]
    have hgoal : (∑ r ∈ Finset.range (q - 1), ((q - r - 1 : ℕ) : ℚ) * B n r) =
        (B n 0 * ((q - 1 : ℕ) : ℚ) + B n 1 * ((q - 2 : ℕ) : ℚ)) +
          ∑ r ∈ Finset.Icc 2 (q - 2), ((q - r - 1 : ℕ) : ℚ) * B n r := by
      rw [hset, Finset.sum_union hdisj, h01]
    rw [hgoal]; ring
  have hB0 := B_zero (n := n) hn
  have hB1 := B_one (n := n) hn
  have hB01 := B_zero_add_one (n := n) hn
  have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
  have hq2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  -- q B_{q-1} = q/(q-1) (n-1) H_{q-2}
  have hqB : ((q : ℚ) - 1) * B n (q - 1) = ((n : ℚ) - 1) * H n (q - 2) := by
    have h := succ_mul_B (n := n) (N := q - 2) hn
    have hqsub : q - 2 + 1 = q - 1 := by omega
    rw [hqsub] at h
    have h1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := hq1
    have h2 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [h1, h2] at h
    exact h
  have hHdef : H n (q - 1) = H n (q - 2) + B n (q - 1) := by
    have h1 : (q - 2) + 1 = q - 1 := by omega
    calc H n (q - 1) = ∑ r ∈ Finset.range ((q - 1) + 1), B n r := rfl
      _ = (∑ r ∈ Finset.range (q - 1), B n r) + B n (q - 1) :=
            Finset.sum_range_succ _ _
      _ = H n (q - 2) + B n (q - 1) := by
            unfold H
            rw [← h1]
  -- assemble
  rw [Finset.sum_congr rfl (fun r _ => by
    rw [show B n r * ((n : ℚ) * ((q - r - 1 : ℕ) : ℚ) - (q : ℚ)) =
        (n : ℚ) * (B n r * ((q - r - 1 : ℕ) : ℚ)) - (q : ℚ) * B n r by ring])]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplitW, hsplitB, ← hS, hWsub, hW, hB0, hB1, hq1, hq2, hHdef]
  have hq1pos : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hq1ne : (q : ℚ) - 1 ≠ 0 := ne_of_gt hq1pos
  field_simp [hq1ne]
  -- now polynomial identity using hqB
  nlinarith [hqB]


lemma inner_sum_canon {q r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q - 1) :
    (∑ w ∈ Finset.Icc 1 (q - r), canonTable q r w) =
      ((q - r - 1 : ℕ) : ℝ) := by
  have hfun : ∀ w ∈ Finset.Icc 1 (q - r), canonTable q r w = (if 2 ≤ w then (1 : ℝ) else 0) := by
    intro w _
    unfold canonTable
    by_cases h2 : 2 ≤ w
    · rw [if_pos ⟨hrq, h2⟩, if_pos h2]
    · rw [if_neg (by tauto), if_neg h2]
  rw [Finset.sum_congr rfl hfun]
  have h := sum_Icc_indicator_le 2 (q - r) (by norm_num : 1 ≤ 2)
  have h' : (∑ w ∈ Finset.Icc 1 (q - r), (if 2 ≤ w then (1 : ℝ) else 0)) =
      if 2 ≤ q - r then (((q - r) + 1 - 2 : ℕ) : ℝ) else 0 := by
    simpa using h
  rw [h']
  split_ifs with h2
  · have harg : (q - r) + 1 - 2 = q - r - 1 := by omega
    rw [harg]
  · have hle : q - r ≤ 1 := by omega
    have hge : 1 ≤ q - r := by omega
    have heq : q - r = 1 := by omega
    rw [heq]; norm_num

/-- Value of the canonical table is the compact `PhiSimple` expression. -/
lemma tableValue_canon {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    tableValue n q (canonTable q) = PhiSimple n q := by
  unfold tableValue PhiSimple
  have hsplit : Finset.Icc 2 q = Finset.Icc 2 (q - 1) ∪ {q} := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (q - 1)) ({q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Icc] at h1
    simp only [Finset.mem_singleton] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  have hqterm : -(q : ℝ) * BR n q * canonTable q q (q - q + 1)
      + (n : ℝ) * BR n q * ∑ w ∈ Finset.Icc 1 (q - q), canonTable q q w = 0 := by
    have hempty : Finset.Icc 1 (q - q) = (∅ : Finset ℕ) := by
      ext w; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty]
    simp [canonTable]
  rw [hqterm, add_zero]
  have hsum : (∑ r ∈ Finset.Icc 2 (q - 1),
        (-(q : ℝ) * BR n r * canonTable q r (q - r + 1)
          + (n : ℝ) * BR n r *
            ∑ w ∈ Finset.Icc 1 (q - r), canonTable q r w)) =
      ∑ r ∈ Finset.Icc 2 (q - 1),
        BR n r * ((n : ℝ) * ((q - r - 1 : ℕ) : ℝ) - (q : ℝ)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [inner_sum_canon hr.1 hr.2]
    have htop : canonTable q r (q - r + 1) = 1 := by
      unfold canonTable
      rw [if_pos]
      constructor
      · omega
      · omega
    rw [htop]
    ring
  rw [hsum]
  -- cast the rational identity `canon_band_Q`
  have hQ := canon_band_Q (n := n) (q := q) hn hq
  have hQr := congrArg (fun x : ℚ => (x : ℝ)) hQ
  push_cast at hQr
  -- rewrite BR sums as casts of B
  have hsumB : (∑ r ∈ Finset.Icc 2 (q - 1),
        BR n r * ((n : ℝ) * ((q - r - 1 : ℕ) : ℝ) - (q : ℝ))) =
      ∑ r ∈ Finset.Icc 2 (q - 1),
        ((B n r : ℚ) : ℝ) * ((n : ℝ) * ((q - r - 1 : ℕ) : ℝ) - (q : ℝ)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [B_rat_eq_BR]
  have hHcast : ((H n (q - 1) : ℚ) : ℝ) = ((n + q - 2).choose (q - 1) : ℝ) := by
    rw [H_eq hn (q - 1)]
    have harg : n + (q - 1) - 1 = n + q - 2 := by omega
    rw [harg]
    simp
  rw [hsumB]
  linarith


/-- The degree-`r` contribution to the band objective. -/
noncomputable def rowVal (n q : ℕ) (lam : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  -(q : ℝ) * BR n r * lam r (q - r + 1)
    + (n : ℝ) * BR n r * ∑ w ∈ Finset.Icc 1 (q - r), lam r w

lemma tableValue_eq_sum_rowVal (n q : ℕ) (lam : ℕ → ℕ → ℝ) :
    tableValue n q lam =
      (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1)
        + ∑ r ∈ Finset.Icc 2 q, rowVal n q lam r := rfl

lemma row_canon {n q r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q - 1) :
    rowVal n q (canonTable q) r =
      BR n r * ((n : ℝ) * ((q - r - 1 : ℕ) : ℝ) - (q : ℝ)) := by
  unfold rowVal
  rw [inner_sum_canon hr2 hrq]
  have htop : canonTable q r (q - r + 1) = 1 := by
    unfold canonTable
    rw [if_pos]
    constructor <;> omega
  rw [htop]
  ring

lemma delta_eq_real {n q r ax : ℕ} (hq : 2 ≤ q) :
    ((delta n q r ax : ℚ) : ℝ) =
      if ax = 1 then (n : ℝ) * BR n r
      else if ax = 2 then 0
      else if ax = q + 1 then
        ((q : ℝ) - (n : ℝ) * ((q - r - 1 : ℕ) : ℝ)) * BR n r
      else -((n : ℝ) * ((ax - 2 : ℕ) : ℝ)) * BR n r := by
  have hq1 : q + 1 ≠ 1 := by omega
  have hq2 : q + 1 ≠ 2 := by omega
  have hq0 : q ≠ 0 := by omega
  unfold delta
  by_cases h1 : ax = 1
  · simp [h1, B_rat_eq_BR]
  · by_cases h2 : ax = 2
    · simp [h1, h2]
    · by_cases h3 : ax = q + 1
      · simp [h1, h2, h3, hq1, hq2, hq0, B_rat_eq_BR]
      · simp [h1, h2, h3, hq0, B_rat_eq_BR]

lemma row_act_canon_diff {n q r : ℕ} {a : ℕ → ℕ}
    (hn2 : 2 ≤ n) (hq : 4 ≤ q) (hr2 : 2 ≤ r) (hrq : r ≤ q - 1)
    (ha1 : 1 ≤ a r) (haq : a r ≤ q + 1)
    (hbound : a r = q + 1 ∨ a r ≤ min r (q - r + 1)) :
    rowVal n q (actTable a) r - rowVal n q (canonTable q) r =
      ((delta n q r (a r) : ℚ) : ℝ) := by
  unfold rowVal
  have hcanonTop : canonTable q r (q - r + 1) = 1 := by
    unfold canonTable
    rw [if_pos]
    constructor <;> omega
  have hcanonSum := inner_sum_canon hr2 hrq
  rw [hcanonTop, hcanonSum]
  have hactsum : (∑ w ∈ Finset.Icc 1 (q - r), actTable a r w) =
      if a r ≤ q - r then (((q - r) + 1 - a r : ℕ) : ℝ) else 0 := by
    have h := sum_Icc_indicator_le (a r) (q - r) ha1
    have hfun : (∑ w ∈ Finset.Icc 1 (q - r), actTable a r w) =
        ∑ w ∈ Finset.Icc 1 (q - r), (if a r ≤ w then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      rfl
    rw [hfun, h]
  rw [hactsum]
  change -(q : ℝ) * BR n r * (if a r ≤ q - r + 1 then (1 : ℝ) else 0)
      + (n : ℝ) * BR n r *
          (if a r ≤ q - r then (((q - r) + 1 - a r : ℕ) : ℝ) else 0)
      - (-(q : ℝ) * BR n r * 1
        + (n : ℝ) * BR n r * ((q - r - 1 : ℕ) : ℝ)) =
    ((delta n q r (a r) : ℚ) : ℝ)
  by_cases hinf : a r = q + 1
  · have hnotle : ¬ (a r ≤ q - r + 1) := by omega
    have hnotle2 : ¬ (a r ≤ q - r) := by omega
    rw [if_neg hnotle, if_neg hnotle2, hinf, delta_eq_real (by omega)]
    have hq1 : ¬ (q + 1 = 1) := by omega
    have hq2 : ¬ (q + 1 = 2) := by omega
    have hq0 : q ≠ 0 := by omega
    simp [hq1, hq2, hq0]
    ring
  · have hle_top : a r ≤ q - r + 1 := by
      rcases hbound with h | h
      · exact absurd h hinf
      · exact le_trans h (min_le_right _ _)
    rw [if_pos hle_top, delta_eq_real (by omega)]
    by_cases hle : a r ≤ q - r
    · rw [if_pos hle]
      by_cases h1 : a r = 1
      · rw [h1]
        simp
        have hqr : q - r = (q - r - 1) + 1 := by omega
        rw [hqr]
        push_cast
        ring
      · by_cases h2 : a r = 2
        · rw [h2]
          simp
        · have h3 : 3 ≤ a r := by omega
          simp only [h1, h2, hinf, if_false]
          have hsub : ((a r - 2 : ℕ) : ℝ) = (a r : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ a r)]; norm_num
          rw [hsub]
          have hrel : q - r - 1 = (1 + (q - r) - a r) + (a r - 2) := by omega
          have hrelR : ((q - r - 1 : ℕ) : ℝ) =
              ((1 + (q - r) - a r : ℕ) : ℝ) + ((a r : ℝ) - 2) := by
            rw [hrel]; push_cast
            rw [Nat.cast_sub (by omega : 2 ≤ a r)]
            norm_num
          rw [hrelR]
          ring
    · rw [if_neg hle]
      have haxeq : a r = q - r + 1 := by omega
      by_cases h2 : a r = 2
      · rw [h2] at haxeq ⊢
        have hqr : q - r - 1 = 0 := by omega
        simp [hqr]
      · simp only [show ¬ (a r = 1) by omega, h2, hinf, if_false]
        have hsub : ((a r - 2 : ℕ) : ℝ) = (a r : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega : 2 ≤ a r)]; norm_num
        rw [hsub, haxeq]
        have hqrcast : ((q - r - 1 : ℕ) : ℝ) = ((q - r + 1 : ℕ) : ℝ) - 2 := by
          have h : q - r + 1 = (q - r - 1) + 2 := by omega
          rw [h]; push_cast; ring
        rw [hqrcast]
        ring


lemma row_canon_q (n q : ℕ) : rowVal n q (canonTable q) q = 0 := by
  unfold rowVal
  have hempty : Finset.Icc 1 (q - q) = (∅ : Finset ℕ) := by
    ext w; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty]
  have hzero : canonTable q q (q - q + 1) = 0 := by
    unfold canonTable
    have hnot : ¬ (q ≤ q - 1 ∧ 2 ≤ q - q + 1) := by omega
    rw [if_neg hnot]
  rw [hzero]
  simp

lemma row_act_q {n q : ℕ} {a : ℕ → ℕ} (hq : 4 ≤ q) (ha : IsActivation q a) :
    rowVal n q (actTable a) q =
      if a q = 1 then -(q : ℝ) * BR n q else 0 := by
  unfold rowVal
  have hempty : Finset.Icc 1 (q - q) = (∅ : Finset ℕ) := by
    ext w; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.sum_empty, mul_zero, add_zero]
  have harg : q - q + 1 = 1 := by omega
  rw [harg]
  have haq1 : 1 ≤ a q := activation_ge_one (q := q) (a := a) ha (by omega) (le_refl q)
  have hbound := ha.hbound q (by omega) (le_refl q)
  have hmin : min q (q - q + 1) = 1 := by omega
  have hval : a q = 1 ∨ a q = q + 1 := by
    rcases hbound.2 with h | h
    · exact Or.inr h
    · rw [hmin] at h
      exact Or.inl (by omega)
  rcases hval with h1 | hinf
  · rw [h1]
    simp
    have htop : actTable a q 1 = 1 := by
      unfold actTable; rw [if_pos]; omega
    rw [htop]
    ring
  · rw [hinf]
    have hne : q + 1 ≠ 1 := by omega
    rw [if_neg hne]
    have htop : actTable a q 1 = 0 := by
      unfold actTable
      rw [if_neg]
      omega
    rw [htop]
    ring

/-- **Identification of the Boolean activation table with `gap`:** -/
lemma tableValue_actTable {n q : ℕ} {a : ℕ → ℕ}
    (hn : 2 ≤ n) (hq : 4 ≤ q) (ha : IsActivation q a) :
    tableValue n q (actTable a) =
      PhiSimple n q + ((gap n q a : ℚ) : ℝ) := by
  have hsplit : Finset.Icc 2 q = Finset.Icc 2 (q - 1) ∪ {q} := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (q - 1)) ({q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Icc] at h1
    simp only [Finset.mem_singleton] at h2
    omega
  have hdiff : tableValue n q (actTable a) - tableValue n q (canonTable q) =
      ((gap n q a : ℚ) : ℝ) := by
    rw [tableValue_eq_sum_rowVal, tableValue_eq_sum_rowVal]
    have hbase : (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) -
        (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) = 0 := by ring
    have hsumsplit1 : (∑ r ∈ Finset.Icc 2 q, rowVal n q (actTable a) r) =
        (∑ r ∈ Finset.Icc 2 (q - 1), rowVal n q (actTable a) r) +
          rowVal n q (actTable a) q := by
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    have hsumsplit2 : (∑ r ∈ Finset.Icc 2 q, rowVal n q (canonTable q) r) =
        (∑ r ∈ Finset.Icc 2 (q - 1), rowVal n q (canonTable q) r) +
          rowVal n q (canonTable q) q := by
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    rw [hsumsplit1, hsumsplit2, row_canon_q, row_act_q hq ha]
    have hrowdiff : ∀ r ∈ Finset.Icc 2 (q - 1),
        rowVal n q (actTable a) r - rowVal n q (canonTable q) r =
          ((delta n q r (a r) : ℚ) : ℝ) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have ha1 := activation_ge_one (q := q) (a := a) ha (by omega : 1 ≤ r) (by omega)
      have haq := activation_le_q_add_one (q := q) (a := a) ha (by omega : 2 ≤ r) (by omega)
      have hbound := ha.hbound r hr.1 (by omega)
      exact row_act_canon_diff hn hq hr.1 hr.2 ha1 haq hbound.2
    have hsumdiff : (∑ r ∈ Finset.Icc 2 (q - 1), rowVal n q (actTable a) r) -
        (∑ r ∈ Finset.Icc 2 (q - 1), rowVal n q (canonTable q) r) =
        ∑ r ∈ Finset.Icc 2 (q - 1), ((delta n q r (a r) : ℚ) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      exact hrowdiff r hr
    unfold gap
    rw [Rat.cast_add]
    simp only [Rat.cast_sum]
    by_cases hq1 : a q = 1
    · simp only [hq1, if_true]
      push_cast
      rw [B_rat_eq_BR]
      linarith [hbase, hsumdiff]
    · simp only [hq1, if_false]
      norm_num
      linarith [hbase, hsumdiff]
  have hcanon := tableValue_canon (n := n) (q := q) hn hq
  linarith


lemma integral_indicator_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ θ in (0:ℝ)..1, (if θ ≤ a then (1 : ℝ) else 0)) = a := by
  have hfun : (fun θ : ℝ => if θ ≤ a then (1 : ℝ) else 0)
      = Set.indicator {x : ℝ | x ≤ a} (fun _ => (1 : ℝ)) := by
    ext x; simp [Set.indicator]
  rw [hfun]
  rw [intervalIntegral.integral_indicator (f := fun _ : ℝ => (1 : ℝ)) (μ := volume)
    (a₁ := 0) (a₂ := a) (a₃ := 1) ⟨ha0, ha1⟩]
  rw [intervalIntegral.integral_const]
  simp

lemma intervalIntegrable_indicator_le (a : ℝ) :
    IntervalIntegrable (fun θ : ℝ => if θ ≤ a then (1 : ℝ) else 0) volume 0 1 := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc (0 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_uIoc]
    simp
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.uIoc (0 : ℝ) 1) volume :=
    integrableOn_const hfin
  have h := hconst.indicator (measurableSet_Iic (a := a))
  convert h using 1
  ext x
  simp [Set.indicator]

lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    (∫ θ in (0:ℝ)..1, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in (0:ℝ)..1, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa := hf a (by simp)
      have hfs : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1 :=
        fun i hi => hf i (by simp [hi])
      have hsum : IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) volume 0 1 := by
        have h0 := IntervalIntegrable.sum s hfs
        convert h0 using 1
        ext θ
        simp [Finset.sum_apply]
      have hfun : (fun θ : ℝ => ∑ i ∈ insert a s, f i θ)
          = fun θ : ℝ => f a θ + ∑ i ∈ s, f i θ := by
        ext θ
        rw [Finset.sum_insert ha]
      rw [hfun, intervalIntegral.integral_add hfa hsum, ih hfs, Finset.sum_insert ha]

lemma integral_boolTable {n q : ℕ} {lam : ℕ → ℕ → ℝ} (hlam : IsBandTable n q lam)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) (hw1 : 1 ≤ w) (hwq : w ≤ q - r + 1) :
    (∫ θ in (0:ℝ)..1, boolTable lam θ r w) = lam r w := by
  have hfun : (fun θ : ℝ => boolTable lam θ r w) =
      fun θ : ℝ => if θ ≤ lam r w then (1 : ℝ) else 0 := rfl
  rw [hfun]
  exact integral_indicator_le (lam r w) (hlam.nonneg r w hr2 hrq hw1 hwq)
    (hlam.le_one r w hr2 hrq hw1 hwq)

lemma intervalIntegrable_boolTable (lam : ℕ → ℕ → ℝ) (r w : ℕ) :
    IntervalIntegrable (fun θ : ℝ => boolTable lam θ r w) volume 0 1 := by
  have hfun : (fun θ : ℝ => boolTable lam θ r w) =
      fun θ : ℝ => if θ ≤ lam r w then (1 : ℝ) else 0 := rfl
  rw [hfun]
  exact intervalIntegrable_indicator_le (lam r w)

lemma intervalIntegrable_rowVal_boolTable (n q : ℕ) (lam : ℕ → ℕ → ℝ) (r : ℕ) :
    IntervalIntegrable (fun θ : ℝ => rowVal n q (boolTable lam θ) r) volume 0 1 := by
  unfold rowVal
  have hsum : IntervalIntegrable (fun θ : ℝ =>
      ∑ w ∈ Finset.Icc 1 (q - r), boolTable lam θ r w) volume 0 1 := by
    have h0 := IntervalIntegrable.sum (Finset.Icc 1 (q - r))
      (fun w _ => intervalIntegrable_boolTable lam r w)
    convert h0 using 1
    ext θ
    simp [Finset.sum_apply]
  exact IntervalIntegrable.add
    (IntervalIntegrable.const_mul (intervalIntegrable_boolTable lam r (q - r + 1)) _)
    (IntervalIntegrable.const_mul hsum _)

lemma integral_rowVal_boolTable {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTable n q lam) {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    (∫ θ in (0:ℝ)..1, rowVal n q (boolTable lam θ) r) = rowVal n q lam r := by
  unfold rowVal
  have htop : IntervalIntegrable (fun θ : ℝ => boolTable lam θ r (q - r + 1)) volume 0 1 :=
    intervalIntegrable_boolTable lam r (q - r + 1)
  have hsum : IntervalIntegrable (fun θ : ℝ =>
      ∑ w ∈ Finset.Icc 1 (q - r), boolTable lam θ r w) volume 0 1 := by
    have h0 := IntervalIntegrable.sum (Finset.Icc 1 (q - r))
      (fun w _ => intervalIntegrable_boolTable lam r w)
    convert h0 using 1
    ext θ
    simp [Finset.sum_apply]
  have h1 : IntervalIntegrable (fun θ : ℝ =>
      -(q : ℝ) * BR n r * boolTable lam θ r (q - r + 1)) volume 0 1 :=
    IntervalIntegrable.const_mul htop _
  have h2 : IntervalIntegrable (fun θ : ℝ =>
      (n : ℝ) * BR n r *
        ∑ w ∈ Finset.Icc 1 (q - r), boolTable lam θ r w) volume 0 1 :=
    IntervalIntegrable.const_mul hsum _
  rw [intervalIntegral.integral_add h1 h2]
  rw [intervalIntegral.integral_const_mul,
    integral_boolTable hlam hr2 hrq (by omega) (by omega)]
  rw [intervalIntegral.integral_const_mul,
    integral_finset_sum_real _ _ (fun w hw => intervalIntegrable_boolTable lam r w)]
  have hsumval : (∑ w ∈ Finset.Icc 1 (q - r),
        ∫ θ in (0:ℝ)..1, boolTable lam θ r w) =
      ∑ w ∈ Finset.Icc 1 (q - r), lam r w := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.mem_Icc] at hw
    exact integral_boolTable hlam hr2 hrq hw.1 (by omega)
  rw [hsumval]

lemma integral_tableValue_boolTable {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTable n q lam) :
    (∫ θ in (0:ℝ)..1, tableValue n q (boolTable lam θ)) = tableValue n q lam := by
  simp_rw [tableValue_eq_sum_rowVal]
  have hsum : IntervalIntegrable (fun θ : ℝ =>
      ∑ r ∈ Finset.Icc 2 q, rowVal n q (boolTable lam θ) r) volume 0 1 := by
    have h0 := IntervalIntegrable.sum (Finset.Icc 2 q)
      (fun r _ => intervalIntegrable_rowVal_boolTable n q lam r)
    convert h0 using 1
    ext θ
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  rw [integral_finset_sum_real _ _ (fun r _ => intervalIntegrable_rowVal_boolTable n q lam r)]
  have hsumval : (∑ r ∈ Finset.Icc 2 q,
        ∫ θ in (0:ℝ)..1, rowVal n q (boolTable lam θ) r) =
      ∑ r ∈ Finset.Icc 2 q, rowVal n q lam r := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact integral_rowVal_boolTable hlam hr.1 hr.2
  rw [hsumval]


lemma tableValue_boolTable_eq_actTable {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTable n q lam) (θ : ℝ) :
    tableValue n q (boolTable lam θ) =
      tableValue n q (actTable (activationOf q (boolTable lam θ))) := by
  obtain ⟨hbt, hbool⟩ := isBandTable_boolTable hlam θ
  have hpt : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 →
      boolTable lam θ r w = actTable (activationOf q (boolTable lam θ)) r w := by
    intro r w hr2 hrq hw1 hwq
    have hiff := activationOf_le_iff hbt hbool hr2 hrq hw1 hwq
    unfold actTable
    by_cases h : activationOf q (boolTable lam θ) r ≤ w
    · rw [if_pos h, hiff.mp h]
    · rw [if_neg h]
      rcases hbool r w with h0 | h1
      · exact h0
      · exact absurd (hiff.mpr h1) h
  unfold tableValue
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  congr 1
  · congr 1
    exact hpt r (q - r + 1) hr.1 hr.2 (by omega) (by omega)
  · congr 1
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.mem_Icc] at hw
    exact hpt r w hr.1 hr.2 hw.1 (by omega)

lemma intervalIntegrable_tableValue_boolTable (n q : ℕ) (lam : ℕ → ℕ → ℝ) :
    IntervalIntegrable (fun θ : ℝ => tableValue n q (boolTable lam θ)) volume 0 1 := by
  simp_rw [tableValue_eq_sum_rowVal]
  have hsum : IntervalIntegrable (fun θ : ℝ =>
      ∑ r ∈ Finset.Icc 2 q, rowVal n q (boolTable lam θ) r) volume 0 1 := by
    have h0 := IntervalIntegrable.sum (Finset.Icc 2 q)
      (fun r _ => intervalIntegrable_rowVal_boolTable n q lam r)
    convert h0 using 1
    ext θ
    simp [Finset.sum_apply]
  convert IntervalIntegrable.add intervalIntegrable_const hsum using 1

lemma tableValue_boolTable_ge_phi {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q)
    {lam : ℕ → ℕ → ℝ} (hlam : IsBandTable n q lam) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    PhiSimple n q ≤ tableValue n q (boolTable lam θ) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hbt, hbool⟩ := isBandTable_boolTable hlam θ
  let a := activationOf q (boolTable lam θ)
  have ha : IsActivation q a := activationOf_isActivation hbt hbool
  rw [tableValue_boolTable_eq_actTable hlam θ]
  rw [tableValue_actTable hn2 hq ha]
  have hg : 0 ≤ ((gap n q a : ℚ) : ℝ) := by
    have := gap_nonneg hnq hq ha
    exact_mod_cast this
  linarith

/-- **Theorem A (real-table large-`n` band envelope)** for normalized band
tables satisfying the inequalities of `results/key-lemma.md`. -/
theorem real_table_envelope {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q)
    {lam : ℕ → ℕ → ℝ} (hlam : IsBandTable n q lam) :
    PhiSimple n q ≤ tableValue n q lam := by
  have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      PhiSimple n q ≤ tableValue n q (boolTable lam θ) := by
    intro θ hθ
    rw [Set.mem_Icc] at hθ
    exact tableValue_boolTable_ge_phi hnq hq hlam hθ.1 hθ.2
  have hInt := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := fun _ : ℝ => PhiSimple n q)
    (g := fun θ : ℝ => tableValue n q (boolTable lam θ))
    (by norm_num) intervalIntegrable_const (intervalIntegrable_tableValue_boolTable n q lam)
    hpoint
  rw [intervalIntegral.integral_const] at hInt
  simp only [sub_zero, one_smul] at hInt
  rw [integral_tableValue_boolTable hlam] at hInt
  exact hInt


lemma BR_pos {n r : ℕ} (hn : 2 ≤ n) : 0 < BR n r := by
  unfold BR
  exact_mod_cast Nat.choose_pos (by omega : r ≤ n + r - 2)

lemma phiR_eq_phiInt (n q : ℕ) :
    PhiR n q = ((NumericalSemigroup.FinalConditional.Phi q n : ℤ) : ℝ) := by
  unfold PhiR NumericalSemigroup.FinalConditional.Phi
  push_cast
  rfl

lemma bandT_eq_bandH_top (S : NS) {r : ℕ} (hrq : r ≤ S.q) :
    bandT S r = bandH S r (S.q - r + 1) := by
  unfold bandT bandH
  have h : r + (S.q - r + 1) - 1 = S.q := by omega
  rw [h, min_self]

/-- The normalized band table `λ_{r,w} = h_r^{(w)}/B_r`. -/
noncomputable def bandLam (S : NS) (r w : ℕ) : ℝ :=
  (bandH S r w : ℝ) / BR S.Pleft.card r

lemma tableValue_bandLam (S : NS) (hq : 4 ≤ S.q) (hnq : S.q ≤ S.Pleft.card)
    (hconc : S.Pleft = firstLevelPrims S) :
    tableValue S.Pleft.card S.q (bandLam S) =
      ((S.W0 - (S.rho : ℤ) : ℤ) : ℝ) := by
  have hn2 : 2 ≤ S.Pleft.card := by omega
  have hq2 : 2 ≤ S.q := by omega
  have hBRne : ∀ r : ℕ, BR S.Pleft.card r ≠ 0 := fun r => ne_of_gt (BR_pos hn2)
  have hband := congrArg (fun x : ℤ => (x : ℝ))
    (NumericalSemigroup.BandIdentity.concentrated_W0_sub_rho_band S hq2 hconc)
  push_cast at hband
  unfold tableValue
  have hterm : ∀ r ∈ Finset.Icc 2 S.q,
      -(S.q : ℝ) * BR S.Pleft.card r * bandLam S r (S.q - r + 1)
        + (S.Pleft.card : ℝ) * BR S.Pleft.card r *
          (∑ w ∈ Finset.Icc 1 (S.q - r), bandLam S r w)
      = -(S.q : ℝ) * (bandT S r : ℝ)
        + (S.Pleft.card : ℝ) *
          (∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℝ)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrq : r ≤ S.q := hr.2
    have htop := bandT_eq_bandH_top S hrq
    unfold bandLam
    rw [← htop]
    have h1 : BR S.Pleft.card r *
        ((bandT S r : ℝ) / BR S.Pleft.card r) = (bandT S r : ℝ) := by
      field_simp [hBRne r]
    have h2 : BR S.Pleft.card r *
        (∑ w ∈ Finset.Icc 1 (S.q - r),
          (bandH S r w : ℝ) / BR S.Pleft.card r) =
        ∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      field_simp [hBRne r]
    calc -(S.q : ℝ) * BR S.Pleft.card r *
            ((bandT S r : ℝ) / BR S.Pleft.card r)
          + (S.Pleft.card : ℝ) * BR S.Pleft.card r *
            (∑ w ∈ Finset.Icc 1 (S.q - r),
              (bandH S r w : ℝ) / BR S.Pleft.card r)
        = -(S.q : ℝ) * (BR S.Pleft.card r *
              ((bandT S r : ℝ) / BR S.Pleft.card r))
          + (S.Pleft.card : ℝ) * (BR S.Pleft.card r *
              (∑ w ∈ Finset.Icc 1 (S.q - r),
                (bandH S r w : ℝ) / BR S.Pleft.card r)) := by ring
      _ = -(S.q : ℝ) * (bandT S r : ℝ)
          + (S.Pleft.card : ℝ) *
            (∑ w ∈ Finset.Icc 1 (S.q - r), (bandH S r w : ℝ)) := by
            rw [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  push_cast
  linarith [hband]

/-- **Concentrated semigroup form of Theorem A**: for a concentrated
numerical semigroup of depth `q >= 4` and `n = |P ∩ L| >= q`, the normalized
band table satisfies the band inequalities (as an explicit hypothesis
`hband`), and hence `W0 - rho >= Phi_q(n)` in `ℝ`. -/
theorem concentrated_W0_sub_rho_ge_phiReal (S : NS) (hq : 4 ≤ S.q)
    (hnq : S.q ≤ S.Pleft.card) (hconc : S.Pleft = firstLevelPrims S)
    (hband : IsBandTable S.Pleft.card S.q (bandLam S)) :
    ((NumericalSemigroup.FinalConditional.Phi S.q S.Pleft.card : ℤ) : ℝ) ≤
      ((S.W0 - (S.rho : ℤ) : ℤ) : ℝ) := by
  have hn2 : 2 ≤ S.Pleft.card := by omega
  have hq2 : 2 ≤ S.q := by omega
  have hreal := real_table_envelope hnq hq hband
  rw [tableValue_bandLam S hq hnq hconc] at hreal
  rw [← phiR_eq_phiInt]
  rw [← phiSimple_eq_phiR S.Pleft.card S.q hn2 hq]
  exact hreal

/-- **Concentrated semigroup form of Theorem A in integer form**:
`W0(S) - rho(S) >= Phi_q(n)` for concentrated `S` with `n >= q`, under the
normalized band inequalities for its band table. -/
theorem concentrated_W0_sub_rho_ge_phi (S : NS) (hq : 4 ≤ S.q)
    (hnq : S.q ≤ S.Pleft.card) (hconc : S.Pleft = firstLevelPrims S)
    (hband : IsBandTable S.Pleft.card S.q (bandLam S)) :
    NumericalSemigroup.FinalConditional.Phi S.q S.Pleft.card ≤ S.W0 - (S.rho : ℤ) := by
  have hreal := concentrated_W0_sub_rho_ge_phiReal S hq hnq hconc hband
  exact_mod_cast hreal

#print axioms real_table_envelope
#print axioms tableValue_actTable
#print axioms tableValue_bandLam
#print axioms concentrated_W0_sub_rho_ge_phi

end RealEnvelope
