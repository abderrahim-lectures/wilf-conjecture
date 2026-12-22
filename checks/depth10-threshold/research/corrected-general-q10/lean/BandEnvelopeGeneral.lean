import NumericalSemigroup.RealEnvelope
open scoped BigOperators
open Finset

namespace BandEnvelopeGeneral
open EnvelopeBoolean RealEnvelope MeasureTheory

lemma sum_range_coeff_Q (n q k : ℕ) (hn : 2 ≤ n) :
    (∑ r ∈ Finset.range (k + 1),
        B n r * ((n : ℚ) * (((k - r : ℕ) : ℚ)) - (q : ℚ)))
      = ((k : ℚ) - (q : ℚ)) * H n k := by
  have hsplit : (∑ r ∈ Finset.range (k + 1),
        B n r * ((n : ℚ) * (((k - r : ℕ) : ℚ)) - (q : ℚ)))
      = (n : ℚ) * (∑ r ∈ Finset.range (k + 1),
          (((k - r : ℕ) : ℚ)) * B n r)
        - (q : ℚ) * (∑ r ∈ Finset.range (k + 1), B n r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hsplit, sum_range_weighted hn k, sum_B_range hn k]
  have hH : H n k = ((n + k - 1).choose k : ℚ) := H_eq hn k
  rw [hH]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

lemma sum_Icc_identity_Q (n q k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkq : k ≤ q) :
    (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1)
      + (∑ r ∈ Finset.Icc 2 k,
          B n r * ((n : ℚ) * (((k - r : ℕ) : ℚ)) - (q : ℚ)))
    = ((q - k : ℕ) : ℚ) * ((n : ℚ)^2 - ((n + k - 1).choose k : ℚ)) := by
  have hrange : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 k) := by simp
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
  have hsum := sum_range_coeff_Q n q k hn
  rw [hrange, Finset.sum_insert h0not, Finset.sum_insert h1not] at hsum
  have hB0 : B n 0 = 1 := by
    simpa using B_zero hn
  have hB1 : B n 1 = (n : ℚ) - 1 := by
    simpa using B_one hn
  rw [hB0, hB1] at hsum
  have hH : H n k = ((n + k - 1).choose k : ℚ) := H_eq hn k
  rw [hH] at hsum
  have hkm : ((q - k : ℕ) : ℚ) = (q : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub hkq]
  rw [hkm]
  have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]; norm_num
  have hk0 : ((k - 0 : ℕ) : ℚ) = (k : ℚ) := by simp
  have hsumI : (∑ r ∈ Finset.Icc 2 k,
      B n r * ((n : ℚ) * (((k - r : ℕ) : ℚ)) - (q : ℚ)))
      = ((k : ℚ) - (q : ℚ)) * ((n + k - 1).choose k : ℚ)
        - ((n : ℚ) * (k : ℚ) - (q : ℚ))
        - ((n : ℚ) - 1) * ((n : ℚ) * ((k : ℚ) - 1) - (q : ℚ)) := by
    rw [hk0, hk1] at hsum
    linarith
  rw [hsumI]
  ring

/-- General normalized band-table constraints (no stabilization). -/
structure IsBandTableGen (n q : ℕ) (lam : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 → 0 ≤ lam r w
  le_one : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 → lam r w ≤ 1
  deg : ∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ q - r + 1 →
    lam r w ≤ lam (r - 1) w
  wmono : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ q - r + 1 →
    lam r w ≤ lam r (w + 1)

/-- Number of 1's in row `r` of a Boolean band table. -/
noncomputable def rowOnes (q : ℕ) (b : ℕ → ℕ → ℝ) (r : ℕ) : ℕ :=
  ((Finset.Icc 1 (q - r + 1)).filter (fun w => b r w = 1)).card

lemma rowOnes_eq_sum {q : ℕ} {b : ℕ → ℕ → ℝ}
    (hbool : ∀ r w, b r w = 0 ∨ b r w = 1) (r : ℕ) :
    (∑ w ∈ Finset.Icc 1 (q - r + 1), b r w) = (rowOnes q b r : ℝ) := by
  unfold rowOnes
  have hfun : ∀ w ∈ Finset.Icc 1 (q - r + 1),
      b r w = (if b r w = 1 then (1 : ℝ) else 0) := by
    intro w hw
    rcases hbool r w with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [Finset.sum_congr rfl hfun]
  rw [Finset.sum_boole]

lemma wmono_le {n q : ℕ} {b : ℕ → ℕ → ℝ} (hb : IsBandTableGen n q b)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) {w v : ℕ} (hw : 1 ≤ w) (hwv : w ≤ v)
    (hv : v ≤ q - r + 1) : b r w ≤ b r v := by
  induction v, hwv using Nat.le_induction with
  | base => exact le_refl _
  | succ v hwv ih =>
      have hv1 : 1 ≤ v := by omega
      have hstep := hb.wmono r v hr2 hrq hv1 (by omega)
      exact le_trans (ih (by omega)) hstep

lemma top_eq_one_of_rowOnes_pos {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTableGen n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) (hpos : 0 < rowOnes q b r) :
    b r (q - r + 1) = 1 := by
  unfold rowOnes at hpos
  have hne : ((Finset.Icc 1 (q - r + 1)).filter (fun w => b r w = 1)).Nonempty :=
    Finset.card_pos.mp hpos
  rcases hne with ⟨w, hw⟩
  have hwI := (Finset.mem_filter.mp hw).1
  have hwb := (Finset.mem_filter.mp hw).2
  have hIw := Finset.mem_Icc.mp hwI
  have hle := wmono_le hb hr2 hrq hIw.1 hIw.2 (le_refl (q - r + 1))
  rw [hwb] at hle
  rcases hbool r (q - r + 1) with h0 | h1
  · rw [h0] at hle; norm_num at hle
  · exact h1

lemma top_eq_zero_of_rowOnes_eq_zero {q : ℕ} {b : ℕ → ℕ → ℝ}
    (hbool : ∀ r w, b r w = 0 ∨ b r w = 1) {r : ℕ}
    (hzero : rowOnes q b r = 0) : b r (q - r + 1) = 0 := by
  by_contra hne
  have h1 : b r (q - r + 1) = 1 := by
    rcases hbool r (q - r + 1) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  unfold rowOnes at hzero
  have hmem : q - r + 1 ∈ (Finset.Icc 1 (q - r + 1)).filter (fun w => b r w = 1) := by
    rw [Finset.mem_filter]
    exact ⟨by simp, h1⟩
  have : 0 < ((Finset.Icc 1 (q - r + 1)).filter (fun w => b r w = 1)).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  omega

end BandEnvelopeGeneral

namespace BandEnvelopeGeneral
open EnvelopeBoolean RealEnvelope MeasureTheory

/-- Row contribution expressed through the number of 1's in the row. -/
lemma rowVal_eq_rowOnes {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTableGen n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    rowVal n q b r =
      BR n r * (if rowOnes q b r = 0 then 0
        else (n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ)) := by
  have hIcc : Finset.Icc 1 (q - r + 1) =
      insert (q - r + 1) (Finset.Icc 1 (q - r)) := by
    ext w
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have htopnot : q - r + 1 ∉ Finset.Icc 1 (q - r) := by
    simp only [Finset.mem_Icc]; omega
  have htop := top_eq_one_of_rowOnes_pos hb hbool hr2 hrq
  have hzero_top : (q - r + 1) = 0 → b r (q - r + 1) = 0 := fun _ => by
    exact top_eq_zero_of_rowOnes_eq_zero (q := q) (b := b) hbool (r := r) (by omega)
  have hsum := rowOnes_eq_sum (q := q) (b := b) hbool r
  rw [hIcc, Finset.sum_insert htopnot] at hsum
  have hrest : (∑ w ∈ Finset.Icc 1 (q - r), b r w) =
      (rowOnes q b r : ℝ) - b r (q - r + 1) := by
    linarith
  unfold rowVal
  rw [hrest]
  by_cases ht : rowOnes q b r = 0
  · have hb0 : b r (q - r + 1) = 0 := by
      exact top_eq_zero_of_rowOnes_eq_zero (q := q) (b := b) hbool (r := r) ht
    rw [if_pos ht, hb0, ht]
    ring
  · have hpos : 0 < rowOnes q b r := Nat.pos_of_ne_zero ht
    have hb1 : b r (q - r + 1) = 1 := htop hpos
    rw [if_neg ht, hb1]
    ring

/-- Vertical monotonicity in terms of row widths: `t_{r+1}>0 ⇒ t_r ≥ t_{r+1}+1`. -/
lemma rowOnes_vertical {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTableGen n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r < q)
    (hpos : 0 < rowOnes q b (r + 1)) :
    rowOnes q b r ≥ rowOnes q b (r + 1) + 1 := by
  classical
  let W := q - r
  have hW : q - (r + 1) + 1 = W := by omega
  let S := (Finset.Icc 1 W).filter (fun w => b (r + 1) w = 1)
  let T := (Finset.Icc 1 W).filter (fun w => b r w = 1)
  have hScard : S.card = rowOnes q b (r + 1) := by
    unfold rowOnes
    rw [hW]
  have hTS : S ⊆ T := by
    intro w hw
    have hwI := Finset.mem_filter.mp hw
    rw [Finset.mem_filter]
    refine ⟨hwI.1, ?_⟩
    have hIw := Finset.mem_Icc.mp hwI.1
    have hdeg := hb.deg (r + 1) w (by omega) (by omega) hIw.1 (by omega)
    have hbw : b (r + 1) w = 1 := hwI.2
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub, hbw] at hdeg
    rcases hbool r w with h0 | h1
    · rw [h0] at hdeg; norm_num at hdeg
    · exact h1
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact hpos)
  have htwopos : 0 < rowOnes q b r := by
    unfold rowOnes
    apply Finset.card_pos.mpr
    rcases hSnonempty with ⟨w, hw⟩
    have hwT : w ∈ T := hTS hw
    refine ⟨w, ?_⟩
    have hwI := Finset.mem_filter.mp hwT
    rw [Finset.mem_filter]
    refine ⟨?_, hwI.2⟩
    have hwI' := Finset.mem_Icc.mp hwI.1
    simp only [Finset.mem_Icc]
    omega
  have hItop : Finset.Icc 1 (q - r + 1) =
      insert (q - r + 1) (Finset.Icc 1 W) := by
    ext w
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have htopmem : b r (q - r + 1) = 1 :=
    top_eq_one_of_rowOnes_pos hb hbool hr2 (by omega) htwopos
  have htopnot : q - r + 1 ∉ Finset.Icc 1 W := by
    simp only [Finset.mem_Icc]; omega
  have hnotT : q - r + 1 ∉ T := by
    simp only [T, Finset.mem_filter, htopnot, false_and, not_false_eq_true]
  have hrowcard : rowOnes q b r = T.card + 1 := by
    unfold rowOnes
    rw [hItop, Finset.filter_insert]
    simp only [htopmem, if_true]
    rw [Finset.card_insert_of_notMem hnotT]
  have hle : S.card ≤ T.card := Finset.card_le_card hTS
  omega

/-- Boolean table value in terms of the row widths `t_r`. -/
lemma tableValue_eq_rowOnes {n q : ℕ} {b : ℕ → ℕ → ℝ}
    (hb : IsBandTableGen n q b) (hbool : ∀ r w, b r w = 0 ∨ b r w = 1) :
    tableValue n q b =
      (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1)
        + ∑ r ∈ Finset.Icc 2 q,
            BR n r * (if rowOnes q b r = 0 then 0
              else (n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ)) := by
  unfold tableValue
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  exact rowVal_eq_rowOnes hb hbool hr.1 hr.2

/-- The `k`-th candidate of the corrected band bound, over `ℝ`. -/
noncomputable def BqTermR (n q k : ℕ) : ℝ :=
  ((q - k : ℕ) : ℝ) * ((n : ℝ)^2 - (Nat.choose (n + k - 1) k : ℝ))

/-- Minimum over `1 ≤ k ≤ q` (defined as `0` for `q=0`). -/
noncomputable def BqR (n q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).inf' (by simp [hq]) (fun k => BqTermR n q k)
  else 0

lemma BqR_le_term {n q k : ℕ} (hq : 1 ≤ q) (hk : k ∈ Finset.Icc 1 q) :
    BqR n q ≤ BqTermR n q k := by
  unfold BqR
  rw [dif_pos hq]
  exact Finset.inf'_le (fun k => BqTermR n q k) hk

/-- **Boolean band envelope** for general normalized band tables (without
stabilization): every Boolean table satisfying the Macaulay monotonicities has
`tableValue ≥ B_q(n)`. -/
theorem tableValue_bool_ge_BqR {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q)
    {b : ℕ → ℕ → ℝ} (hb : IsBandTableGen n q b)
    (hbool : ∀ r w, b r w = 0 ∨ b r w = 1) :
    BqR n q ≤ tableValue n q b := by
  classical
  by_cases hP : ((Finset.Icc 2 q).filter (fun r => 0 < rowOnes q b r)).Nonempty
  · let P := (Finset.Icc 2 q).filter (fun r => 0 < rowOnes q b r)
    let k := P.max' hP
    have hkP : k ∈ P := Finset.max'_mem P hP
    have hkI : k ∈ Finset.Icc 2 q := (Finset.mem_filter.mp hkP).1
    have hkpos : 0 < rowOnes q b k := (Finset.mem_filter.mp hkP).2
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hkI).1
    have hkq : k ≤ q := (Finset.mem_Icc.mp hkI).2
    -- iterate vertical inequality downward from k
    have hiter : ∀ d, d ≤ k - 2 →
        0 < rowOnes q b (k - d) ∧ k + 1 - (k - d) ≤ rowOnes q b (k - d) := by
      intro d hd
      induction d with
      | zero =>
          constructor
          · simpa using hkpos
          · have : k + 1 - (k - 0) = 1 := by omega
            rw [this]; exact hkpos
      | succ d ih =>
          have hd' : d ≤ k - 2 := by omega
          obtain ⟨hposd, hled⟩ := ih hd'
          have hkd3 : 3 ≤ k - d := by omega
          have hkdlt : k - d - 1 < q := by omega
          have hposd' : 0 < rowOnes q b (k - d - 1 + 1) := by
            rw [show k - d - 1 + 1 = k - d by omega]
            exact hposd
          have hvert := rowOnes_vertical hb hbool (r := k - d - 1)
            (by omega) (by omega) hposd'
          have hvert' : rowOnes q b (k - d - 1) ≥ rowOnes q b (k - d) + 1 := by
            simpa [show k - d - 1 + 1 = k - d by omega] using hvert
          have heq : k - (d + 1) = k - d - 1 := by omega
          rw [heq]
          constructor
          · omega
          · have harith : k + 1 - (k - d - 1) = (k + 1 - (k - d)) + 1 := by omega
            rw [harith]
            omega
    have ht_lower : ∀ r, 2 ≤ r → r ≤ k → k + 1 - r ≤ rowOnes q b r := by
      intro r hr2 hrk
      have hd : k - r ≤ k - 2 := by omega
      have := (hiter (k - r) hd).2
      have heq : k - (k - r) = r := by omega
      rwa [heq] at this
    have ht_pos : ∀ r, 2 ≤ r → r ≤ k → 0 < rowOnes q b r := by
      intro r hr2 hrk
      exact lt_of_lt_of_le (by omega : 0 < (k + 1 - r : ℕ)) (ht_lower r hr2 hrk)
    have ht_zero_after : ∀ r ∈ Finset.Icc 2 q, k < r → rowOnes q b r = 0 := by
      intro r hr hkr
      by_contra hne
      have hposr : 0 < rowOnes q b r := Nat.pos_of_ne_zero hne
      have hmem : r ∈ P := by
        simp only [P, Finset.mem_filter]
        exact ⟨hr, hposr⟩
      have hle := Finset.le_max' P r hmem
      omega
    have hsub : Finset.Icc 2 k ⊆ Finset.Icc 2 q := by
      intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    have hsum_eq : (∑ r ∈ Finset.Icc 2 q,
        BR n r * (if rowOnes q b r = 0 then 0
          else (n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ)))
        = ∑ r ∈ Finset.Icc 2 k,
            BR n r * ((n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ)) := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hposr : rowOnes q b r ≠ 0 := ne_of_gt (ht_pos r hr.1 hr.2)
        rw [if_neg hposr]
      · intro r hrBig hrNot
        have hkr : k < r := by
          rw [Finset.mem_Icc] at hrBig hrNot; omega
        have hz := ht_zero_after r hrBig hkr
        simp [hz]
    have hsum_lower : (∑ r ∈ Finset.Icc 2 k,
        BR n r * ((n : ℝ) * (((k - r : ℕ) : ℝ)) - (q : ℝ)))
        ≤ ∑ r ∈ Finset.Icc 2 k,
            BR n r * ((n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_Icc] at hr
      have htr : (k + 1 - r : ℕ) ≤ rowOnes q b r := ht_lower r hr.1 hr.2
      have htrR : ((k + 1 - r : ℕ) : ℝ) ≤ (rowOnes q b r : ℝ) := by exact_mod_cast htr
      have hkr : ((k - r : ℕ) : ℝ) = ((k + 1 - r : ℕ) : ℝ) - 1 := by
        have : k + 1 - r = (k - r) + 1 := by omega
        rw [this]; push_cast; ring
      have hcoef : (n : ℝ) * (((k - r : ℕ) : ℝ)) - (q : ℝ) ≤
          (n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ) := by
        rw [hkr]
        nlinarith [htrR, (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      exact mul_le_mul_of_nonneg_left hcoef (by unfold BR; positivity)
    have hidQ := sum_Icc_identity_Q n q k hn (by omega) hkq
    have hidR := congrArg (fun x : ℚ => (x : ℝ)) hidQ
    push_cast at hidR
    have hBRcast : (∑ r ∈ Finset.Icc 2 k,
        BR n r * ((n : ℝ) * (((k - r : ℕ) : ℝ)) - (q : ℝ)))
        = (∑ r ∈ Finset.Icc 2 k,
            ((B n r : ℚ) : ℝ) * ((n : ℝ) * (((k - r : ℕ) : ℝ)) - (q : ℝ))) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [B_rat_eq_BR]
    have hidentR : (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1)
        + (∑ r ∈ Finset.Icc 2 k,
            BR n r * ((n : ℝ) * (((k - r : ℕ) : ℝ)) - (q : ℝ)))
        = BqTermR n q k := by
      rw [hBRcast]
      unfold BqTermR
      exact hidR
    rw [tableValue_eq_rowOnes hb hbool, hsum_eq]
    have hval_lower : BqTermR n q k ≤
        (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1)
          + ∑ r ∈ Finset.Icc 2 k,
              BR n r * ((n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ)) := by
      rw [← hidentR]
      linarith [hsum_lower]
    have hkIcc : k ∈ Finset.Icc 1 q := by
      rw [Finset.mem_Icc]; exact ⟨by omega, hkq⟩
    exact le_trans (BqR_le_term (by omega) hkIcc) hval_lower
  · -- all rows empty
    have hallzero : ∀ r ∈ Finset.Icc 2 q, rowOnes q b r = 0 := by
      intro r hr
      by_contra hne
      have hpos : 0 < rowOnes q b r := Nat.pos_of_ne_zero hne
      have hmem : r ∈ (Finset.Icc 2 q).filter (fun r => 0 < rowOnes q b r) := by
        rw [Finset.mem_filter]; exact ⟨hr, hpos⟩
      exact hP ⟨r, hmem⟩
    have hsumzero : (∑ r ∈ Finset.Icc 2 q,
        BR n r * (if rowOnes q b r = 0 then 0
          else (n : ℝ) * ((rowOnes q b r : ℝ) - 1) - (q : ℝ))) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [if_pos (hallzero r hr)]
      simp
    rw [tableValue_eq_rowOnes hb hbool, hsumzero, add_zero]
    have hterm1 : BqTermR n q 1 = (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) := by
      unfold BqTermR
      have hchoose : Nat.choose (n + 1 - 1) 1 = n := by simp
      rw [hchoose]
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
      rw [hq1]
      ring
    have hle1 : BqR n q ≤ BqTermR n q 1 := by
      apply BqR_le_term (by omega)
      rw [Finset.mem_Icc]; omega
    rw [hterm1] at hle1
    exact hle1

end BandEnvelopeGeneral

namespace BandEnvelopeGeneral
open EnvelopeBoolean RealEnvelope MeasureTheory
open scoped BigOperators
open Finset

lemma isBandTableGen_boolTable {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTableGen n q lam) (θ : ℝ) :
    IsBandTableGen n q (boolTable lam θ) := by
  constructor
  · intro r w hr2 hrq hw1 hwq
    unfold boolTable
    split_ifs <;> norm_num
  · intro r w hr2 hrq hw1 hwq
    unfold boolTable
    split_ifs <;> norm_num
  · intro r w hr3 hrq hw1 hwq
    unfold boolTable
    by_cases hθ : θ ≤ lam r w
    · have hdeg := hlam.deg r w hr3 hrq hw1 hwq
      rw [if_pos hθ, if_pos (le_trans hθ hdeg)]
    · rw [if_neg hθ]
      split_ifs <;> norm_num
  · intro r w hr2 hrq hw1 hwq
    unfold boolTable
    by_cases hθ : θ ≤ lam r w
    · have hmo := hlam.wmono r w hr2 hrq hw1 hwq
      rw [if_pos hθ, if_pos (le_trans hθ hmo)]
    · rw [if_neg hθ]
      split_ifs <;> norm_num

lemma integral_boolTable_gen {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTableGen n q lam) {r w : ℕ}
    (hr2 : 2 ≤ r) (hrq : r ≤ q) (hw1 : 1 ≤ w) (hwq : w ≤ q - r + 1) :
    (∫ θ in (0:ℝ)..1, boolTable lam θ r w) = lam r w := by
  have hfun : (fun θ : ℝ => boolTable lam θ r w) =
      fun θ : ℝ => if θ ≤ lam r w then (1 : ℝ) else 0 := rfl
  rw [hfun]
  exact integral_indicator_le (lam r w) (hlam.nonneg r w hr2 hrq hw1 hwq)
    (hlam.le_one r w hr2 hrq hw1 hwq)

lemma integral_rowVal_boolTable_gen {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTableGen n q lam) {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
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
    integral_boolTable_gen hlam hr2 hrq (by omega) (by omega)]
  rw [intervalIntegral.integral_const_mul,
    integral_finset_sum_real _ _ (fun w hw => intervalIntegrable_boolTable lam r w)]
  have hsumval : (∑ w ∈ Finset.Icc 1 (q - r),
        ∫ θ in (0:ℝ)..1, boolTable lam θ r w) =
      ∑ w ∈ Finset.Icc 1 (q - r), lam r w := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Finset.mem_Icc] at hw
    exact integral_boolTable_gen hlam hr2 hrq hw.1 (by omega)
  rw [hsumval]

lemma integral_tableValue_boolTable_gen {n q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsBandTableGen n q lam) :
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
    exact integral_rowVal_boolTable_gen hlam hr.1 hr.2
  rw [hsumval]

/-- **Real-table band envelope for general normalized band tables** (no
stabilization hypothesis): `B_q(n) ≤ tableValue` for all `n ≥ 2`, `q ≥ 4`. -/
theorem tableValue_ge_BqR {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q)
    {lam : ℕ → ℕ → ℝ} (hlam : IsBandTableGen n q lam) :
    BqR n q ≤ tableValue n q lam := by
  have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      BqR n q ≤ tableValue n q (boolTable lam θ) := by
    intro θ hθ
    apply tableValue_bool_ge_BqR hn hq (isBandTableGen_boolTable hlam θ)
    exact boolTable_zero_or_one lam θ
  have hInt := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := fun _ : ℝ => BqR n q)
    (g := fun θ : ℝ => tableValue n q (boolTable lam θ))
    (by norm_num) intervalIntegrable_const
    (intervalIntegrable_tableValue_boolTable n q lam) hpoint
  rw [intervalIntegral.integral_const] at hInt
  simp only [sub_zero, one_smul] at hInt
  rw [integral_tableValue_boolTable_gen hlam] at hInt
  exact hInt

end BandEnvelopeGeneral
