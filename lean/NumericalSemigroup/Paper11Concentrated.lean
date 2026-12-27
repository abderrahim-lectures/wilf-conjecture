import NumericalSemigroup.Paper8Equality

/-!
# Paper 11: strict concentrated bound

This standalone candidate contains the equality-structure, symmetric-power
incidence, and full-stratum lemmas used in `thm:concentratedrho0` and
`cor:concentratedstrict`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup Section5 Depth5Gen
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 200000

namespace NumericalSemigroup.Paper11


/-- The entries forced to be one in the extremal array `E_(q-1)`. -/
def OnEqTarget (q : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  ∀ r w, 2 ≤ r → r ≤ q - 1 → 2 ≤ w → w ≤ rowW q r → lam r w = 1

/-- The complete extremal array `E_(q-1)`: target entries are one, and
entries in row `q` or in column one are zero. -/
def IsEqExtremal (q : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  OnEqTarget q lam ∧
    ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      (r = q ∨ w = 1) → lam r w = 0

/-- A positive row-two increment at an interior width. -/
def HasRow2Increment (q : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  ∃ w : ℕ, 3 ≤ w ∧ w ≤ q - 1 ∧ 0 < lam 2 w - lam 2 (w - 1)

/-- For `q ≥ 5` and `n ≥ 2`, `Phi_q(n)` is strictly negative. -/
lemma Phi_neg (q n : ℕ) (hq : 5 ≤ q) (hn : 2 ≤ n) :
    FinalConditional.Phi q n < 0 := by
  rw [GeneralProfileBands.Phi_closed_form q n (by omega)]
  have hsym : Nat.choose (n + q - 2) (q - 1) =
      Nat.choose (n + q - 2) (n - 1) := by
    have h := Nat.choose_symm (by omega : n - 1 ≤ n + q - 2)
    rw [show n + q - 2 - (n - 1) = q - 1 by omega] at h
    exact h
  have hsym3 : Nat.choose (n + 3) (n - 1) = Nat.choose (n + 3) 4 := by
    have h := Nat.choose_symm (by omega : 4 ≤ n + 3)
    rw [show n + 3 - 4 = n - 1 by omega] at h
    exact h
  have hmono : Nat.choose (n + 3) (n - 1) ≤
      Nat.choose (n + q - 2) (n - 1) :=
    Nat.choose_le_choose (n - 1) (by omega)
  have hpascal : Nat.choose (n + 3) 4 =
      Nat.choose (n + 2) 3 + Nat.choose (n + 2) 4 := by
    have h := Nat.choose_succ_succ' (n + 2) 3
    convert h using 1 <;> omega
  have hpos : 0 < Nat.choose (n + 2) 4 := Nat.choose_pos (by omega)
  have hbase : n ^ 2 ≤ Nat.choose (n + 2) 3 := by
    rw [GeneralProfileBands.choose_add_two_three]
    omega
  have hstrict : n ^ 2 < Nat.choose (n + q - 2) (q - 1) := by
    rw [hsym]
    calc
      n ^ 2 ≤ Nat.choose (n + 2) 3 := hbase
      _ < Nat.choose (n + 3) 4 := by rw [hpascal]; omega
      _ = Nat.choose (n + 3) (n - 1) := hsym3.symm
      _ ≤ Nat.choose (n + q - 2) (n - 1) := hmono
  have hstrictZ : (n : ℤ) ^ 2 < (Nat.choose (n + q - 2) (q - 1) : ℤ) := by
    exact_mod_cast hstrict
  linarith

/-- The corrected minimum is strictly negative in the Paper 11 range. -/
lemma Bq_neg (q n : ℕ) (hq : 5 ≤ q) (hn : 2 ≤ n) : Bq q n < 0 := by
  have hlast := (Paper8.bTerm_last_eq_Phi_le_zero q n (by omega) hn).1
  have hle := Bq_le_bTerm (q := q) (n := n) (k := q - 1)
    (by omega) (by omega) (by omega)
  rw [hlast] at hle
  exact lt_of_le_of_lt hle (Phi_neg q n hq hn)

/-- Boolean equality dichotomy.  If the extracted minimizing index is at
least `q-1`, all target entries are one; otherwise row two has an increment. -/
lemma boolean_equality_target_or_increment (q n : ℕ) (hq : 5 ≤ q) (hn : 2 ≤ n)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair q b)
    (heq : Fval q n b = (Bq q n : ℚ)) :
    IsEqExtremal q b ∨ HasRow2Increment q b := by
  classical
  obtain ⟨k, t, hk1, hkq, hbtk, htspec, hkpos, hkeq⟩ :=
    Paper8.bool_eq_extract q n (by omega) hn b hb heq
  have hBneg : Bq q n < 0 := Bq_neg q n hq hn
  have hBnegQ : (Bq q n : ℚ) < 0 := by exact_mod_cast hBneg
  have hconstpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hqQ : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hn0 : (0 : ℚ) < (n : ℚ) := by linarith
    have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    exact mul_pos (mul_pos hn0 hn1) hq1
  have hk2 : 2 ≤ k := by
    by_contra hnot
    have hk1eq : k = 1 := by omega
    have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → b r w = 0 := by
      intro r w hr2 hrq hw1 hwW
      have hnotpos : ¬ 1 ≤ t r := by
        rw [hkpos r hr2 hrq, hk1eq]
        omega
      have ht0 : t r = 0 := by omega
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · exfalso
        have hlt := (htspec r hr2 hrq).2 w hw1 hwW |>.mp h1
        rw [ht0] at hlt
        omega
    have hFzero : Fval q n b = (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
      rw [Fval_congr hzero, Fval_zero]
    rw [hFzero] at heq
    linarith
  by_cases hklarge : q - 1 ≤ k
  · have hkval : k = q - 1 := by
      by_contra hne
      have hkqeq : k = q := by omega
      subst k
      have hzero : bTerm q n q = 0 := by unfold bTerm; simp
      rw [hzero] at hbtk
      linarith
    left
    constructor
    · intro r w hr2 hrq1 hw2 hwW
      have hrq : r ≤ q := by omega
      have hrk : r ≤ k := by omega
      have htr : 1 ≤ t r := (hkpos r hr2 hrq).mpr hrk
      have htrval : t r = k + 1 - r := hkeq r hr2 hrk
      have hspec := (htspec r hr2 hrq).2 w (by omega) hwW
      apply hspec.mpr
      have hrow : rowW q r = q + 1 - r := rfl
      omega
    · intro r w hr2 hrq hw1 hwW hoff
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · exfalso
        have hlt := (htspec r hr2 hrq).2 w hw1 hwW |>.mp h1
        by_cases hrk : r ≤ k
        · have htrval : t r = k + 1 - r := hkeq r hr2 hrk
          have hrow : rowW q r = q + 1 - r := rfl
          omega
        · have ht0 : t r = 0 := by
            have hnot : ¬ 1 ≤ t r := by
              intro htr
              exact hrk ((hkpos r hr2 hrq).mp htr)
            omega
          rw [ht0] at hlt
          omega
  · right
    have hkq2 : k ≤ q - 2 := by omega
    refine ⟨q - k + 1, by omega, by omega, ?_⟩
    have ht2 : t 2 = k - 1 := by
      have h := hkeq 2 (by omega) (by omega)
      omega
    have hrow2W : rowW q 2 = q - 1 := by unfold rowW; omega
    have hspec2 := (htspec 2 (by omega) (by omega)).2
    have hbw : b 2 (q - k + 1) = 1 := by
      apply (hspec2 (q - k + 1) (by omega) (by omega)).mpr
      rw [hrow2W, ht2]
      omega
    have hbprev : b 2 (q - k) = 0 := by
      rcases hb.bool 2 (q - k) (by omega) (by omega) (by omega) (by omega) with h0 | h1
      · exact h0
      · exfalso
        have hlt := (hspec2 (q - k) (by omega) (by omega)).mp h1
        rw [hrow2W, ht2] at hlt
        omega
    rw [show q - k + 1 - 1 = q - k by omega, hbw, hbprev]
    norm_num


/-- Target ones are preserved by the convex decomposition used in peeling. -/
lemma onEqTarget_of_convex {q : ℕ} {v : ℚ} {lam b lam' : ℕ → ℕ → ℚ}
    (hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = v * b r w + (1 - v) * lam' r w)
    (hb : OnEqTarget q b) (hlam' : OnEqTarget q lam') : OnEqTarget q lam := by
  intro r w hr2 hrq hw2 hwW
  rw [hrel r w hr2 (by omega) (by omega) hwW, hb r w hr2 hrq hw2 hwW,
    hlam' r w hr2 hrq hw2 hwW]
  ring

/-- The full extremal predicate respects equality on the staircase. -/
lemma isEqExtremal_congr {q : ℕ} {lam b : ℕ → ℕ → ℚ}
    (hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = b r w)
    (hb : IsEqExtremal q b) : IsEqExtremal q lam := by
  constructor
  · intro r w hr2 hrq hw2 hwW
    rw [hrel r w hr2 (by omega) (by omega) hwW]
    exact hb.1 r w hr2 hrq hw2 hwW
  · intro r w hr2 hrq hw1 hwW hoff
    rw [hrel r w hr2 hrq hw1 hwW]
    exact hb.2 r w hr2 hrq hw1 hwW hoff

/-- The full extremal array is preserved by convex decomposition. -/
lemma isEqExtremal_of_convex {q : ℕ} {v : ℚ} {lam b lam' : ℕ → ℕ → ℚ}
    (hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = v * b r w + (1 - v) * lam' r w)
    (hb : IsEqExtremal q b) (hlam' : IsEqExtremal q lam') :
    IsEqExtremal q lam := by
  constructor
  · exact onEqTarget_of_convex hrel hb.1 hlam'.1
  · intro r w hr2 hrq hw1 hwW hoff
    rw [hrel r w hr2 hrq hw1 hwW, hb.2 r w hr2 hrq hw1 hwW hoff,
      hlam'.2 r w hr2 hrq hw1 hwW hoff]
    ring

/-- A row-two increment in the Boolean summand lifts to the convex sum. -/
lemma row2Increment_of_left {q : ℕ} {v : ℚ} (hv : 0 < v) (hv1 : v < 1)
    {lam b lam' : ℕ → ℕ → ℚ} (hlam' : IsStairTable q lam')
    (hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = v * b r w + (1 - v) * lam' r w)
    (hbad : HasRow2Increment q b) : HasRow2Increment q lam := by
  obtain ⟨w, hw3, hwq, hpos⟩ := hbad
  refine ⟨w, hw3, hwq, ?_⟩
  have hrow : rowW q 2 = q - 1 := by unfold rowW; omega
  have hwW : w ≤ rowW q 2 := by rw [hrow]; omega
  have hw1W : w - 1 + 1 ≤ rowW q 2 := by rw [hrow]; omega
  have hstep := hlam'.wmono 2 (w - 1) (by omega) (by omega) (by omega) hw1W
  have hwidx : w - 1 + 1 = w := by omega
  rw [hwidx] at hstep
  have hdiff : lam 2 w - lam 2 (w - 1) =
      v * (b 2 w - b 2 (w - 1)) +
        (1 - v) * (lam' 2 w - lam' 2 (w - 1)) := by
    rw [hrel 2 w (by omega) (by omega) (by omega) hwW,
      hrel 2 (w - 1) (by omega) (by omega) (by omega) (by omega)]
    ring
  have hnonneg : 0 ≤ (1 - v) * (lam' 2 w - lam' 2 (w - 1)) :=
    mul_nonneg (by linarith) (by linarith)
  rw [hdiff]
  have hleft : 0 < v * (b 2 w - b 2 (w - 1)) := mul_pos hv hpos
  linarith

/-- A row-two increment in the peeled summand lifts to the convex sum. -/
lemma row2Increment_of_right {q : ℕ} {v : ℚ} (hv : 0 ≤ v) (hv1 : v < 1)
    {lam b lam' : ℕ → ℕ → ℚ} (hb : IsStairTable q b)
    (hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = v * b r w + (1 - v) * lam' r w)
    (hbad : HasRow2Increment q lam') : HasRow2Increment q lam := by
  obtain ⟨w, hw3, hwq, hpos⟩ := hbad
  refine ⟨w, hw3, hwq, ?_⟩
  have hrow : rowW q 2 = q - 1 := by unfold rowW; omega
  have hwW : w ≤ rowW q 2 := by rw [hrow]; omega
  have hw1W : w - 1 + 1 ≤ rowW q 2 := by rw [hrow]; omega
  have hstep := hb.wmono 2 (w - 1) (by omega) (by omega) (by omega) hw1W
  have hwidx : w - 1 + 1 = w := by omega
  rw [hwidx] at hstep
  have hdiff : lam 2 w - lam 2 (w - 1) =
      v * (b 2 w - b 2 (w - 1)) +
        (1 - v) * (lam' 2 w - lam' 2 (w - 1)) := by
    rw [hrel 2 w (by omega) (by omega) (by omega) hwW,
      hrel 2 (w - 1) (by omega) (by omega) (by omega) (by omega)]
    ring
  rw [hdiff]
  have hleft : 0 ≤ v * (b 2 w - b 2 (w - 1)) :=
    mul_nonneg hv (by linarith)
  have hright : 0 < (1 - v) * (lam' 2 w - lam' 2 (w - 1)) :=
    mul_pos (by linarith) hpos
  linarith

/-- Finite-peeling equality induction. -/
lemma stair_equality_extremal_or_increment_aux (q n : ℕ) (hq : 5 ≤ q) (hn : 2 ≤ n) :
    ∀ K : ℕ, ∀ (T : Finset ℚ) (lam : ℕ → ℕ → ℚ),
      T.card = K → IsStairTable q lam →
      (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        0 < lam r w → lam r w ∈ T) →
      (∀ v ∈ T, 0 < v ∧ v ≤ 1) →
      Fval q n lam = (Bq q n : ℚ) →
      IsEqExtremal q lam ∨ HasRow2Increment q lam := by
  have hBnegQ : (Bq q n : ℚ) < 0 := by exact_mod_cast Bq_neg q n hq hn
  have hconstpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hqQ : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hn0 : (0 : ℚ) < (n : ℚ) := by linarith
    have hn1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    exact mul_pos (mul_pos hn0 hn1) hq1
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro T lam hTcard hlam hmem hTpos heq
    classical
    by_cases hTempty : T = ∅
    · have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          lam r w = 0 := by
        intro r w hr2 hrq hw1 hwW
        have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
        by_contra hne
        have hpos : 0 < lam r w := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        rw [hTempty] at hmemT
        exact Finset.notMem_empty _ hmemT
      have hFzero : Fval q n lam = (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
        rw [Fval_congr hzero, Fval_zero]
      rw [hFzero] at heq
      linarith
    · have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hTempty
      let v : ℚ := T.min' hTne
      have hv_mem : v ∈ T := Finset.min'_mem T hTne
      have hv_pos : 0 < v := (hTpos v hv_mem).1
      have hv_le1 : v ≤ 1 := (hTpos v hv_mem).2
      have hv_min : ∀ t ∈ T, v ≤ t := fun t ht => Finset.min'_le T t ht
      let b : ℕ → ℕ → ℚ := thresh lam v
      have hb : IsBoolStair q b := thresh_isBoolStair hlam hv_pos
      have hbbound : (Bq q n : ℚ) ≤ Fval q n b :=
        Fval_ge_Bq_of_bool q n (by omega) hn b hb
      by_cases hv1 : v = 1
      · have hlam_b : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            lam r w = b r w := by
          intro r w hr2 hrq hw1 hwW
          dsimp [b, thresh]
          have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
          have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
          by_cases hpos : 0 < lam r w
          · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
            have hvle := hv_min (lam r w) hmemT
            have hlam1 : lam r w = 1 := by
              have hge : (1 : ℚ) ≤ lam r w := by rwa [hv1] at hvle
              exact le_antisymm hle1 hge
            rw [hlam1]
            simp only [hv1, le_refl, ite_true]
          · have hlam0 : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
            rw [hlam0]
            have hnot : ¬ v ≤ (0 : ℚ) := not_le.mpr hv_pos
            simp only [hnot, ite_false]
        have hFb : Fval q n b = (Bq q n : ℚ) := by
          rw [← Fval_congr hlam_b]
          exact heq
        rcases boolean_equality_target_or_increment q n hq hn b hb hFb with hgood | hbad
        · exact Or.inl (isEqExtremal_congr hlam_b hgood)
        · right
          obtain ⟨w, hw3, hwq, hpos⟩ := hbad
          refine ⟨w, hw3, hwq, ?_⟩
          have hrow : rowW q 2 = q - 1 := by unfold rowW; omega
          rw [hlam_b 2 w (by omega) (by omega) (by omega) (by rw [hrow]; omega),
            hlam_b 2 (w - 1) (by omega) (by omega) (by omega) (by rw [hrow]; omega)]
          exact hpos
      · have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
        let den : ℚ := 1 - v
        have hden_pos : 0 < den := by dsimp [den]; linarith
        let phi : ℚ → ℚ := fun t => (t - v) / den
        let T' : Finset ℚ := (T.erase v).image phi
        let lam' : ℕ → ℕ → ℚ :=
          fun r w => if 0 < lam r w then (lam r w - v) / den else 0
        have hT'pos : ∀ u ∈ T', 0 < u ∧ u ≤ 1 := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          rw [Finset.mem_erase] at ht
          obtain ⟨hnev, htT⟩ := ht
          have htpos := (hTpos t htT).1
          have htle := (hTpos t htT).2
          have hvlt : v < t := lt_of_le_of_ne (hv_min t htT) (Ne.symm hnev)
          dsimp [phi]
          constructor
          · exact div_pos (by linarith) hden_pos
          · rw [div_le_one hden_pos]
            linarith
        have hmem' : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            0 < lam' r w → lam' r w ∈ T' := by
          intro r w hr2 hrq hw1 hwW hpos'
          have hpos : 0 < lam r w := by
            by_contra hnot
            have hz : lam r w = 0 := le_antisymm (le_of_not_gt hnot)
              (hlam.nonneg r w hr2 hrq hw1 hwW)
            simp [lam', hz] at hpos'
          have hmemT := hmem r w hr2 hrq hw1 hwW hpos
          have hne : lam r w ≠ v := by
            intro heqval
            have hval : lam' r w = 0 := by
              dsimp [lam']
              simp only [hpos, ite_true]
              rw [heqval]
              simp
            rw [hval] at hpos'
            exact lt_irrefl 0 hpos'
          have hmemE : lam r w ∈ T.erase v := Finset.mem_erase.mpr ⟨hne, hmemT⟩
          refine Finset.mem_image.mpr ⟨lam r w, hmemE, ?_⟩
          dsimp [phi, lam']
          simp only [hpos, ite_true]
        have hlam' : IsStairTable q lam' := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro r
            dsimp [lam']
            rw [hlam.zero r]
            norm_num
          · intro r w hr2 hrq hw1 hwW
            have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
              have hvle := hv_min (lam r w) hmemT
              have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hval]
              exact div_nonneg (by linarith) (le_of_lt hden_pos)
            · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · intro r w hr2 hrq hw1 hwW
            have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hval, div_le_one hden_pos]
              linarith
            · have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
              have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · intro r w hr2 hrq hw1 hw2
            have hmono := hlam.wmono r w hr2 hrq hw1 hw2
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 (by omega)
            have hnonneg_w1 := hlam.nonneg r (w + 1) hr2 hrq (by omega) hw2
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 (by omega) hpos)
            have hyv : 0 < lam r (w + 1) → v ≤ lam r (w + 1) := by
              intro hpos
              exact hv_min (lam r (w + 1)) (hmem r (w + 1) hr2 hrq (by omega) hw2 hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
          · intro r w hr3 hrq hw1 hwW
            have hr2 : 2 ≤ r := by omega
            have hmono := hlam.rmono r w hr3 hrq hw1 hwW
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 hwW
            have hnonneg_prev := hlam.nonneg (r - 1) w (by omega) (by omega) hw1
              (by unfold rowW at hwW ⊢; omega)
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 hwW hpos)
            have hyv : 0 < lam (r - 1) w → v ≤ lam (r - 1) w := by
              intro hpos
              exact hv_min (lam (r - 1) w)
                (hmem (r - 1) w (by omega) (by omega) hw1
                  (by unfold rowW at hwW ⊢; omega) hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
        have hT'card_lt : T'.card < K := by
          have hle : T'.card ≤ (T.erase v).card := Finset.card_image_le
          have herase : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hv_mem
          have hTposcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        have hlam'_bound : (Bq q n : ℚ) ≤ Fval q n lam' :=
          Fval_ge_Bq q n (by omega) hn lam' hlam'
        have hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            lam r w = v * b r w + (1 - v) * lam' r w := by
          intro r w hr2 hrq hw1 hwW
          have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
          by_cases hpos : 0 < lam r w
          · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
            have hvle := hv_min (lam r w) hmemT
            dsimp [b, thresh, lam']
            have hb1 : (if v ≤ lam r w then (1 : ℚ) else 0) = 1 := by
              simp only [hvle, ite_true]
            have hl1 : (if 0 < lam r w then (lam r w - v) / den else 0) =
                (lam r w - v) / den := by simp only [hpos, ite_true]
            rw [hb1, hl1]
            have hden_ne : (1 : ℚ) - v ≠ 0 := by linarith
            field_simp [hden_ne]
            ring
          · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
            dsimp [b, thresh, lam']
            have hnot : ¬ v ≤ lam r w := by rw [hz]; exact not_le.mpr hv_pos
            have hnotpos : ¬ 0 < lam r w := hpos
            simp only [hnot, hnotpos, ite_false]
            rw [hz]
            ring
        have haffine : Fval q n lam = v * Fval q n b + (1 - v) * Fval q n lam' :=
          Fval_affine v (1 - v) (by ring) b lam' lam hrel
        have heq' : v * Fval q n b + (1 - v) * Fval q n lam' = (Bq q n : ℚ) := by
          rw [← haffine]
          exact heq
        have hFb : Fval q n b = (Bq q n : ℚ) := by
          by_contra hne
          have hgt : (Bq q n : ℚ) < Fval q n b :=
            lt_of_le_of_ne hbbound (Ne.symm hne)
          have hstrict : v * (Bq q n : ℚ) + (1 - v) * Fval q n lam' <
              v * Fval q n b + (1 - v) * Fval q n lam' := by
            exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hgt hv_pos) le_rfl
          have hbase : (Bq q n : ℚ) ≤
              v * (Bq q n : ℚ) + (1 - v) * Fval q n lam' := by
            calc
              (Bq q n : ℚ) = v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) := by ring
              _ ≤ v * (Bq q n : ℚ) + (1 - v) * Fval q n lam' :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hlam'_bound (le_of_lt hden_pos))
          rw [heq'] at hstrict
          exact (not_lt_of_ge hbase) hstrict
        have hF' : Fval q n lam' = (Bq q n : ℚ) := by
          by_contra hne
          have hgt : (Bq q n : ℚ) < Fval q n lam' :=
            lt_of_le_of_ne hlam'_bound (Ne.symm hne)
          have hstrict : v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) <
              v * Fval q n b + (1 - v) * Fval q n lam' := by
            calc
              v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) ≤
                  v * Fval q n b + (1 - v) * (Bq q n : ℚ) :=
                add_le_add (mul_le_mul_of_nonneg_left hbbound (le_of_lt hv_pos)) le_rfl
              _ < v * Fval q n b + (1 - v) * Fval q n lam' :=
                add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hgt hden_pos)
          have hleft : v * (Bq q n : ℚ) + (1 - v) * (Bq q n : ℚ) =
              v * Fval q n b + (1 - v) * Fval q n lam' := by
            rw [heq']
            ring
          rw [hleft] at hstrict
          exact lt_irrefl _ hstrict
        rcases boolean_equality_target_or_increment q n hq hn b hb hFb with hgood | hbad
        · have hrec : IsEqExtremal q lam' ∨ HasRow2Increment q lam' :=
            ih T'.card hT'card_lt T' lam' rfl hlam' hmem' hT'pos hF'
          rcases hrec with hgood' | hbad'
          · exact Or.inl (isEqExtremal_of_convex hrel hgood hgood')
          · exact Or.inr (row2Increment_of_right (le_of_lt hv_pos) hv_lt1
              hb.toIsStairTable hrel hbad')
        · exact Or.inr (row2Increment_of_left hv_pos hv_lt1 hlam' hrel hbad)

/-- Real staircase equality dichotomy, with the finite positive-value set
constructed from the table. -/
theorem stair_equality_extremal_or_increment (q n : ℕ) (hq : 5 ≤ q) (hn : 2 ≤ n)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam)
    (heq : Fval q n lam = (Bq q n : ℚ)) :
    IsEqExtremal q lam ∨ HasRow2Increment q lam := by
  classical
  let Sset : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 q ×ˢ Finset.Icc 1 q).filter
      (fun p => p.2 ≤ rowW q p.1 ∧ 0 < lam p.1 p.2)
  let T : Finset ℚ := Sset.image (fun p => lam p.1 p.2)
  have hmem : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      0 < lam r w → lam r w ∈ T := by
    intro r w hr2 hrq hw1 hwW hpos
    apply Finset.mem_image.mpr
    refine ⟨(r, w), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hwW, hpos⟩
    rw [Finset.mem_product]
    exact ⟨Finset.mem_Icc.mpr ⟨hr2, hrq⟩,
      Finset.mem_Icc.mpr ⟨hw1, by
        have hrowq : rowW q r ≤ q := by unfold rowW; omega
        exact le_trans hwW hrowq⟩⟩
  have hTpos : ∀ u ∈ T, 0 < u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpair, hwle, hpos⟩ := hp
    rw [Finset.mem_product] at hpair
    obtain ⟨hrI, hwI⟩ := hpair
    rw [Finset.mem_Icc] at hrI hwI
    exact ⟨hpos, hlam.le_one p.1 p.2 hrI.1 hrI.2 hwI.1 hwle⟩
  exact stair_equality_extremal_or_increment_aux q n hq hn T.card T lam rfl hlam hmem hTpos heq


/-- Concentrated normalized band tables have no interior positive row-two
increment. -/
lemma not_row2Increment_gLam_of_concentrated (S : NS) (hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) (hn : 2 ≤ S.Pleft.card) :
    ¬ HasRow2Increment S.q (GeneralProfileBands.gLam S) := by
  rintro ⟨w, hw3, hwq1, hdiff⟩
  have hBpos : (0 : ℚ) < (GeneralProfileBands.gB S.Pleft.card 2 : ℚ) :=
    GeneralProfileBands.gB_cast_pos hn
  have hg1 : (GeneralProfileBands.gBand S w 2 : ℚ) =
      (GeneralProfileBands.gB S.Pleft.card 2 : ℚ) *
        GeneralProfileBands.gLam S 2 w := by
    exact (GeneralProfileBands.gB_mul_gLam (S := S) hn (r := 2) (w := w)
      (by omega : 1 ≤ w)).symm
  have hg2 : (GeneralProfileBands.gBand S (w - 1) 2 : ℚ) =
      (GeneralProfileBands.gB S.Pleft.card 2 : ℚ) *
        GeneralProfileBands.gLam S 2 (w - 1) := by
    exact (GeneralProfileBands.gB_mul_gLam (S := S) hn (r := 2) (w := w - 1)
      (by omega : 1 ≤ w - 1)).symm
  have hgBpos : (0 : ℚ) <
      (GeneralProfileBands.gBand S w 2 : ℚ) -
        (GeneralProfileBands.gBand S (w - 1) 2 : ℚ) := by
    rw [hg1, hg2]
    have hmul := mul_pos hBpos hdiff
    linarith
  have hgb := Paper8.gBand_two_sub_eq_gbeta S hq hw3 (by omega : w + 1 ≤ S.q)
  have hgbpos : 0 < Depth5Gen.gbeta S S.Pleft (w + 1) 2 := by
    have hQ : (0 : ℚ) < (Depth5Gen.gbeta S S.Pleft (w + 1) 2 : ℚ) := by
      rw [← hgb]
      exact hgBpos
    exact_mod_cast hQ
  have hgbzero := Paper8.gbeta_two_eq_zero_of_concentrated S hq hconc
    (j := w + 1) (by omega : 4 ≤ w + 1)
  omega

/-- Full-array strengthening of `lem:eqstruct`: equality forces `E_(q-1)`. -/
theorem lem_eqextremal (S : NS) (hq : 5 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 2 ≤ S.Pleft.card)
    (heq : S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card) :
    IsEqExtremal S.q (GeneralProfileBands.gLam S) := by
  have hF := Paper6Corrected.W0_cast_eq_Fval_of_concentrated S (by omega) hconc hn
  have hFval : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ) := by
    rw [← hF]
    exact_mod_cast heq
  have hlam : IsStairTable S.q (GeneralProfileBands.gLam S) :=
    Paper8.isStairTable_gLam S (by omega) hn
  rcases stair_equality_extremal_or_increment S.q S.Pleft.card hq hn
      (GeneralProfileBands.gLam S) hlam hFval with hgood | hbad
  · exact hgood
  · exact absurd hbad (not_row2Increment_gLam_of_concentrated S (by omega) hconc hn)

/-- **Lemma `lem:eqstruct`**: equality in the concentrated corrected bound
forces every entry with `2 ≤ r ≤ q-1` and `2 ≤ w ≤ W_r` to be one. -/
theorem lem_eqstruct (S : NS) (hq : 5 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 2 ≤ S.Pleft.card)
    (heq : S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card) :
    OnEqTarget S.q (GeneralProfileBands.gLam S) := by
  exact (lem_eqextremal S hq hconc hn heq).1


/-- Width two adds exactly the next exact stratum to width one. -/
lemma gBand_width_two_step (S : NS) {r : ℕ} (hr2 : 2 ≤ r)
    (hrq : r + 1 ≤ S.q) :
    GeneralProfileBands.gBand S 2 r =
      GeneralProfileBands.gBand S 1 r + Depth5Gen.gbeta S S.Pleft (r + 1) r := by
  rw [GeneralProfileBands.gBand_eq_sum_gbeta S (by omega) (by omega),
    GeneralProfileBands.gBand_eq_sum_gbeta S (by omega) (by omega)]
  have hmin2 : min S.q (r + 2 - 1) = r + 1 := by omega
  have hmin1 : min S.q (r + 1 - 1) = r := by omega
  rw [hmin2, hmin1]
  have hI : Finset.Icc r (r + 1) = insert (r + 1) (Finset.Icc r r) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : r + 1 ∉ Finset.Icc r r := by simp
  rw [hI, Finset.sum_insert hnot]
  simp [Nat.add_comm]

/-- In the full extremal array, every adjacent stratum on the main diagonal
has its full binomial cardinality. -/
lemma gbeta_succ_eq_gB_of_eqextremal (S : NS) (hq : 5 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card)
    (hE : IsEqExtremal S.q (GeneralProfileBands.gLam S))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r + 1 ≤ S.q) :
    Depth5Gen.gbeta S S.Pleft (r + 1) r = GeneralProfileBands.gB S.Pleft.card r := by
  have hrq1 : r ≤ S.q - 1 := by omega
  have hw2 : 2 ≤ Paper6Corrected.rowW S.q r := by unfold Paper6Corrected.rowW; omega
  have hone : GeneralProfileBands.gLam S r 2 = 1 := hE.1 r 2 hr2 hrq1 le_rfl hw2
  have hzero : GeneralProfileBands.gLam S r 1 = 0 :=
    hE.2 r 1 hr2 (by omega) le_rfl (by unfold Paper6Corrected.rowW; omega) (Or.inr rfl)
  have hband2Q := GeneralProfileBands.gB_mul_gLam (S := S) hn (r := r) (w := 2)
    (by omega)
  rw [hone] at hband2Q
  have hband2 : GeneralProfileBands.gBand S 2 r = GeneralProfileBands.gB S.Pleft.card r := by
    have hQ : (GeneralProfileBands.gBand S 2 r : ℚ) =
        (GeneralProfileBands.gB S.Pleft.card r : ℚ) := by linarith
    exact_mod_cast hQ
  have hband1Q := GeneralProfileBands.gB_mul_gLam (S := S) hn (r := r) (w := 1)
    (by omega)
  rw [hzero] at hband1Q
  have hband1 : GeneralProfileBands.gBand S 1 r = 0 := by
    have hQ : (GeneralProfileBands.gBand S 1 r : ℚ) = 0 := by linarith
    exact_mod_cast hQ
  have hstep := gBand_width_two_step S hr2 hrq
  rw [hband1, hband2] at hstep
  omega

/-- The length-two stratum at level three is full in an equality table. -/
lemma gbeta_three_two_of_eqextremal (S : NS) (hq : 5 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card)
    (hE : IsEqExtremal S.q (GeneralProfileBands.gLam S)) :
    Depth5Gen.gbeta S S.Pleft 3 2 = GeneralProfileBands.gB S.Pleft.card 2 := by
  simpa using gbeta_succ_eq_gB_of_eqextremal S hq hn hE (r := 2) (by omega) (by omega)

/-- The length `q-1` stratum at the top level is full in an equality table. -/
lemma gbeta_top_pred_of_eqextremal (S : NS) (hq : 5 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card)
    (hE : IsEqExtremal S.q (GeneralProfileBands.gLam S)) :
    Depth5Gen.gbeta S S.Pleft S.q (S.q - 1) =
      GeneralProfileBands.gB S.Pleft.card (S.q - 1) := by
  have h := gbeta_succ_eq_gB_of_eqextremal S hq hn hE
    (r := S.q - 1) (by omega) (by omega)
  have hqeq : S.q - 1 + 1 = S.q := by omega
  rwa [hqeq] at h



/-- Total number of occurrences of `b`, counted over all `r`-multisets
whose elements lie in `B`. -/
def occurrenceTotal (B : Finset ℕ) (r b : ℕ) : ℕ :=
  ∑ m ∈ B.sym r, Multiset.count b (m : Multiset ℕ)

/-- Swapping two members of `B` leaves its symmetric powers invariant as a
finset (after applying the same swap to each multiset). -/
lemma sym_map_swap (B : Finset ℕ) {b b' : ℕ} (hb : b ∈ B) (hb' : b' ∈ B)
    (r : ℕ) :
    (B.sym r).map
      ⟨Sym.map (Equiv.swap b b'), Sym.map_injective (Equiv.swap b b').injective r⟩ =
      B.sym r := by
  classical
  let e : ℕ ≃ ℕ := Equiv.swap b b'
  have heB : B.map e.toEmbedding = B := by
    ext x
    by_cases hxb : x = b
    · subst x
      simp [e, hb, hb']
    · by_cases hxb' : x = b'
      · subst x
        simp [e, hb, hb']
      · simp [Finset.mem_map_equiv, e, Equiv.swap_apply_of_ne_of_ne hxb hxb']
  have hsym := Finset.sym_map (n := r) e.toEmbedding B
  rw [heB] at hsym
  exact hsym.symm

/-- The total occurrence count does not depend on which member of `B` is
being counted. -/
lemma occurrenceTotal_congr (B : Finset ℕ) {b b' : ℕ}
    (hb : b ∈ B) (hb' : b' ∈ B) (r : ℕ) :
    occurrenceTotal B r b = occurrenceTotal B r b' := by
  classical
  let e : ℕ ≃ ℕ := Equiv.swap b b'
  let es : Sym ℕ r ↪ Sym ℕ r :=
    ⟨Sym.map e, Sym.map_injective e.injective r⟩
  have hsym : (B.sym r).map es = B.sym r := by
    simpa [es, e] using sym_map_swap B hb hb' r
  unfold occurrenceTotal
  calc
    (∑ m ∈ B.sym r, Multiset.count b (m : Multiset ℕ)) =
        ∑ m ∈ (B.sym r).map es, Multiset.count b (m : Multiset ℕ) := by
      rw [hsym]
    _ = ∑ m ∈ B.sym r, Multiset.count b
        ((Sym.map e m : Sym ℕ r) : Multiset ℕ) := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ m ∈ B.sym r, Multiset.count b' (m : Multiset ℕ) := by
      apply Finset.sum_congr rfl
      intro m _hm
      rw [Sym.coe_map]
      have hc := Multiset.count_map_eq_count' e (m : Multiset ℕ) e.injective b'
      have heb : e b' = b := by simp [e]
      rw [heb] at hc
      exact hc

/-- Summing all occurrence totals counts every entry of every multiset. -/
lemma sum_occurrenceTotal (B : Finset ℕ) (r : ℕ) :
    (∑ b ∈ B, occurrenceTotal B r b) = r * (B.sym r).card := by
  classical
  unfold occurrenceTotal
  rw [Finset.sum_comm]
  calc
    (∑ m ∈ B.sym r, ∑ b ∈ B, Multiset.count b (m : Multiset ℕ)) =
        ∑ _m ∈ B.sym r, r := by
      apply Finset.sum_congr rfl
      intro m hm
      calc
        (∑ b ∈ B, Multiset.count b (m : Multiset ℕ)) =
            Multiset.card (m : Multiset ℕ) :=
          Multiset.sum_count_eq_card (Finset.mem_sym_iff.mp hm)
        _ = r := m.property
    _ = r * (B.sym r).card := by
      simp [Nat.mul_comm]

/-- A multiset sum expands as the count-weighted sum over any finset
containing its elements. -/
lemma symSum_eq_count_sum (B : Finset ℕ) {r : ℕ} (m : Sym ℕ r)
    (hm : m ∈ B.sym r) :
    Depth5Bands.symSum m =
      ∑ b ∈ B, Multiset.count b (m : Multiset ℕ) * b := by
  classical
  have hmem : ∀ a ∈ (m : Multiset ℕ), a ∈ B := Finset.mem_sym_iff.mp hm
  have hsubset : (∑ a ∈ (m : Multiset ℕ).toFinset,
        Multiset.count a (m : Multiset ℕ) • a) =
      ∑ a ∈ B, Multiset.count a (m : Multiset ℕ) • a := by
    refine Finset.sum_subset ?_ ?_
    · intro a ha
      exact hmem a (Multiset.mem_toFinset.mp ha)
    · intro a _haB ha_not
      have hcount0 : Multiset.count a (m : Multiset ℕ) = 0 := by
        rw [Multiset.count_eq_zero]
        intro ha
        exact ha_not (Multiset.mem_toFinset.mpr ha)
      simp [hcount0]
  have hmain : (m : Multiset ℕ).sum =
      ∑ a ∈ B, Multiset.count a (m : Multiset ℕ) • a := by
    rw [Finset.sum_multiset_count]
    exact hsubset
  unfold Depth5Bands.symSum
  simpa [nsmul_eq_mul] using hmain

/-- The sum of all symmetric-power sums is the occurrence-weighted sum over
the ground finset. -/
lemma sum_symSum_eq_occurrence (B : Finset ℕ) (r : ℕ) :
    (∑ m ∈ B.sym r, Depth5Bands.symSum m) =
      ∑ b ∈ B, occurrenceTotal B r b * b := by
  classical
  calc
    (∑ m ∈ B.sym r, Depth5Bands.symSum m) =
        ∑ m ∈ B.sym r, ∑ b ∈ B, Multiset.count b (m : Multiset ℕ) * b := by
      apply Finset.sum_congr rfl
      intro m hm
      exact symSum_eq_count_sum B m hm
    _ = ∑ b ∈ B, ∑ m ∈ B.sym r, Multiset.count b (m : Multiset ℕ) * b := by
      rw [Finset.sum_comm]
    _ = ∑ b ∈ B, occurrenceTotal B r b * b := by
      apply Finset.sum_congr rfl
      intro b _hb
      unfold occurrenceTotal
      rw [Finset.sum_mul]

/-- Division-free symmetric-power incidence identity. -/
lemma card_mul_sum_symSum (B : Finset ℕ) (r : ℕ) :
    B.card * (∑ m ∈ B.sym r, Depth5Bands.symSum m) =
      r * (B.sym r).card * (∑ b ∈ B, b) := by
  classical
  have hcard_occ : ∀ b ∈ B, B.card * occurrenceTotal B r b =
      r * (B.sym r).card := by
    intro b hb
    calc
      B.card * occurrenceTotal B r b = ∑ a ∈ B, occurrenceTotal B r b := by simp
      _ = ∑ a ∈ B, occurrenceTotal B r a := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [occurrenceTotal_congr B hb ha r]
      _ = r * (B.sym r).card := sum_occurrenceTotal B r
  calc
    B.card * (∑ m ∈ B.sym r, Depth5Bands.symSum m) =
        B.card * (∑ b ∈ B, occurrenceTotal B r b * b) := by
      rw [sum_symSum_eq_occurrence]
    _ = ∑ b ∈ B, (B.card * occurrenceTotal B r b) * b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _hb
      ring
    _ = ∑ b ∈ B, (r * (B.sym r).card) * b := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [hcard_occ b hb]
    _ = r * (B.sym r).card * (∑ b ∈ B, b) := by
      rw [Finset.mul_sum]

/-- Pointwise lower bounds on every symmetric-power sum give a lower bound
on their total. -/
lemma lower_mul_card_le_sum_symSum (B : Finset ℕ) (r a : ℕ)
    (h : ∀ m ∈ B.sym r, a ≤ Depth5Bands.symSum m) :
    (B.sym r).card * a ≤ ∑ m ∈ B.sym r, Depth5Bands.symSum m := by
  calc
    (B.sym r).card * a = ∑ _m ∈ B.sym r, a := by simp [Nat.mul_comm]
    _ ≤ ∑ m ∈ B.sym r, Depth5Bands.symSum m := by
      exact Finset.sum_le_sum h

/-- If every symmetric-power sum is strictly below `a`, their total is
strictly below `card * a`. -/
lemma sum_symSum_lt_mul_card (B : Finset ℕ) (r a : ℕ)
    (hne : B.Nonempty) (h : ∀ m ∈ B.sym r, Depth5Bands.symSum m < a) :
    (∑ m ∈ B.sym r, Depth5Bands.symSum m) < (B.sym r).card * a := by
  have hsyne : (B.sym r).Nonempty := hne.sym r
  calc
    (∑ m ∈ B.sym r, Depth5Bands.symSum m) < ∑ _m ∈ B.sym r, a := by
      exact Finset.sum_lt_sum_of_nonempty hsyne h
    _ = (B.sym r).card * a := by simp [Nat.mul_comm]



/-- An exact stratum over `Pleft` is contained in the exact sumset over
`Pleft.erase mult`: no Apéry representation can use the multiplicity. -/
lemma gStratum_subset_sumExact_erase (S : NS) (hq : 2 ≤ S.q)
    {j r : ℕ} (hr : 1 ≤ r) :
    Depth5Gen.gStratum S S.Pleft j r ⊆
      Section5.sumExact (S.Pleft.erase S.mult) r := by
  classical
  intro x hx
  rcases Depth5Gen.mem_gStratum.mp hx with ⟨hxa, hexact, -⟩
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hap := Xlevel_isApery hxX
  have hxge : r * S.mult ≤ x := Section5.sumExact_ge
    (Depth5Gen.Pleft_ge_mult S) hexact
  have hmx : S.mult ≤ x := by
    have hle : S.mult ≤ r * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hr
    omega
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hsub
    rcases hap.2 with hlt | hnot
    · omega
    · exact hnot hsub.2
  exact Section5.sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hexact hnot

/-- Full-cardinality stratum: the exact sumset is the stratum and `symSum`
is injective on the whole symmetric power. -/
lemma full_stratum_of_gbeta_eq (S : NS) (hq : 2 ≤ S.q)
    {j r : ℕ} (hr : 1 ≤ r)
    (hfull : Depth5Gen.gbeta S S.Pleft j r =
      (S.Pleft.card + r - 2).choose r) :
    Section5.sumExact (S.Pleft.erase S.mult) r =
        Depth5Gen.gStratum S S.Pleft j r ∧
      Set.InjOn Depth5Bands.symSum
      (↑((S.Pleft.erase S.mult).sym r) : Set (Sym ℕ r)) := by
  classical
  let B : Finset ℕ := S.Pleft.erase S.mult
  have hmP : S.mult ∈ S.Pleft :=
    GeneralProfileBands.mult_mem_Pleft_gen hq
  have hn : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
  have herase : B.card = S.Pleft.card - 1 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem hmP]
  have hsub : Depth5Gen.gStratum S S.Pleft j r ⊆ Section5.sumExact B r :=
    gStratum_subset_sumExact_erase S hq hr
  have hsymcard : (B.sym r).card = (S.Pleft.card + r - 2).choose r := by
    rw [Depth5Bands.card_sym, herase]
    congr 1
    omega
  have hstrat_sym : (Depth5Gen.gStratum S S.Pleft j r).card = (B.sym r).card := by
    rw [hsymcard]
    exact hfull
  have hcard_le₁ : (Depth5Gen.gStratum S S.Pleft j r).card ≤
      (Section5.sumExact B r).card := Finset.card_le_card hsub
  have hcard_le₂ : (Section5.sumExact B r).card ≤ (B.sym r).card := by
    rw [Depth5Bands.sumExact_eq_image_symSum]
    exact Finset.card_image_le
  have hsumcard : (Section5.sumExact B r).card = (B.sym r).card :=
    le_antisymm hcard_le₂ (by omega)
  have heq : Depth5Gen.gStratum S S.Pleft j r = Section5.sumExact B r :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hinj : Set.InjOn Depth5Bands.symSum (↑(B.sym r) : Set (Sym ℕ r)) := by
    apply Finset.injOn_of_card_image_eq
    rw [← Depth5Bands.sumExact_eq_image_symSum]
    exact hsumcard
  exact ⟨heq.symm, hinj⟩

/-- Every multiset sum in a full stratum lies in the corresponding Apéry
level. -/
lemma symSum_mem_aperyLevel_of_full (S : NS) (hq : 2 ≤ S.q)
    {j r : ℕ} (hr : 1 ≤ r)
    (hfull : Depth5Gen.gbeta S S.Pleft j r =
      (S.Pleft.card + r - 2).choose r)
    {m : Sym ℕ r} (hm : m ∈ (S.Pleft.erase S.mult).sym r) :
    Depth5Bands.symSum m ∈ Depth5Bands.aperyLevel S j := by
  obtain ⟨heq, _hinj⟩ := full_stratum_of_gbeta_eq S hq hr hfull
  have hx : Depth5Bands.symSum m ∈
      Section5.sumExact (S.Pleft.erase S.mult) r := by
    rw [Depth5Bands.sumExact_eq_image_symSum]
    exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
  rw [heq] at hx
  exact Depth5Gen.gStratum_subset_aperyLevel hx

/-- Every multiset sum in a full stratum lies in the corresponding `Xlevel`. -/
lemma symSum_mem_Xlevel_of_full (S : NS) (hq : 2 ≤ S.q)
    {j r : ℕ} (hr : 1 ≤ r)
    (hfull : Depth5Gen.gbeta S S.Pleft j r =
      (S.Pleft.card + r - 2).choose r)
    {m : Sym ℕ r} (hm : m ∈ (S.Pleft.erase S.mult).sym r) :
    Depth5Bands.symSum m ∈ S.Xlevel j := by
  exact Depth5Bands.aperyLevel_subset_Xlevel S j
    (symSum_mem_aperyLevel_of_full S hq hr hfull hm)


/-- **Theorem `thm:concentratedrho0`**: a concentrated equality at zero shift
is impossible at depth at least five. -/
theorem thm_concentratedrho0 (S : NS) (hq : 5 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 2 ≤ S.Pleft.card) (hrho : S.rho = 0) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  classical
  have hband := (Paper8.thm_equality S (by omega) hconc hn).1
  rw [hrho] at hband
  simp at hband
  by_contra hnot
  push_neg at hnot
  have heq : S.W0 = Bq S.q S.Pleft.card := by omega
  have heqSub : S.W0 - (S.rho : ℤ) = Bq S.q S.Pleft.card := by
    rw [hrho]
    simpa using heq
  have hE := lem_eqextremal S hq hconc hn heqSub
  let B : Finset ℕ := S.Pleft.erase S.mult
  have hmP : S.mult ∈ S.Pleft :=
    GeneralProfileBands.mult_mem_Pleft_gen (by omega)
  have herase : B.card = S.Pleft.card - 1 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem hmP]
  have hBcard : 0 < B.card := by rw [herase]; omega
  have hBne : B.Nonempty := Finset.card_pos.mp hBcard
  have hsymcard (r : ℕ) : (B.sym r).card = GeneralProfileBands.gB S.Pleft.card r := by
    rw [Depth5Bands.card_sym, herase]
    unfold GeneralProfileBands.gB
    congr 1
    omega
  have hfull2 : Depth5Gen.gbeta S S.Pleft 3 2 =
      (S.Pleft.card + 2 - 2).choose 2 := by
    exact gbeta_three_two_of_eqextremal S hq hn hE
  have hfullTop : Depth5Gen.gbeta S S.Pleft S.q (S.q - 1) =
      (S.Pleft.card + (S.q - 1) - 2).choose (S.q - 1) := by
    exact gbeta_top_pred_of_eqextremal S hq hn hE
  have hterm2 : ∀ m ∈ B.sym 2, 3 * S.mult ≤ Depth5Bands.symSum m := by
    intro m hm
    have hx := symSum_mem_Xlevel_of_full S (by omega) (j := 3) (r := 2)
      (by omega) hfull2 hm
    have hlev := ((S.mem_Xlevel).1 hx).2.1
    rw [hrho] at hlev
    simpa using hlev
  have hlowerSum := lower_mul_card_le_sum_symSum B 2 (3 * S.mult) hterm2
  have hlowerMul := Nat.mul_le_mul_left B.card hlowerSum
  rw [card_mul_sum_symSum B 2] at hlowerMul
  have hfactorLow : (B.sym 2).card * (3 * B.card * S.mult) ≤
      (B.sym 2).card * (2 * ∑ b ∈ B, b) := by
    convert hlowerMul using 1 <;> ring
  have hM2 : 0 < (B.sym 2).card := Finset.card_pos.mpr (hBne.sym 2)
  have hLow : 3 * B.card * S.mult ≤ 2 * ∑ b ∈ B, b :=
    Nat.le_of_mul_le_mul_left hfactorLow hM2
  have htermTop : ∀ m ∈ B.sym (S.q - 1),
      Depth5Bands.symSum m < (S.q + 1) * S.mult := by
    intro m hm
    have hx := symSum_mem_Xlevel_of_full S (by omega) (j := S.q) (r := S.q - 1)
      (by omega) hfullTop hm
    have hlev := ((S.mem_Xlevel).1 hx).2.2
    rw [hrho] at hlev
    simpa using hlev
  have hupperSum := sum_symSum_lt_mul_card B (S.q - 1) ((S.q + 1) * S.mult)
    hBne htermTop
  have hupperMul := (Nat.mul_lt_mul_left hBcard).2 hupperSum
  rw [card_mul_sum_symSum B (S.q - 1)] at hupperMul
  have hMT : 0 < (B.sym (S.q - 1)).card :=
    Finset.card_pos.mpr (hBne.sym (S.q - 1))
  have hfactorTop : (B.sym (S.q - 1)).card *
        ((S.q - 1) * ∑ b ∈ B, b) <
      (B.sym (S.q - 1)).card * (B.card * ((S.q + 1) * S.mult)) := by
    convert hupperMul using 1 <;> ring
  have hTop : (S.q - 1) * (∑ b ∈ B, b) < B.card * ((S.q + 1) * S.mult) :=
    (Nat.mul_lt_mul_left hMT).mp hfactorTop
  have hmulLow := Nat.mul_le_mul_left (S.q - 1) hLow
  have hmulTop := (Nat.mul_lt_mul_left (by omega : 0 < 2)).2 hTop
  have hchain : (S.q - 1) * (3 * B.card * S.mult) <
      2 * (B.card * ((S.q + 1) * S.mult)) := by
    calc
      (S.q - 1) * (3 * B.card * S.mult) ≤
          (S.q - 1) * (2 * ∑ b ∈ B, b) := hmulLow
      _ = 2 * ((S.q - 1) * ∑ b ∈ B, b) := by ring
      _ < 2 * (B.card * ((S.q + 1) * S.mult)) := hmulTop
  have hfactor : (B.card * S.mult) * (3 * (S.q - 1)) <
      (B.card * S.mult) * (2 * (S.q + 1)) := by
    convert hchain using 1 <;> ring
  have harith := (Nat.mul_lt_mul_left (Nat.mul_pos hBcard S.mult_pos)).mp hfactor
  omega

/-- **Corollary `cor:concentratedstrict`**: the concentrated corrected bound
is strict at every depth at least five, including zero shift. -/
theorem cor_concentratedstrict (S : NS) (hq : 5 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 2 ≤ S.Pleft.card) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  by_cases hrho : S.rho = 0
  · exact thm_concentratedrho0 S hq hconc hn hrho
  · have hband := (Paper8.thm_equality S (by omega) hconc hn).1
    have hrho1 : 1 ≤ S.rho := by omega
    have hrhoZ : (1 : ℤ) ≤ (S.rho : ℤ) := by exact_mod_cast hrho1
    linarith


end NumericalSemigroup.Paper11
