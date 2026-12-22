import NumericalSemigroup.MacaulayReal.Lemma57

/-!
# The boundary estimate for Lemma 5.7

For `r ≥ 2`, `w ∈ [r-2, r-1]` and `u₀ ≥ r-1` with `C(u₀,r) = C(w,r-1)` we have
`C(u₀,r-1) - 1 ≤ C(w,r-2)`.  This is the case `w < r-1` in Lovász's Lemma 5.7.
-/

set_option maxHeartbeats 1000000

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose realChoose_zero realChoose_one realChoose_two)

lemma boundary_ineq_r2 {w u0 : ℝ} (hu0 : 1 ≤ u0)
    (heq : realChoose u0 2 = realChoose w 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    realChoose u0 1 - 1 ≤ realChoose w 0 := by
  simp only [realChoose_one, realChoose_zero, realChoose_two] at heq ⊢
  have hu02 : u0 ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hprod : 2 * (u0 - 1) < u0 * (u0 - 1) :=
      mul_lt_mul_of_pos_right (by linarith : (2:ℝ) < u0) (by linarith : (0:ℝ) < u0 - 1)
    nlinarith
  linarith

lemma boundary_ineq {r : ℕ} (hr : 3 ≤ r) {w u0 : ℝ}
    (hw0 : (r : ℝ) - 2 ≤ w) (hw1 : w ≤ (r : ℝ) - 1)
    (hu0 : (r : ℝ) - 1 ≤ u0)
    (heq : realChoose u0 r = realChoose w (r - 1)) :
    realChoose u0 (r - 1) - 1 ≤ realChoose w (r - 2) := by
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hrm1 : 1 ≤ r - 1 := by omega
  have hrm2 : 1 ≤ r - 2 := by omega
  have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
  have hcast2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ r)]; norm_num
  set s : ℝ := u0 - ((r : ℝ) - 1) with hsdef
  set e : ℝ := w - ((r : ℝ) - 2) with hedef
  have hs0 : 0 ≤ s := by rw [hsdef]; linarith
  have he0 : 0 ≤ e := by rw [hedef]; linarith
  have he1 : e ≤ 1 := by rw [hedef]; linarith
  have hFr1 : realChoose ((r : ℝ) - 1) (r - 1) = 1 := by
    rw [← hcast1]; exact realChoose_self hrm1
  have hFr2 : realChoose ((r : ℝ) - 2) (r - 2) = 1 := by
    rw [← hcast2]; exact realChoose_self hrm2
  have hG0 : realChoose ((r : ℝ) - 1) r = 0 := realChoose_nat_sub_one_self hr1
  have hGr : realChoose (r : ℝ) r = 1 := realChoose_self hr1
  -- s ≤ 1
  have hFw_le : realChoose w (r - 1) ≤ 1 := by
    have h1 : realChoose w (r - 1) ≤ realChoose ((r : ℝ) - 1) (r - 1) := by
      refine (realChoose_monoOn hrm1) ?_ ?_ hw1
      · rw [Set.mem_Ici, hcast1]; linarith
      · rw [Set.mem_Ici, hcast1]; linarith
    rwa [hFr1] at h1
  have hs1 : s ≤ 1 := by
    have hu0le : u0 ≤ (r : ℝ) := by
      have h1 : realChoose u0 r ≤ realChoose (r : ℝ) r := by
        rw [heq, hGr]; exact hFw_le
      exact (realChoose_le_iff hr1 hu0 (by linarith : (r : ℝ) - 1 ≤ (r : ℝ))).mp h1
    rw [hsdef]; linarith
  -- degenerate case e = 0 (w = r-2)
  by_cases hezero : e = 0
  · have hw : w = (r : ℝ) - 2 := by rw [hedef] at hezero; linarith
    have hF0 : realChoose w (r - 1) = 0 := by
      have h : ((r - 2 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) - 1 := by
        rw [hcast1, hcast2]; ring
      rw [hw, ← hcast2, h]; exact realChoose_nat_sub_one_self hrm1
    have hu0eq : u0 = (r : ℝ) - 1 := by
      have h1 : realChoose u0 r = realChoose ((r : ℝ) - 1) r := by rw [heq, hF0, hG0]
      exact le_antisymm ((realChoose_le_iff hr1 hu0 le_rfl).mp (le_of_eq h1)) hu0
    have hHw : realChoose w (r - 2) = 1 := by
      rw [hw, ← hcast2]; exact realChoose_self hrm2
    have hFu0 : realChoose u0 (r - 1) = 1 := by rw [hu0eq, hFr1]
    rw [hFu0, hHw]; norm_num
  have hepos : 0 < e := lt_of_le_of_ne he0 (Ne.symm hezero)
  have hwgt : ((r - 1 : ℕ) : ℝ) - 1 < w := by
    rw [hcast1]; rw [hedef] at hepos; linarith
  -- ratio F(w) = e/(r-1) * H(w)
  have hratioF : realChoose w (r - 1) =
      e / ((r - 1 : ℕ) : ℝ) * realChoose w (r - 2) := by
    have h := realChoose_ratio (r := r - 1) hrm1 hwgt
    rw [hcast1] at h
    have h' : w - ((r : ℝ) - 2) = e := hedef.symm
    rw [show w - ((r : ℝ) - 1 - 1) = w - ((r : ℝ) - 2) by ring, h'] at h
    rw [← hcast1, show r - 1 - 1 = r - 2 by omega] at h
    exact h
  -- A(e) = (1 + e/(r-1)) B(e)
  have hAe : realChoose ((r : ℝ) - 1 + e) (r - 1) =
      (1 + e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by
    have hp := realChoose_pascal (x := w) (r := r - 1) hrm1
    -- C(w+1,r-1) = C(w,r-1) + C(w,r-2)
    have hwplus : w + 1 = (r : ℝ) - 1 + e := by rw [hedef]; ring
    rw [hwplus] at hp
    rw [hp, hratioF, show r - 1 - 1 = r - 2 by omega]
    ring
  -- B(e) bounds
  have hBpos : 0 < realChoose w (r - 2) := by
    have h : 0 < realChoose w (r - 2) := by
      refine realChoose_pos hrm2 ?_
      rw [hcast2]; linarith
    exact h
  have hBle : realChoose w (r - 2) ≤ (r : ℝ) - 1 := by
    have h1 : realChoose w (r - 2) ≤ realChoose ((r : ℝ) - 1) (r - 2) := by
      refine (realChoose_monoOn hrm2) ?_ ?_ (by linarith)
      · rw [Set.mem_Ici, hcast2]; linarith
      · rw [Set.mem_Ici, hcast2]; linarith
    have hval : realChoose ((r : ℝ) - 1) (r - 2) = (r : ℝ) - 1 := by
      have hx : ((r - 1 : ℕ) : ℝ) - 1 < (r : ℝ) - 1 := by
        rw [hcast1]; linarith
      have hrat := realChoose_ratio (r := r - 1) hrm1 (x := (r : ℝ) - 1) hx
      rw [hFr1] at hrat
      rw [hcast1] at hrat
      have hnum : ((r : ℝ) - 1) - ((r : ℝ) - 1 - 1) = 1 := by ring
      rw [hnum, show r - 1 - 1 = r - 2 by omega] at hrat
      have hrne : (r : ℝ) - 1 ≠ 0 := by linarith
      field_simp at hrat
      linarith
    rwa [hval] at h1
  -- s ≥ e: suppose s < e
  have hse : e ≤ s := by
    by_contra hlt
    push Not at hlt
    -- equation (s/r) A(s) = (e/(r-1)) B
    have hsgt : 0 < s := by
      rcases lt_or_eq_of_le hs0 with h | h
      · exact h
      · exfalso
        have hu0eq : u0 = (r : ℝ) - 1 := by rw [hsdef] at h; linarith
        have hFw0 : realChoose w (r - 1) = 0 := by rw [← heq, hu0eq, hG0]
        have hwgt' : ((r - 1 : ℕ) : ℝ) - 1 < w := by
          rw [hcast1]; rw [hedef] at hepos; linarith
        have hpos := realChoose_pos hrm1 hwgt'
        linarith
    have hu0gt : (r : ℝ) - 1 < u0 := by rw [hsdef] at hsgt; linarith
    have hratioG : realChoose u0 r =
        s / (r : ℝ) * realChoose u0 (r - 1) := by
      have h := realChoose_ratio (r := r) hr1 hu0gt
      simpa [hsdef] using h
    have hAs : realChoose u0 (r - 1) < realChoose ((r : ℝ) - 1 + e) (r - 1) := by
      refine (realChoose_strictMonoOn hrm1) ?_ ?_ ?_
      · rw [Set.mem_Ici, hcast1]; rw [hsdef] at hsgt; linarith
      · rw [Set.mem_Ici, hcast1]; linarith
      · rw [hsdef] at hlt
        linarith
    have hstep : (s / (r : ℝ)) * realChoose u0 (r - 1) <
        (e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by
      calc (s / (r : ℝ)) * realChoose u0 (r - 1)
          < (s / (r : ℝ)) * realChoose ((r : ℝ) - 1 + e) (r - 1) := by
            have hsdiv : 0 < s / (r : ℝ) := by positivity
            exact mul_lt_mul_of_pos_left hAs hsdiv
        _ = (s / (r : ℝ)) * (1 + e / ((r - 1 : ℕ) : ℝ)) *
              realChoose w (r - 2) := by rw [hAe]; ring
        _ < (e / (r : ℝ)) * (1 + e / ((r - 1 : ℕ) : ℝ)) *
              realChoose w (r - 2) := by
            have hcoef : 0 < (1 + e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by
              have h1 : 0 < 1 + e / ((r - 1 : ℕ) : ℝ) := by positivity
              positivity
            have hlt' : s / (r : ℝ) < e / (r : ℝ) := by
              have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
              exact div_lt_div_of_pos_right hlt hrpos
            nlinarith [hlt', hcoef]
        _ ≤ (e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by
            have hcoef2 : 0 ≤ (e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by
              have : 0 ≤ e / ((r - 1 : ℕ) : ℝ) := by positivity
              positivity
            -- need (1 + e/(r-1))/r ≤ 1/(r-1)
            have hle : (1 + e / ((r - 1 : ℕ) : ℝ)) / (r : ℝ) ≤
                1 / ((r - 1 : ℕ) : ℝ) := by
              rw [hcast1]
              have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
              have hrmpos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
              rw [div_le_div_iff₀ hrpos hrmpos]
              have hmul : (1 + e / ((r : ℝ) - 1)) * ((r : ℝ) - 1) = ((r : ℝ) - 1) + e := by
                field_simp
              rw [hmul]
              linarith
            calc (e / (r : ℝ)) * (1 + e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2)
                = e * ((1 + e / ((r - 1 : ℕ) : ℝ)) / (r : ℝ)) * realChoose w (r - 2) := by
                  ring
              _ ≤ e * (1 / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by
                  gcongr
              _ = (e / ((r - 1 : ℕ) : ℝ)) * realChoose w (r - 2) := by ring
    rw [← hratioG, heq, hratioF] at hstep
    linarith
  -- Now s ≥ e > 0, so s > 0 and ratio for G applies
  have hspos : 0 < s := lt_of_lt_of_le hepos hse
  have hu0gt : (r : ℝ) - 1 < u0 := by rw [hsdef] at hspos; linarith
  have hratioG : realChoose u0 r = s / (r : ℝ) * realChoose u0 (r - 1) := by
    have h := realChoose_ratio (r := r) hr1 hu0gt
    simpa [hsdef] using h
  -- equation: A(s) * (s/r) = e/(r-1) * B
  have heqAB : s / (r : ℝ) * realChoose u0 (r - 1) =
      e / ((r - 1 : ℕ) : ℝ) * realChoose w (r - 2) := by
    rw [← hratioG, heq, hratioF]
  -- μ = s(r-1)/(r e)
  set mu : ℝ := s * ((r - 1 : ℕ) : ℝ) / ((r : ℝ) * e) with hmudef
  have hmu_ge : ((r : ℝ) - 1) / (r : ℝ) ≤ mu := by
    rw [hmudef, hcast1]
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hepos' : 0 < e := hepos
    rw [div_le_div_iff₀ hrpos (mul_pos hrpos hepos')]
    have : e * ((r : ℝ) - 1) ≤ s * ((r : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hse (by linarith)
    nlinarith
  have hA_eq : realChoose u0 (r - 1) = realChoose w (r - 2) / mu := by
    have hmu_pos : 0 < mu := by
      rw [hmudef]
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have : 0 < ((r - 1 : ℕ) : ℝ) := by rw [hcast1]; linarith
      positivity
    have hsne : s ≠ 0 := hspos.ne'
    have hene : e ≠ 0 := hepos.ne'
    have hrne : (r : ℝ) ≠ 0 := by positivity
    have hrmne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by rw [hcast1]; linarith
    rw [hmudef]
    field_simp [hsne, hene, hrne, hrmne] at heqAB ⊢
    nlinarith [heqAB]
  -- conclude A - 1 ≤ B
  by_cases hmu1 : 1 ≤ mu
  · have hAle : realChoose u0 (r - 1) ≤ realChoose w (r - 2) := by
      rw [hA_eq]
      exact div_le_self (le_of_lt hBpos) hmu1
    linarith
  · have hmu_lt : mu < 1 := lt_of_not_ge hmu1
    have hBge1 : 1 ≤ realChoose w (r - 2) := by
      have h1 : realChoose ((r : ℝ) - 2) (r - 2) = 1 := hFr2
      have hle : realChoose ((r : ℝ) - 2) (r - 2) ≤ realChoose w (r - 2) := by
        refine (realChoose_monoOn hrm2) ?_ ?_ (by linarith)
        · rw [Set.mem_Ici, hcast2]; linarith
        · rw [Set.mem_Ici, hcast2]; linarith
      rwa [h1] at hle
    have hkey : realChoose w (r - 2) * (1 - mu) ≤ mu := by
      have h1mu : 1 - mu ≤ 1 / (r : ℝ) := by
        have := hmu_ge
        have : 1 - mu ≤ 1 - ((r : ℝ) - 1) / (r : ℝ) := by linarith
        have heq1 : 1 - ((r : ℝ) - 1) / (r : ℝ) = 1 / (r : ℝ) := by
          field_simp
          ring
        linarith
      have hBle' : realChoose w (r - 2) ≤ (r : ℝ) - 1 := hBle
      have hmu_ge' : ((r : ℝ) - 1) / (r : ℝ) ≤ mu := hmu_ge
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      have h1 : realChoose w (r - 2) * (1 - mu) ≤ ((r : ℝ) - 1) * (1 / (r : ℝ)) := by
        calc realChoose w (r - 2) * (1 - mu)
            ≤ ((r : ℝ) - 1) * (1 - mu) := by
              exact mul_le_mul_of_nonneg_right hBle' (by linarith)
          _ ≤ ((r : ℝ) - 1) * (1 / (r : ℝ)) := by
              exact mul_le_mul_of_nonneg_left h1mu (by linarith)
      have h2 : ((r : ℝ) - 1) * (1 / (r : ℝ)) = ((r : ℝ) - 1) / (r : ℝ) := by ring
      linarith
    have hfin : realChoose w (r - 2) / mu - 1 ≤ realChoose w (r - 2) := by
      have hmupos : 0 < mu := by
        rw [hmudef]
        have : 0 < ((r - 1 : ℕ) : ℝ) := by rw [hcast1]; linarith
        have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
        positivity
      rw [div_sub_one (ne_of_gt hmupos)]
      rw [div_le_iff₀ hmupos]
      nlinarith
    rw [hA_eq]
    exact hfin

end MacaulayReal
