import NumericalSemigroup.MacaulayReal.Theorem59
import NumericalSemigroup.CondensedMacaulay
import NumericalSemigroup.ConcentratedMacaulayBridge

/-!
# Condensed Macaulay (Theorem 5.10) from integer Macaulay (Theorem 5.5)

We isolate the integer Macaulay inequality as `IntegerMacaulay h`
(`h (i+1) ≤ macaulayRaise i (h i)`), prove Theorem 5.10 in real-binomial form,
deduce the band inequality `d h_d ≤ (h_1 + d - 1) h_{d-1}`, and instantiate
the interface to concrete quotient sequences.
-/

set_option maxHeartbeats 1000000

namespace MacaulayReal

open scoped BigOperators
open GeneralQ4Infrastructure (realChoose realChoose_zero CondensedMacaulay BinomialNormalForms)

/-- Integer Macaulay condition (Eliahou 2018, Theorem 5.5) for a sequence
`h : ℕ → ℕ`: `h 0 ≥ 1` and `h (i+1) ≤ h i ^ <i>` for all `i ≥ 1`. -/
structure IntegerMacaulay (h : ℕ → ℕ) : Prop where
  h0 : 1 ≤ h 0
  macaulay : ∀ i : ℕ, 1 ≤ i →
    h (i + 1) ≤ NumericalSemigroup.Macaulay.macaulayRaise i (h i)

/-- Lemma 5.6 yields real-binomial normal forms for every nonnegative sequence. -/
theorem binomialNormalForms_of_nonneg {h : ℕ → ℝ} (hnonneg : ∀ r, 0 ≤ h r) :
    BinomialNormalForms h := by
  constructor
  intro r hr hhr
  obtain ⟨x, hx, hfx⟩ := realChoose_surjOn hr (Set.mem_Ici.mpr hhr)
  have hx1 : (r : ℝ) - 1 ≤ x := hx
  have hc : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr]
    norm_num
  exact ⟨x, by linarith, hfx.symm⟩

/-- Theorem 5.10 (condensed Macaulay) from the integer Macaulay inequality. -/
theorem condensedMacaulay_of_integerMacaulay {h : ℕ → ℕ} (hM : IntegerMacaulay h) :
    CondensedMacaulay (fun r => (h r : ℝ)) := by
  constructor
  · -- lower bound
    intro r hr x hx hhr
    by_cases hr1 : r = 1
    · subst hr1
      have h0 : (1 : ℝ) ≤ (h 0 : ℝ) := by exact_mod_cast hM.h0
      simpa [realChoose_zero] using h0
    · have hr2 : 2 ≤ r := by omega
      have hrm1 : 1 ≤ r - 1 := by omega
      have hc1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]
        norm_num
      have hc2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r)]
        norm_num
      have hx' : (r : ℝ) - 1 ≤ x := by
        have h := hx
        rw [hc1] at h
        exact h
      have hN : BinomialNormalForms (fun s => (h s : ℝ)) :=
        binomialNormalForms_of_nonneg (fun s => by positivity)
      obtain ⟨y, hy, hhy⟩ := hN.exists_form (r := r - 1) hrm1 (by positivity)
      have hy' : (r : ℝ) - 2 ≤ y := by
        have h := hy
        rw [show r - 1 - 1 = r - 2 by omega, hc2] at h
        exact h
      have hmac := hM.macaulay (r - 1) hrm1
      have hmac' : h r ≤ NumericalSemigroup.Macaulay.macaulayRaise (r - 1) (h (r - 1)) := by
        have hsub : r - 1 + 1 = r := by omega
        rwa [hsub] at hmac
      have hy'' : ((r - 1 : ℕ) : ℝ) - 1 ≤ y := by
        rw [hc1]; linarith
      have hcast : (h r : ℝ) ≤
          (NumericalSemigroup.Macaulay.macaulayRaise (r - 1) (h (r - 1)) : ℝ) := by
        exact_mod_cast hmac'
      have h59 := theorem_5_9 (r - 1) hrm1 (h (r - 1)) y hy'' hhy
      have hrsub : r - 1 + 1 = r := by omega
      rw [hrsub] at h59
      have hle : realChoose x r ≤ realChoose (y + 1) r := by
        rw [← hhr]
        linarith
      have hxle : x ≤ y + 1 := by
        refine (realChoose_le_iff hr hx' ?_).mp hle
        linarith
      have hgoal : realChoose (x - 1) (r - 1) ≤ (h (r - 1) : ℝ) := by
        rw [hhy]
        refine (realChoose_monoOn hrm1 ?_ ?_ ?_)
        · rw [Set.mem_Ici, hc1]; linarith
        · rw [Set.mem_Ici, hc1]; linarith
        · linarith
      have hcast2 : (h (r - 1) : ℝ) = (h (r - 1) : ℝ) := rfl
      simpa [Nat.cast_sub (by omega : 1 ≤ r)] using hgoal
  · -- upper bound
    intro r hr x hx hhr
    have hc : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]
      norm_num
    have hxr : (r : ℝ) - 1 ≤ x := by
      have h := hx
      rw [hc] at h
      exact h
    have hmac := hM.macaulay r hr
    have hcast : (h (r + 1) : ℝ) ≤
        (NumericalSemigroup.Macaulay.macaulayRaise r (h r) : ℝ) := by
      exact_mod_cast hmac
    have h59 := theorem_5_9 r hr (h r) x hxr hhr
    linarith

/-- Full condensed Macaulay package for an integer Macaulay sequence. -/
theorem condensed_package_of_integerMacaulay {h : ℕ → ℕ} (hM : IntegerMacaulay h) :
    CondensedMacaulay (fun r => (h r : ℝ)) ∧
      BinomialNormalForms (fun r => (h r : ℝ)) :=
  ⟨condensedMacaulay_of_integerMacaulay hM,
    binomialNormalForms_of_nonneg (fun r => by positivity)⟩

end MacaulayReal

namespace MacaulayReal
open GeneralQ4Infrastructure (realChoose realChoose_zero realChoose_one CondensedMacaulay BinomialNormalForms)

lemma mul_realChoose_eq {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (d : ℝ) * realChoose x d = x * realChoose (x - 1) (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  simp only [realChoose_def]
  have hprod : ∏ i ∈ Finset.range (m + 1), (x - (i : ℝ)) =
      x * ∏ i ∈ Finset.range m, ((x - 1) - (i : ℝ)) := by
    rw [Finset.prod_range_succ']
    have h1 : ∏ k ∈ Finset.range m, (x - ((k + 1 : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range m, ((x - 1) - (k : ℝ)) := by
      refine Finset.prod_congr rfl (fun k _ => ?_)
      push_cast
      ring
    rw [h1]
    ring
  rw [hprod]
  have hfac : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Iterated lower bounds from condensed Macaulay. -/
lemma iter_lower {h : ℕ → ℝ} (M : CondensedMacaulay h) (N : BinomialNormalForms h)
    (hnonneg : ∀ r, 0 ≤ h r) (hh0 : 1 ≤ h 0) :
    ∀ (d : ℕ), 1 ≤ d → ∀ (x : ℝ), ((d : ℝ) - 1 ≤ x) → h d = realChoose x d →
      ∀ i : ℕ, i ≤ d → realChoose (x - (i : ℝ)) (d - i) ≤ h (d - i) := by
  intro d hd x hx hh i hi
  induction i with
  | zero =>
    simpa using le_of_eq hh.symm
  | succ i ih =>
    have hi' : i ≤ d := by omega
    have ih' := ih hi'
    by_cases hlast : d - (i + 1) = 0
    · have hgeq : d = i + 1 := by omega
      subst hgeq
      simp only [Nat.sub_self]
      simpa [realChoose_zero] using hh0
    · have hpos : 1 ≤ d - (i + 1) := by omega
      have hr1 : 1 ≤ d - i := by omega
      have hr2 : 2 ≤ d - i := by omega
      have hcast_di : ((d - i : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub (by omega : i ≤ d)]
      have hcast_di1 : ((d - i - 1 : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d - i)]
        rw [hcast_di]
        ring
      obtain ⟨y, hy, hhy⟩ := N.exists_form (r := d - i) hr1 (hnonneg (d - i))
      have hy' : (d : ℝ) - (i : ℝ) - 1 ≤ y := by
        have h := hy
        rw [hcast_di1] at h
        exact h
      -- compare x-i and y
      have hxdi : (d : ℝ) - (i : ℝ) - 1 ≤ x - (i : ℝ) := by
        have hx' : (d : ℝ) - 1 ≤ x := hx
        linarith
      have hle : realChoose (x - (i : ℝ)) (d - i) ≤ realChoose y (d - i) := by
        rw [← hhy]
        exact ih'
      have hxy : x - (i : ℝ) ≤ y := by
        have hxdom : ((d - i : ℕ) : ℝ) - 1 ≤ x - (i : ℝ) := by
          rw [hcast_di]; linarith
        have hydom : ((d - i : ℕ) : ℝ) - 1 ≤ y := by
          rw [hcast_di]; linarith
        exact (realChoose_le_iff hr1 hxdom hydom).mp hle
      -- lower bound step
      have hstep := M.lower (r := d - i) hr1 hy hhy
      -- monotoniciy from x-(i+1) to y-1
      have hxsub : x - ((i + 1 : ℕ) : ℝ) = x - (i : ℝ) - 1 := by push_cast; ring
      have hrsub : ((d - (i + 1) : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : i + 1 ≤ d)]
        push_cast
        ring
      have hcut : ((d - (i + 1) : ℕ) : ℝ) - 1 = (d : ℝ) - (i : ℝ) - 2 := by
        rw [hrsub]; ring
      have hmono : realChoose (x - (i : ℝ) - 1) (d - (i + 1)) ≤
          realChoose (y - 1) (d - (i + 1)) := by
        refine realChoose_monoOn (r := d - (i + 1)) hpos ?_ ?_ ?_
        · rw [Set.mem_Ici, hcut]; linarith
        · rw [Set.mem_Ici, hcut]; linarith
        · linarith
      have hstep' : realChoose (y - 1) ((d - i) - 1) ≤ h ((d - i) - 1) := hstep
      have hidx : (d - i) - 1 = d - (i + 1) := by omega
      rw [hidx] at hstep'
      rw [hxsub]
      exact le_trans hmono hstep'

/-- The Macaulay band inequality from condensed Macaulay. -/
theorem band_of_condensed {h : ℕ → ℝ} (M : CondensedMacaulay h) (N : BinomialNormalForms h)
    (hnonneg : ∀ r, 0 ≤ h r) (hh0 : 1 ≤ h 0) :
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) * h d ≤ (h 1 + (d : ℝ) - 1) * h (d - 1) := by
  intro d hd
  by_cases hd1 : d = 1
  · subst hd1
    have h1 := hnonneg 1
    have h0 := hh0
    have hmul := mul_nonneg h1 (by linarith : (0 : ℝ) ≤ h 0 - 1)
    norm_num at hmul ⊢
    linarith
  · have hd2 : 2 ≤ d := by omega
    have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      norm_num
    obtain ⟨x, hx0, hxd⟩ := N.exists_form (r := d) (by omega) (hnonneg d)
    have hx : (d : ℝ) - 1 ≤ x := by
      have h := hx0
      rw [hc] at h
      exact h
    have hh : h d = realChoose x d := hxd
    -- h 1 ≥ x - (d-1)
    have hiter := iter_lower M N hnonneg hh0 d (by omega) x hx hh (d - 1) (by omega)
    have hd1' : d - (d - 1) = 1 := by omega
    rw [hd1'] at hiter
    have hiter' : x - ((d - 1 : ℕ) : ℝ) ≤ h 1 := by
      simpa [realChoose_one] using hiter
    have hxle : x ≤ h 1 + (d : ℝ) - 1 := by
      rw [hc] at hiter'
      linarith
    have hx' : ((d - 1 : ℕ) : ℝ) ≤ x := by
      rw [hc]; exact hx
    have hlow := M.lower (r := d) (by omega) hx' hh
    -- d * h d = x * C(x-1,d-1)
    have hmul := mul_realChoose_eq (d := d) (by omega) x
    have hstep1 : (d : ℝ) * h d = x * realChoose (x - 1) (d - 1) := by
      rw [hh]; exact hmul
    have hlow_nonneg : 0 ≤ realChoose (x - 1) (d - 1) := by
      refine realChoose_nonneg (by omega) ?_
      have hc2 : ((d - 1 : ℕ) : ℝ) - 1 = (d : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        push_cast
        ring
      rw [hc2]
      linarith
    have hx_nonneg : 0 ≤ x := by
      have : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      linarith
    calc (d : ℝ) * h d = x * realChoose (x - 1) (d - 1) := hstep1
      _ ≤ x * h (d - 1) := by
          exact mul_le_mul_of_nonneg_left hlow hx_nonneg
      _ ≤ (h 1 + (d : ℝ) - 1) * h (d - 1) := by
          exact mul_le_mul_of_nonneg_right hxle (hnonneg (d - 1))

/-- Natural-number form of the band inequality from integer Macaulay. -/
theorem band_of_integerMacaulay {h : ℕ → ℕ} (hM : IntegerMacaulay h) :
    ∀ d : ℕ, 1 ≤ d → d * h d ≤ (h 1 + (d - 1)) * h (d - 1) := by
  intro d hd
  have hMc := condensedMacaulay_of_integerMacaulay hM
  have hN := binomialNormalForms_of_nonneg (h := fun r => (h r : ℝ)) (fun r => by positivity)
  have hband := band_of_condensed hMc hN (fun r => by positivity)
    (by exact_mod_cast hM.h0) d hd
  have hcast : (h 1 : ℝ) + (d : ℝ) - 1 = ((h 1 + (d - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hd]
    push_cast
    ring
  rw [hcast] at hband
  exact_mod_cast hband

end MacaulayReal
