import NumericalSemigroup.Paper8Equality

/-!
# Paper 11: strict non-attainment and its corollaries

This file proves `thm:strict`, `cor:strictnonattain`, and `cor:equality`.
It includes finite threshold peeling, equality extraction into extreme arrays,
sumset forcing for repeated powers, and the integer arithmetic exclusions.
Shifted Apéry levels are written over `ℤ` to avoid truncated subtraction.
The binary case uses direct Boolean extraction; the finite depths seven and
eight use an explicit adjacent-minimizer non-tie proposition.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11

/-- The shifted level interval `I_j=[jm-ρ,(j+1)m-ρ)` over the integers. -/
def ShiftedLevel (m rho j x : ℤ) : Prop :=
  j * m - rho ≤ x ∧ x < (j + 1) * m - rho

/-- The lower/upper normalized bounds for a power lying in either of the two
adjacent shifted levels `r+s` and `r+s+1`. -/
def TwoLevelBounds (m rho s r b : ℤ) : Prop :=
  0 ≤ r * (b - m) + (rho - s * m) ∧
    r * (b - m) + (rho - s * m) < 2 * m

/-- Membership in either of two adjacent shifted levels gives the normalized
bounds used in the multi-minimizer argument. -/
lemma twoLevelBounds_of_mem {m rho s r b : ℤ} (hm : 0 ≤ m)
    (h : ShiftedLevel m rho (r + s) (r * b) ∨
      ShiftedLevel m rho (r + s + 1) (r * b)) :
    TwoLevelBounds m rho s r b := by
  -- Both alternatives have the same lower endpoint after normalization.
  have hlow : (r + s) * m - rho ≤ r * b := by
    rcases h with h | h
    · exact h.1
    · linarith [h.1]
  -- Both alternatives lie below the upper endpoint of the second level.
  have hhigh : r * b < (r + s + 2) * m - rho := by
    rcases h with h | h
    · linarith [h.2]
    · convert h.2 using 1 <;> ring
  -- Expand the definitions and collect the integer inequalities.
  unfold TwoLevelBounds
  constructor <;> nlinarith

/-- **Step 3 arithmetic (unique minimizer).**  If `3≤k≤q-2` and `q≥7`,
repeated powers of one `b>m` cannot have the exact levels required by the
extreme array `E_k` at `r=2` and `r=k`. -/
lemma unique_minimizer_arithmetic_forbidden {q k m b rho : ℤ}
    (hq : 7 ≤ q) (hk3 : 3 ≤ k) (hkq : k ≤ q - 2)
    (hm : 0 < m) (hrho0 : 0 ≤ rho) (hrhom : rho < m)
    (h2 : ShiftedLevel m rho (q - k + 2) (2 * b))
    (hk : ShiftedLevel m rho q (k * b)) : False := by
  -- Subtract the `r=2` upper bound from the `r=k` lower bound.
  have hlow : (k - 3) * m < (k - 2) * b := by
    dsimp [ShiftedLevel] at h2 hk
    nlinarith [h2.2, hk.1]
  -- Subtract the `r=2` lower bound from the `r=k` upper bound.
  have hhigh : (k - 2) * b < (k - 1) * m := by
    dsimp [ShiftedLevel] at h2 hk
    nlinarith [h2.1, hk.2]
  -- The `r=2` lower bound and `ρ<m` give `(q-k+1)m<2b`.
  have htwo : (q - k + 1) * m < 2 * b := by
    dsimp [ShiftedLevel] at h2
    nlinarith [h2.1]
  -- Multiply the two bounds by the positive factors `k-2` and `2`.
  have hk2pos : 0 < k - 2 := by linarith
  have hmul1 := mul_lt_mul_of_pos_left htwo hk2pos
  have hmul2 := mul_lt_mul_of_pos_left hhigh (by norm_num : (0 : ℤ) < 2)
  -- Cancel `m>0` from the resulting strict product inequality.
  have hprodlt : ((q - k + 1) * (k - 2)) * m < (2 * (k - 1)) * m := by
    nlinarith [hmul1, hmul2]
  have hfactor : (q - k + 1) * (k - 2) < 2 * (k - 1) :=
    lt_of_mul_lt_mul_right hprodlt (le_of_lt hm)
  -- This is the paper's equivalent inequality `k(q-k+1)<2q`.
  have hupper : k * (q - k + 1) < 2 * q := by
    nlinarith [hfactor]
  -- On the minimizer range, the same quadratic is strictly above `2q`.
  have hprod : 0 ≤ (k - 3) * (q - k - 2) :=
    mul_nonneg (by linarith) (by linarith)
  -- `k(q-k+1)-2q=q-6+(k-3)(q-k-2)>0`.
  nlinarith

/-- **Step 5 arithmetic (two consecutive minimizers, `q≥9`).**  The two-level
constraints at `r=2` and `r=k` imply `(k-2)(q-k-2)<4`, whereas the minimizer
range forces the reverse inequality. -/
lemma multi_minimizer_arithmetic_forbidden {q k m b rho : ℤ}
    (hq : 9 ≤ q) (hk3 : 3 ≤ k) (hkq : k ≤ q - 3)
    (hm : 0 < m) (hrho0 : 0 ≤ rho) (hrhom : rho < m)
    (h2 : TwoLevelBounds m rho (q - k - 1) 2 b)
    (hk : TwoLevelBounds m rho (q - k - 1) k b) : False := by
  -- Abbreviate the normalized slope and intercept.
  let U : ℤ := b - m
  let V : ℤ := rho - (q - k - 1) * m
  -- The intercept is negative, and `ρ<m` strengthens its lower bound.
  have hVupper : V < 0 := by
    dsimp [V]
    nlinarith
  have hVlower : (q - k - 2) * m < -V := by
    dsimp [V]
    nlinarith
  -- Only the lower bound at `r=2` and the upper bound at `r=k` are needed.
  have h2low : 0 ≤ 2 * U + V := by
    exact h2.1
  have hkhigh : k * U + V < 2 * m := by
    exact hk.2
  -- Multiply `-V≤2U` by `k-2≥0`.
  have hk2nonneg : 0 ≤ k - 2 := by linarith
  have hslope : -V ≤ 2 * U := by linarith
  have hmul := mul_le_mul_of_nonneg_left hslope hk2nonneg
  -- Combine with twice the upper bound at `r=k`.
  have hsmall : (k - 2) * (-V) < 4 * m := by
    nlinarith [hmul]
  -- Insert `-(V)>(q-k-2)m` and cancel `m>0`.
  have hk2pos : 0 < k - 2 := by linarith
  have hmul2 := mul_lt_mul_of_pos_left hVlower hk2pos
  have hprod4 : (k - 2) * (q - k - 2) < 4 := by
    by_contra hnot
    push_neg at hnot
    have hge := mul_le_mul_of_nonneg_right hnot (le_of_lt hm)
    nlinarith [hmul2, hsmall]
  -- Concavity on `3≤k≤q-3` gives `(k-2)(q-k-2)≥q-5≥4`.
  have hprod : 0 ≤ (k - 3) * (q - k - 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith


/-- Every band survivor lies in the exact sumset of the left primitives other
than `m`.  This is the subset underlying the usual sumset cap. -/
lemma bandSurv_subset_sumExact_erase (S : NS) (hq : 2 ≤ S.q)
    {w r : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    Depth5Gen.bandSurv S S.Pleft w r ⊆
      Section5.sumExact (S.Pleft.erase S.mult) r := by
  -- Rewrite the band as the disjoint union of its exact-level strata.
  rw [GeneralProfileBands.bandSurv_eq_biUnion_gStratum_gen S hr hw]
  intro x hx
  -- A stratum member is an Apéry element with an exact `r`-term representation.
  rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
  rcases (Depth5Gen.mem_gStratum.mp hxj) with ⟨hxa, hexact, -⟩
  have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hap := Section5.Xlevel_isApery hxX
  -- Apery membership rules out subtraction of `m` inside `S`.
  have hxge : r * S.mult ≤ x :=
    Section5.sumExact_ge (Depth5Gen.Pleft_ge_mult S) hexact
  have hmx : S.mult ≤ x := by
    have : S.mult ≤ r * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hr
    omega
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hsubm
    rcases hap.2 with hlt | hnot
    · omega
    · exact hnot hsubm.2
  -- Remove any `m` summands using the existing exact-sumset lemma.
  exact Section5.sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hexact hnot

/-- If a band has the maximal possible sumset cardinality, it is the entire
exact `r`-fold sumset of `Pleft.erase m`. -/
lemma bandSurv_eq_sumExact_erase_of_gBand_eq (S : NS) (hq : 2 ≤ S.q)
    {w r : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hfull : GeneralProfileBands.gBand S w r =
      (S.Pleft.card + r - 2).choose r) :
    Depth5Gen.bandSurv S S.Pleft w r =
      Section5.sumExact (S.Pleft.erase S.mult) r := by
  classical
  -- The band is a subset of the exact sumset.
  have hsub := bandSurv_subset_sumExact_erase S hq hr hw
  -- The exact sumset has at most the symmetric-power cardinality.
  have hcap := Depth5Bands.card_sumExact_le (S.Pleft.erase S.mult) r
  -- Rewrite the cardinality of `Pleft.erase m`.
  have hmP : S.mult ∈ S.Pleft := GeneralProfileBands.mult_mem_Pleft_gen hq
  have herase : (S.Pleft.erase S.mult).card = S.Pleft.card - 1 := by
    rw [Finset.card_erase_of_mem hmP]
  have hchoose : ((S.Pleft.erase S.mult).card + r - 1).choose r =
      (S.Pleft.card + r - 2).choose r := by
    rw [herase]
    have hn : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hmP⟩
    congr 1
    omega
  rw [hchoose] at hcap
  -- Equality of the two cardinalities upgrades inclusion to equality.
  apply Finset.eq_of_subset_of_card_le hsub
  unfold GeneralProfileBands.gBand at hfull
  omega

/-- A repeated power `r*b` is an exact `r`-term sum whenever `b` belongs to the
summand set. -/
lemma repeated_power_mem_sumExact {A : Finset ℕ} {b : ℕ} (hb : b ∈ A) (r : ℕ) :
    r * b ∈ Section5.sumExact A r := by
  -- Use the list consisting of `r` copies of `b`.
  have h := Section5.list_sum_mem_sumExact
    (A := A) (l := List.replicate r b) (by simp [hb])
  simpa [List.sum_replicate, Nat.mul_comm] using h

/-- Under a full band count, every repeated power of `b∈Pleft.erase m` is a
member of that band. -/
lemma repeated_power_mem_bandSurv (S : NS) (hq : 2 ≤ S.q)
    {w r b : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hb : b ∈ S.Pleft.erase S.mult)
    (hfull : GeneralProfileBands.gBand S w r =
      (S.Pleft.card + r - 2).choose r) :
    r * b ∈ Depth5Gen.bandSurv S S.Pleft w r := by
  -- Rewrite the full band as the entire exact sumset.
  rw [bandSurv_eq_sumExact_erase_of_gBand_eq S hq hr hw hfull]
  -- The repeated power is the sum of `r` copies of `b`.
  exact repeated_power_mem_sumExact hb r

/-- Convert the natural-number `NS.inLevel` predicate to the integer interval
used by the arithmetic exclusions. -/
lemma shiftedLevel_of_inLevel {S : NS} {j x : ℕ} (hj : 1 ≤ j)
    (h : S.inLevel j x) :
    ShiftedLevel (S.mult : ℤ) (S.rho : ℤ) (j : ℤ) (x : ℤ) := by
  -- The subtraction in `inLevel` is genuine because `ρ<m≤jm`.
  have hm := S.mult_pos
  have hrho := S.rho_lt_mult
  have hjm : S.rho ≤ j * S.mult := by
    have hmle : S.mult ≤ j * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hj
    omega
  have hjm1 : S.rho ≤ (j + 1) * S.mult := by
    exact hjm.trans (Nat.mul_le_mul_right S.mult (Nat.le_succ j))
  -- Cast both endpoints after rewriting the natural subtractions.
  unfold NS.inLevel at h
  unfold ShiftedLevel
  constructor
  · have h1Z : ((j * S.mult - S.rho : ℕ) : ℤ) ≤ (x : ℤ) := by
      exact_mod_cast h.1
    rw [Nat.cast_sub hjm] at h1Z
    push_cast at h1Z
    exact h1Z
  · have h2Z : (x : ℤ) < (((j + 1) * S.mult - S.rho : ℕ) : ℤ) := by
      exact_mod_cast h.2
    rw [Nat.cast_sub hjm1] at h2Z
    push_cast at h2Z
    convert h2Z using 1 <;> push_cast <;> ring

/-- **Unique-extreme-array level forcing.**  Full count at width `q-k+1` and
zero count at width `q-k` force `r*b` into level `r+q-k`. -/
lemma repeated_power_level_unique (S : NS) (hq : 2 ≤ S.q)
    {k r b : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ S.q)
    (hb : b ∈ S.Pleft.erase S.mult)
    (hfull : GeneralProfileBands.gBand S (S.q - k + 1) r =
      (S.Pleft.card + r - 2).choose r)
    (hzero : GeneralProfileBands.gBand S (S.q - k) r = 0) :
    S.inLevel (r + S.q - k) (r * b) := by
  -- Put the repeated power in the full band.
  have hx := repeated_power_mem_bandSurv S hq (by omega : 1 ≤ r)
    (by omega : 1 ≤ S.q - k + 1) hb hfull
  -- Read off its level from the stratum decomposition of the full band.
  rw [GeneralProfileBands.bandSurv_eq_biUnion_gStratum_gen S
    (by omega : 1 ≤ r) (by omega : 1 ≤ S.q - k + 1)] at hx
  rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
  rw [Finset.mem_Icc] at hj
  have hmax : min S.q (r + (S.q - k + 1) - 1) = r + S.q - k := by
    omega
  rw [hmax] at hj
  -- If its level were smaller, it would belong to the preceding zero band.
  have hjge : r + S.q - k ≤ j := by
    by_contra hlt
    have hprev : j ≤ min S.q (r + (S.q - k) - 1) := by omega
    have hxprev : r * b ∈ Depth5Gen.bandSurv S S.Pleft (S.q - k) r := by
      rw [GeneralProfileBands.bandSurv_eq_biUnion_gStratum_gen S
        (by omega : 1 ≤ r) (by omega : 1 ≤ S.q - k)]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hprev⟩, hxj⟩
    unfold GeneralProfileBands.gBand at hzero
    rw [Finset.card_eq_zero.mp hzero] at hxprev
    simp at hxprev
  have hjeq : j = r + S.q - k := by omega
  subst j
  -- A stratum is contained in the corresponding Apéry level.
  exact (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S _
    (Depth5Gen.gStratum_subset_aperyLevel hxj))).2

/-- **Paired-extreme-array level forcing.**  Full count at width `q-k+1` and
zero count at width `q-k-1` force `r*b` into one of the two adjacent levels
`r+q-k-1` and `r+q-k`. -/
lemma repeated_power_level_pair (S : NS) (hq : 2 ≤ S.q)
    {k r b : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ S.q)
    (hb : b ∈ S.Pleft.erase S.mult)
    (hfull : GeneralProfileBands.gBand S (S.q - k + 1) r =
      (S.Pleft.card + r - 2).choose r)
    (hzero : GeneralProfileBands.gBand S (S.q - k - 1) r = 0) :
    S.inLevel (r + S.q - k - 1) (r * b) ∨
      S.inLevel (r + S.q - k) (r * b) := by
  -- Put the repeated power in the full band and extract its level.
  have hx := repeated_power_mem_bandSurv S hq (by omega : 1 ≤ r)
    (by omega : 1 ≤ S.q - k + 1) hb hfull
  rw [GeneralProfileBands.bandSurv_eq_biUnion_gStratum_gen S
    (by omega : 1 ≤ r) (by omega : 1 ≤ S.q - k + 1)] at hx
  rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
  rw [Finset.mem_Icc] at hj
  have hmax : min S.q (r + (S.q - k + 1) - 1) = r + S.q - k := by
    omega
  rw [hmax] at hj
  -- Levels below `r+q-k-1` would occur in the earlier zero band.
  have hjge : r + S.q - k - 1 ≤ j := by
    by_contra hlt
    have hprev : j ≤ min S.q (r + (S.q - k - 1) - 1) := by omega
    have hxprev : r * b ∈ Depth5Gen.bandSurv S S.Pleft (S.q - k - 1) r := by
      rw [GeneralProfileBands.bandSurv_eq_biUnion_gStratum_gen S
        (by omega : 1 ≤ r) (by omega : 1 ≤ S.q - k - 1)]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hprev⟩, hxj⟩
    unfold GeneralProfileBands.gBand at hzero
    rw [Finset.card_eq_zero.mp hzero] at hxprev
    simp at hxprev
  have hjcases : j = r + S.q - k - 1 ∨ j = r + S.q - k := by omega
  -- Transport the Apéry-level membership to the selected alternative.
  have hlevel := (S.mem_Xlevel.mp (Depth5Bands.aperyLevel_subset_Xlevel S j
    (Depth5Gen.gStratum_subset_aperyLevel hxj))).2
  rcases hjcases with rfl | rfl
  · exact Or.inl hlevel
  · exact Or.inr hlevel


/-- The Boolean extreme array `E_k`: in row `2≤r≤k`, the ones start at width
`q-k+1` and continue to the end of the row. -/
def extreme (q k : ℕ) : ℕ → ℕ → ℚ := fun r w =>
  if 2 ≤ r ∧ r ≤ k ∧ q - k + 1 ≤ w ∧ w ≤ rowW q r then 1 else 0

/-- Boolean equality extraction, restated as equality to an extreme array on
the whole staircase domain. -/
lemma bool_eq_extreme (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair q b)
    (heq : Fval q n b = (Bq q n : ℚ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ∧ bTerm q n k = Bq q n ∧
      ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        b r w = extreme q k r w := by
  -- Extract the minimizing index and all row suffix lengths.
  obtain ⟨k, t, hk1, hkq, hkmin, ht, htpos, hteq⟩ :=
    Paper8.bool_eq_extract q n hq hn b hb heq
  refine ⟨k, hk1, hkq, hkmin, ?_⟩
  intro r w hr2 hrq hw1 hwW
  by_cases hrk : r ≤ k
  · -- On a positive row, the cutoff is exactly `t_r=k+1-r`.
    have htval := hteq r hr2 hrk
    have hspec := (ht r hr2 hrq).2 w hw1 hwW
    have hcut : rowW q r - t r = q - k := by
      rw [htval]
      unfold rowW
      omega
    rw [hcut] at hspec
    have hiff : b r w = 1 ↔ q - k + 1 ≤ w := by
      rw [hspec]
      omega
    -- Split on whether the width is in the suffix.
    by_cases hwk : q - k + 1 ≤ w
    · have hb1 := hiff.mpr hwk
      simp [extreme, hr2, hrk, hwk, hwW, hb1]
    · have hb0 : b r w = 0 := by
        rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
        · exact h0
        · exact False.elim (hwk (hiff.mp h1))
      simp [extreme, hr2, hrk, hwk, hwW, hb0]
  · -- Above row `k`, the suffix length is zero, so every entry vanishes.
    have ht0 : t r = 0 := by
      have hnot : ¬ 1 ≤ t r := fun h => hrk ((htpos r hr2 hrq).mp h)
      omega
    have hb0 : b r w = 0 := by
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · have hlt := ((ht r hr2 hrq).2 w hw1 hwW).mp h1
        rw [ht0] at hlt
        omega
    simp [extreme, hr2, hrk, hwW, hb0]

/-- The extreme array is one at the common full-width entry used in both the
unique and paired minimizer arguments. -/
lemma extreme_full (q k r : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hk : k + 2 ≤ q) :
    extreme q k r (q - k + 1) = 1 := by
  -- All four defining conditions follow from the minimizer range.
  simp [extreme, hr, hrk, show q - k + 1 ≤ rowW q r by unfold rowW; omega]

/-- Every extreme array in a consecutive pair is zero at width `q-k-1` in rows
at most `k`. -/
lemma extreme_pair_zero (q k r : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hk : k + 2 ≤ q) : extreme q k r (q - k - 1) = 0 := by
  -- The starting width `q-k+1` is strictly larger than `q-k-1`.
  have hlt : ¬ q - k + 1 ≤ q - k - 1 := by omega
  simp [extreme, hlt]

/-- The successor extreme array is also zero at the paired zero width. -/
lemma extreme_pair_zero_succ (q k r : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hk : k + 2 ≤ q) : extreme q (k + 1) r (q - k - 1) = 0 := by
  -- Its ones start at `q-(k+1)+1=q-k`, still after `q-k-1`.
  have hlt : ¬ q - (k + 1) + 1 ≤ q - k - 1 := by omega
  simp [extreme, hlt]

/-- The successor extreme array shares the full-width one in rows at most `k`. -/
lemma extreme_pair_full_succ (q k r : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k)
    (hk : k + 2 ≤ q) : extreme q (k + 1) r (q - k + 1) = 1 := by
  -- Apply the common full-entry formula at index `k+1`.
  have hstart : q - (k + 1) + 1 ≤ q - k + 1 := by omega
  simp [extreme, hr, show r ≤ k + 1 by omega, hstart,
    show q - k + 1 ≤ rowW q r by unfold rowW; omega]

/-- A property of tables is preserved by every affine decomposition on the
staircase domain. -/
def AffineTableProperty (q : ℕ) (P : (ℕ → ℕ → ℚ) → Prop) : Prop :=
  ∀ {a c : ℚ} {b d lam : ℕ → ℕ → ℚ}, a + c = 1 →
    (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = a * b r w + c * d r w) →
    P b → P d → P lam

/-- A property depends only on values on the staircase domain. -/
def CongruentTableProperty (q : ℕ) (P : (ℕ → ℕ → ℚ) → Prop) : Prop :=
  ∀ {lam mu : ℕ → ℕ → ℚ},
    (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → lam r w = mu r w) →
    P mu → P lam


/-- If a nontrivial convex combination of two lower bounds attains the bound,
both components attain it. -/
lemma convex_components_eq {a c x y B : ℚ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c = 1) (hx : B ≤ x) (hy : B ≤ y)
    (h : B = a * x + c * y) : x = B ∧ y = B := by
  -- The same convex combination of `B` with itself is `B`.
  have hbase : a * B + c * B = B := by
    calc
      a * B + c * B = (a + c) * B := by ring
      _ = B := by rw [hac]; ring
  constructor
  · apply le_antisymm _ hx
    by_contra hnot
    have hlt : B < x := lt_of_not_ge hnot
    have h1 := mul_lt_mul_of_pos_left hlt ha
    have h2 := mul_le_mul_of_nonneg_left hy (le_of_lt hc)
    nlinarith
  · apply le_antisymm _ hy
    by_contra hnot
    have hlt : B < y := lt_of_not_ge hnot
    have h1 := mul_le_mul_of_nonneg_left hx (le_of_lt ha)
    have h2 := mul_lt_mul_of_pos_left hlt hc
    nlinarith

/-- **Peeling induction for equality tables.**  A congruent affine-closed
property holds on every equality staircase table whenever it holds on all
extreme arrays indexed by a set containing every minimizing index. -/
lemma stair_property_of_eq_aux (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (Kset : Finset ℕ) (P : (ℕ → ℕ → ℚ) → Prop)
    (hPaff : AffineTableProperty q P) (hPcongr : CongruentTableProperty q P)
    (hPext : ∀ k ∈ Kset, P (extreme q k))
    (hK : ∀ j, 1 ≤ j → j ≤ q → bTerm q n j = Bq q n → j ∈ Kset)
    (hBneg : Bq q n < 0) :
    ∀ N : ℕ, ∀ (T : Finset ℚ) (lam : ℕ → ℕ → ℚ),
      T.card = N → IsStairTable q lam →
      (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        0 < lam r w → lam r w ∈ T) →
      (∀ v ∈ T, 0 < v ∧ v ≤ 1) →
      Fval q n lam = (Bq q n : ℚ) → P lam := by
  intro N
  -- Strong induction on the number of distinct positive table values.
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro T lam hTcard hlam hmem hTpos heq
    classical
    -- Every Boolean equality component has the desired property.
    have hboolP : ∀ {b : ℕ → ℕ → ℚ}, IsBoolStair q b →
        Fval q n b = (Bq q n : ℚ) → P b := by
      intro b hb hbeq
      obtain ⟨k, hk1, hkq, hkmin, hbext⟩ := bool_eq_extreme q n hq hn b hb hbeq
      have hkK := hK k hk1 hkq hkmin
      exact hPcongr (fun r w hr2 hrq hw1 hwW => hbext r w hr2 hrq hw1 hwW)
        (hPext k hkK)
    by_cases hTempty : T = ∅
    · -- An empty value set makes `lam` the zero table, incompatible with `B_q<0`.
      have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          lam r w = 0 := by
        intro r w hr2 hrq hw1 hwW
        have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
        by_contra hne
        have hpos : 0 < lam r w := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        rw [hTempty] at hmemT
        exact (Finset.notMem_empty (lam r w)) hmemT
      have hFzero : Fval q n lam =
          (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
        rw [Fval_congr hzero, Fval_zero]
      rw [hFzero] at heq
      have hBnegQ : (Bq q n : ℚ) < 0 := by exact_mod_cast hBneg
      have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hqQ : (4 : ℚ) ≤ q := by exact_mod_cast hq
      have hconstpos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
        have h1 : (0 : ℚ) < n := by linarith
        have h2 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
        have h3 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        exact mul_pos (mul_pos h1 h2) h3
      exfalso
      linarith
    · -- Peel off the minimum positive value `v`.
      have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hTempty
      let v : ℚ := T.min' hTne
      have hv_mem : v ∈ T := Finset.min'_mem T hTne
      have hv_pos : 0 < v := (hTpos v hv_mem).1
      have hv_le1 : v ≤ 1 := (hTpos v hv_mem).2
      have hv_min : ∀ t ∈ T, v ≤ t := fun t ht => Finset.min'_le T t ht
      let b : ℕ → ℕ → ℚ := thresh lam v
      have hb : IsBoolStair q b := thresh_isBoolStair hlam hv_pos
      by_cases hv1 : v = 1
      · -- At `v=1`, the original table agrees with its Boolean threshold.
        have hlam_b : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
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
        have hFeq : Fval q n lam = Fval q n b := Fval_congr hlam_b
        have hbeq : Fval q n b = (Bq q n : ℚ) := by rwa [← hFeq]
        exact hPcongr hlam_b (hboolP hb hbeq)
      · -- For `v<1`, define the residual staircase table.
        have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
        let den : ℚ := 1 - v
        have hden_pos : 0 < den := by dsimp [den]; linarith
        let phi : ℚ → ℚ := fun t => (t - v) / den
        let T' : Finset ℚ := (T.erase v).image phi
        let lam' : ℕ → ℕ → ℚ :=
          fun r w => if 0 < lam r w then (lam r w - v) / den else 0
        -- Residual values belong to `(0,1]`.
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
        -- Positive residual entries come from `T.erase v`.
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
            intro hval
            have hz : lam' r w = 0 := by
              dsimp [lam']
              simp only [hpos, ite_true]
              rw [hval]
              simp
            rw [hz] at hpos'
            exact lt_irrefl 0 hpos'
          have hmemE : lam r w ∈ T.erase v := Finset.mem_erase.mpr ⟨hne, hmemT⟩
          refine Finset.mem_image.mpr ⟨lam r w, hmemE, ?_⟩
          dsimp [phi, lam']
          simp only [hpos, ite_true]
        -- The residual table inherits all staircase constraints.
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
              rw [if_pos hpos]
              exact div_nonneg (by linarith) (le_of_lt hden_pos)
            · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · intro r w hr2 hrq hw1 hwW
            have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · rw [if_pos hpos, div_le_one hden_pos]
              linarith
            · have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
              have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · intro r w hr2 hrq hw1 hw2
            have hmono := hlam.wmono r w hr2 hrq hw1 hw2
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 (by omega)
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 (by omega) hpos)
            have hyv : 0 < lam r (w + 1) → v ≤ lam r (w + 1) := by
              intro hpos
              exact hv_min (lam r (w + 1))
                (hmem r (w + 1) hr2 hrq (by omega) hw2 hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
          · intro r w hr3 hrq hw1 hwW
            have hr2 : 2 ≤ r := by omega
            have hmono := hlam.rmono r w hr3 hrq hw1 hwW
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 hwW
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
        -- Removing the minimum strictly decreases the value-set cardinality.
        have hT'card_lt : T'.card < N := by
          have hle : T'.card ≤ (T.erase v).card := Finset.card_image_le
          have herase : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hv_mem
          have hTposcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        -- The residual table still satisfies the ordinary band bound.
        have hlam'_bound : (Bq q n : ℚ) ≤ Fval q n lam' :=
          Fval_ge_Bq q n hq hn lam' hlam'
        have hbbound : (Bq q n : ℚ) ≤ Fval q n b :=
          Fval_ge_Bq_of_bool q n hq hn b hb
        -- Write `lam` as the convex combination of threshold and residual.
        have hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            lam r w = v * b r w + (1 - v) * lam' r w := by
          intro r w hr2 hrq hw1 hwW
          have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
          by_cases hpos : 0 < lam r w
          · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
            have hvle := hv_min (lam r w) hmemT
            dsimp [b, thresh, lam']
            rw [if_pos hvle, if_pos hpos]
            have hden_ne : (1 : ℚ) - v ≠ 0 := by linarith
            field_simp [hden_ne]
            ring
          · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
            dsimp [b, thresh, lam']
            have hnot : ¬ v ≤ lam r w := by rw [hz]; exact not_le.mpr hv_pos
            simp only [hnot, hpos, ite_false]
            rw [hz]
            ring
        have haffine : Fval q n lam = v * Fval q n b + (1 - v) * Fval q n lam' :=
          Fval_affine v (1 - v) (by ring) b lam' lam hrel
        -- Equality of the convex combination forces both component equalities.
        have hcomb : (Bq q n : ℚ) = v * Fval q n b + (1 - v) * Fval q n lam' := by
          rw [← haffine, heq]
        have h1vpos : 0 < 1 - v := by linarith
        obtain ⟨hbeq, hlam'eq⟩ := convex_components_eq hv_pos h1vpos (by ring)
          hbbound hlam'_bound hcomb
        -- Apply the induction hypothesis to the residual equality table.
        have hPres : P lam' :=
          ih T'.card hT'card_lt T' lam' rfl hlam' hmem' hT'pos hlam'eq
        -- Affine closure combines the threshold and residual properties.
        exact hPaff (by ring) hrel (hboolP hb hbeq) hPres


/-- Finite-value-set wrapper for `stair_property_of_eq_aux`. -/
lemma stair_property_of_eq (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (Kset : Finset ℕ) (P : (ℕ → ℕ → ℚ) → Prop)
    (hPaff : AffineTableProperty q P) (hPcongr : CongruentTableProperty q P)
    (hPext : ∀ k ∈ Kset, P (extreme q k))
    (hK : ∀ j, 1 ≤ j → j ≤ q → bTerm q n j = Bq q n → j ∈ Kset)
    (hBneg : Bq q n < 0) (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam)
    (heq : Fval q n lam = (Bq q n : ℚ)) : P lam := by
  classical
  -- Enumerate all positive values on the finite staircase domain.
  let Sset : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 q ×ˢ Finset.Icc 1 q).filter
      (fun p => p.2 ≤ rowW q p.1 ∧ 0 < lam p.1 p.2)
  let T : Finset ℚ := Sset.image (fun p => lam p.1 p.2)
  -- Every positive staircase entry occurs among these values.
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
  -- Every listed value is positive and at most one.
  have hTpos : ∀ u ∈ T, 0 < u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpair, hwle, hpos⟩ := hp
    rw [Finset.mem_product] at hpair
    obtain ⟨hrI, hwI⟩ := hpair
    rw [Finset.mem_Icc] at hrI hwI
    exact ⟨hpos, hlam.le_one p.1 p.2 hrI.1 hrI.2 hwI.1 hwle⟩
  -- Apply the cardinality induction to this canonical value set.
  exact stair_property_of_eq_aux q n hq hn Kset P hPaff hPcongr hPext hK hBneg
    T.card T lam rfl hlam hmem hTpos heq


/-- The unique-minimizer full/zero entries in a fixed row. -/
def UniqueEntries (q k r : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  lam r (q - k + 1) = 1 ∧ lam r (q - k) = 0

/-- The paired-minimizer full/zero entries in a fixed row. -/
def PairEntries (q k r : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  lam r (q - k + 1) = 1 ∧ lam r (q - k - 1) = 0

/-- The unique extreme array vanishes at its preceding width. -/
lemma extreme_unique_zero (q k r : ℕ) : extreme q k r (q - k) = 0 := by
  have hlt : ¬ q - k + 1 ≤ q - k := by omega
  simp [extreme, hlt]

/-- Equality with a unique minimizing index forces the unique full/zero table
entries in every row `2≤r≤k`. -/
lemma uniqueEntries_of_eq (q n k r : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ q)
    (hunique : ∀ j, 1 ≤ j → j ≤ q → bTerm q n j = Bq q n → j = k)
    (hBneg : Bq q n < 0) (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam)
    (heq : Fval q n lam = (Bq q n : ℚ)) : UniqueEntries q k r lam := by
  -- Use the singleton set of minimizing indices.
  apply stair_property_of_eq q n hq hn {k} (UniqueEntries q k r)
  · -- Full/zero entries are preserved by affine combinations.
    intro a c b d mu hac hrel hb hd
    dsimp [UniqueEntries] at hb hd ⊢
    constructor
    · rw [hrel r (q - k + 1) hr (by omega) (by omega)
        (by unfold rowW; omega), hb.1, hd.1]
      nlinarith
    · rw [hrel r (q - k) hr (by omega) (by omega)
        (by unfold rowW; omega), hb.2, hd.2]
      ring
  · -- The entries depend only on values on the staircase domain.
    intro mu nu hval hnu
    dsimp [UniqueEntries] at hnu ⊢
    constructor
    · rw [hval r (q - k + 1) hr (by omega) (by omega) (by unfold rowW; omega)]
      exact hnu.1
    · rw [hval r (q - k) hr (by omega) (by omega) (by unfold rowW; omega)]
      exact hnu.2
  · -- The unique extreme array has the required entries.
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact ⟨extreme_full q k r hr hrk hk, extreme_unique_zero q k r⟩
  · -- The singleton contains every minimizer by hypothesis.
    intro j hj1 hjq hjmin
    exact Finset.mem_singleton.mpr (hunique j hj1 hjq hjmin)
  · exact hBneg
  · exact hlam
  · exact heq

/-- Equality with minimizers contained in `{k,k+1}` forces the paired
full/zero table entries in every row `2≤r≤k`. -/
lemma pairEntries_of_eq (q n k r : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ q)
    (hpair : ∀ j, 1 ≤ j → j ≤ q → bTerm q n j = Bq q n → j = k ∨ j = k + 1)
    (hBneg : Bq q n < 0) (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam)
    (heq : Fval q n lam = (Bq q n : ℚ)) : PairEntries q k r lam := by
  -- Use the explicit two-element set of possible minimizing indices.
  apply stair_property_of_eq q n hq hn {k, k + 1} (PairEntries q k r)
  · -- Full/zero entries are preserved by affine combinations.
    intro a c b d mu hac hrel hb hd
    dsimp [PairEntries] at hb hd ⊢
    constructor
    · rw [hrel r (q - k + 1) hr (by omega) (by omega)
        (by unfold rowW; omega), hb.1, hd.1]
      nlinarith
    · rw [hrel r (q - k - 1) hr (by omega) (by omega)
        (by unfold rowW; omega), hb.2, hd.2]
      ring
  · -- The entries depend only on values on the staircase domain.
    intro mu nu hval hnu
    dsimp [PairEntries] at hnu ⊢
    constructor
    · rw [hval r (q - k + 1) hr (by omega) (by omega) (by unfold rowW; omega)]
      exact hnu.1
    · rw [hval r (q - k - 1) hr (by omega) (by omega) (by unfold rowW; omega)]
      exact hnu.2
  · -- Both extreme arrays in the pair have the common entries.
    intro j hj
    have hj' : j = k ∨ j = k + 1 := by simpa using hj
    rcases hj' with hj' | hj'
    · subst j
      exact ⟨extreme_full q k r hr hrk hk, extreme_pair_zero q k r hr hrk hk⟩
    · subst j
      exact ⟨extreme_pair_full_succ q k r hr hrk hk,
        extreme_pair_zero_succ q k r hr hrk hk⟩
  · -- The pair contains every minimizer by hypothesis.
    intro j hj1 hjq hjmin
    simpa using hpair j hj1 hjq hjmin
  · exact hBneg
  · exact hlam
  · exact heq

/-- A normalized band entry equal to one gives a full integer band count. -/
lemma gBand_eq_choose_of_gLam_eq_one (S : NS) (hn : 2 ≤ S.Pleft.card)
    {r w : ℕ} (hw : 1 ≤ w)
    (h : GeneralProfileBands.gLam S r w = 1) :
    GeneralProfileBands.gBand S w r = (S.Pleft.card + r - 2).choose r := by
  -- Multiply the normalized value by the positive binomial denominator.
  have hmul := GeneralProfileBands.gB_mul_gLam (S := S) hn (r := r) (w := w) hw
  rw [h, mul_one] at hmul
  have hcast : (GeneralProfileBands.gBand S w r : ℚ) =
      (GeneralProfileBands.gB S.Pleft.card r : ℚ) := hmul.symm
  exact_mod_cast hcast

/-- A normalized band entry equal to zero gives a zero integer band count. -/
lemma gBand_eq_zero_of_gLam_eq_zero (S : NS) (hn : 2 ≤ S.Pleft.card)
    {r w : ℕ} (hw : 1 ≤ w)
    (h : GeneralProfileBands.gLam S r w = 0) :
    GeneralProfileBands.gBand S w r = 0 := by
  -- Positivity of `B_r` lets us cancel it from `B_r*λ=h_r`.
  have hmul := GeneralProfileBands.gB_mul_gLam (S := S) hn (r := r) (w := w) hw
  rw [h, mul_zero] at hmul
  have hcast : (GeneralProfileBands.gBand S w r : ℚ) = 0 := hmul.symm
  exact_mod_cast hcast


/-- Package equality-table analysis and sumset forcing for the unique case. -/
lemma repeated_power_level_unique_of_eq (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {k r b : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ S.q)
    (hunique : ∀ j, 1 ≤ j → j ≤ S.q →
      bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card → j = k)
    (hBneg : Bq S.q S.Pleft.card < 0)
    (heq : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ))
    (hb : b ∈ S.Pleft.erase S.mult) : S.inLevel (r + S.q - k) (r * b) := by
  -- Obtain the normalized full/zero entries by peeling induction.
  have hlam := Paper8.isStairTable_gLam S hq hn
  have hentries := uniqueEntries_of_eq S.q S.Pleft.card k r hq hn hr hrk hk
    hunique hBneg (GeneralProfileBands.gLam S) hlam heq
  -- Convert them to integer band counts.
  have hfull := gBand_eq_choose_of_gLam_eq_one S hn
    (r := r) (w := S.q - k + 1) (by omega) hentries.1
  have hzero := gBand_eq_zero_of_gLam_eq_zero S hn
    (r := r) (w := S.q - k) (by omega) hentries.2
  -- Apply the exact-sumset forcing lemma.
  exact repeated_power_level_unique S (by omega) hr hrk hk hb hfull hzero

/-- Package equality-table analysis and sumset forcing for the pair case. -/
lemma repeated_power_level_pair_of_eq (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {k r b : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ S.q)
    (hpair : ∀ j, 1 ≤ j → j ≤ S.q →
      bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card → j = k ∨ j = k + 1)
    (hBneg : Bq S.q S.Pleft.card < 0)
    (heq : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ))
    (hb : b ∈ S.Pleft.erase S.mult) :
    S.inLevel (r + S.q - k - 1) (r * b) ∨
      S.inLevel (r + S.q - k) (r * b) := by
  -- Obtain the normalized full/zero entries by peeling induction.
  have hlam := Paper8.isStairTable_gLam S hq hn
  have hentries := pairEntries_of_eq S.q S.Pleft.card k r hq hn hr hrk hk
    hpair hBneg (GeneralProfileBands.gLam S) hlam heq
  -- Convert them to integer band counts.
  have hfull := gBand_eq_choose_of_gLam_eq_one S hn
    (r := r) (w := S.q - k + 1) (by omega) hentries.1
  have hzero := gBand_eq_zero_of_gLam_eq_zero S hn
    (r := r) (w := S.q - k - 1) (by omega) hentries.2
  -- Apply the exact-sumset forcing lemma.
  exact repeated_power_level_pair S (by omega) hr hrk hk hb hfull hzero

/-- Convert the two natural Apéry-level alternatives to normalized integer
bounds with `s=q-k-1`. -/
lemma twoLevelBounds_of_nat_pair (S : NS) {k r b : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k) (hk : k + 2 ≤ S.q)
    (h : S.inLevel (r + S.q - k - 1) (r * b) ∨
      S.inLevel (r + S.q - k) (r * b)) :
    TwoLevelBounds (S.mult : ℤ) (S.rho : ℤ)
      ((S.q : ℤ) - (k : ℤ) - 1) (r : ℤ) (b : ℤ) := by
  -- The integer multiplicity is nonnegative.
  apply twoLevelBounds_of_mem (by positivity : (0 : ℤ) ≤ S.mult)
  -- Cast the lower and upper level indices.
  have hj0 : ((r + S.q - k - 1 : ℕ) : ℤ) =
      (r : ℤ) + ((S.q : ℤ) - (k : ℤ) - 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r + S.q - k),
      Nat.cast_sub (by omega : k ≤ r + S.q)]
    push_cast
    ring
  have hj1 : ((r + S.q - k : ℕ) : ℤ) =
      (r : ℤ) + ((S.q : ℤ) - (k : ℤ) - 1) + 1 := by
    rw [Nat.cast_sub (by omega : k ≤ r + S.q)]
    push_cast
    ring
  -- Convert whichever adjacent level contains the repeated power.
  rcases h with h | h
  · left
    have hz := shiftedLevel_of_inLevel (S := S) (j := r + S.q - k - 1)
      (x := r * b) (by omega) h
    rw [hj0] at hz
    norm_num only [Nat.cast_mul] at hz
    exact hz
  · right
    have hz := shiftedLevel_of_inLevel (S := S) (j := r + S.q - k)
      (x := r * b) (by omega) h
    rw [hj1] at hz
    norm_num only [Nat.cast_mul] at hz
    exact hz

/-- No equality table can have a unique minimizer in the range required by
Paper 11. -/
lemma false_of_equality_unique (S : NS) (hq : 7 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {k : ℕ} (hk3 : 3 ≤ k) (hkq : k ≤ S.q - 2)
    (hunique : ∀ j, 1 ≤ j → j ≤ S.q →
      bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card → j = k)
    (hBneg : Bq S.q S.Pleft.card < 0)
    (heq : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ)) : False := by
  -- Since `n≥2`, choose a left primitive `b` different from `m`.
  have hmP : S.mult ∈ S.Pleft := GeneralProfileBands.mult_mem_Pleft_gen (by omega)
  have hcard : 0 < (S.Pleft.erase S.mult).card := by
    rw [Finset.card_erase_of_mem hmP]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  -- Force the levels at `r=2` and `r=k`.
  have h2nat := repeated_power_level_unique_of_eq S (by omega) hn
    (k := k) (r := 2) (b := b) (by omega) (by omega) (by omega)
    hunique hBneg heq hb
  have hknat := repeated_power_level_unique_of_eq S (by omega) hn
    (k := k) (r := k) (b := b) (by omega) le_rfl (by omega)
    hunique hBneg heq hb
  have hkidx : k + S.q - k = S.q := by omega
  rw [hkidx] at hknat
  -- Cast the shifted levels to the integer arithmetic lemma.
  have h2Z := shiftedLevel_of_inLevel (S := S) (j := 2 + S.q - k)
    (x := 2 * b) (by omega) h2nat
  have hj2 : ((2 + S.q - k : ℕ) : ℤ) = (S.q : ℤ) - (k : ℤ) + 2 := by
    rw [Nat.cast_sub (by omega : k ≤ 2 + S.q)]
    push_cast
    ring
  rw [hj2] at h2Z
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h2Z
  have hkZ := shiftedLevel_of_inLevel (S := S) (j := S.q)
    (x := k * b) (by omega) hknat
  norm_num only [Nat.cast_mul] at hkZ
  -- Apply the unique-minimizer arithmetic exclusion.
  apply unique_minimizer_arithmetic_forbidden
    (q := (S.q : ℤ)) (k := (k : ℤ)) (m := (S.mult : ℤ))
    (b := (b : ℤ)) (rho := (S.rho : ℤ))
  · exact_mod_cast hq
  · exact_mod_cast hk3
  · have hki : (k : ℤ) + 2 ≤ (S.q : ℤ) := by exact_mod_cast (show k + 2 ≤ S.q by omega)
    linarith
  · exact_mod_cast S.mult_pos
  · positivity
  · exact_mod_cast S.rho_lt_mult
  · exact h2Z
  · exact hkZ

/-- No equality table can have its minimizers in a consecutive pair `{k,k+1}`
when `q≥9` and `3≤k≤q-3`. -/
lemma false_of_equality_pair (S : NS) (hq : 9 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {k : ℕ} (hk3 : 3 ≤ k) (hkq : k ≤ S.q - 3)
    (hpair : ∀ j, 1 ≤ j → j ≤ S.q →
      bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card → j = k ∨ j = k + 1)
    (hBneg : Bq S.q S.Pleft.card < 0)
    (heq : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ)) : False := by
  -- Since `n≥2`, choose a left primitive `b` different from `m`.
  have hmP : S.mult ∈ S.Pleft := GeneralProfileBands.mult_mem_Pleft_gen (by omega)
  have hcard : 0 < (S.Pleft.erase S.mult).card := by
    rw [Finset.card_erase_of_mem hmP]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  -- Force the two-level alternatives at `r=2` and `r=k`.
  have h2nat := repeated_power_level_pair_of_eq S (by omega) hn
    (k := k) (r := 2) (b := b) (by omega) (by omega) (by omega)
    hpair hBneg heq hb
  have hknat := repeated_power_level_pair_of_eq S (by omega) hn
    (k := k) (r := k) (b := b) (by omega) le_rfl (by omega)
    hpair hBneg heq hb
  have h2 := twoLevelBounds_of_nat_pair S (r := 2) (k := k) (b := b)
    (by omega) (by omega) (by omega) h2nat
  have hk := twoLevelBounds_of_nat_pair S (r := k) (k := k) (b := b)
    (by omega) le_rfl (by omega) hknat
  -- Apply the multi-minimizer arithmetic exclusion.
  apply multi_minimizer_arithmetic_forbidden
    (q := (S.q : ℤ)) (k := (k : ℤ)) (m := (S.mult : ℤ))
    (b := (b : ℤ)) (rho := (S.rho : ℤ))
  · exact_mod_cast hq
  · exact_mod_cast hk3
  · have hki : (k : ℤ) + 3 ≤ (S.q : ℤ) := by exact_mod_cast (show k + 3 ≤ S.q by omega)
    linarith
  · exact_mod_cast S.mult_pos
  · positivity
  · exact_mod_cast S.rho_lt_mult
  · exact h2
  · exact hk


/-- Any single extreme normalized band table with a minimizer in the interior
is impossible. -/
lemma false_of_extreme_table (S : NS) (hq : 7 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {k : ℕ} (hk3 : 3 ≤ k) (hkq : k ≤ S.q - 2)
    (hext : ∀ r w, 2 ≤ r → r ≤ S.q → 1 ≤ w → w ≤ rowW S.q r →
      GeneralProfileBands.gLam S r w = extreme S.q k r w) : False := by
  -- Choose a non-`m` left primitive, exactly as in the general equality proof.
  have hmP : S.mult ∈ S.Pleft := GeneralProfileBands.mult_mem_Pleft_gen (by omega)
  have hcard : 0 < (S.Pleft.erase S.mult).card := by
    rw [Finset.card_erase_of_mem hmP]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  -- Read the full/zero entries directly from the extreme array and force levels.
  have hlevel : ∀ r, 2 ≤ r → r ≤ k → S.inLevel (r + S.q - k) (r * b) := by
    intro r hr hrk
    have hentries : UniqueEntries S.q k r (GeneralProfileBands.gLam S) := by
      constructor
      · rw [hext r (S.q - k + 1) hr (by omega) (by omega) (by unfold rowW; omega)]
        exact extreme_full S.q k r hr hrk (by omega)
      · rw [hext r (S.q - k) hr (by omega) (by omega) (by unfold rowW; omega)]
        exact extreme_unique_zero S.q k r
    have hfull := gBand_eq_choose_of_gLam_eq_one S hn
      (r := r) (w := S.q - k + 1) (by omega) hentries.1
    have hzero := gBand_eq_zero_of_gLam_eq_zero S hn
      (r := r) (w := S.q - k) (by omega) hentries.2
    exact repeated_power_level_unique S (by omega) hr hrk (by omega) hb hfull hzero
  have h2nat := hlevel 2 (by omega) (by omega)
  have hknat := hlevel k (by omega) le_rfl
  have hkidx : k + S.q - k = S.q := by omega
  rw [hkidx] at hknat
  -- Cast the two shifted levels to integers.
  have h2Z := shiftedLevel_of_inLevel (S := S) (j := 2 + S.q - k)
    (x := 2 * b) (by omega) h2nat
  have hj2 : ((2 + S.q - k : ℕ) : ℤ) = (S.q : ℤ) - (k : ℤ) + 2 := by
    rw [Nat.cast_sub (by omega : k ≤ 2 + S.q)]
    push_cast
    ring
  rw [hj2] at h2Z
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h2Z
  have hkZ := shiftedLevel_of_inLevel (S := S) (j := S.q)
    (x := k * b) (by omega) hknat
  norm_num only [Nat.cast_mul] at hkZ
  -- The unique-minimizer arithmetic applies to this extreme array's index.
  apply unique_minimizer_arithmetic_forbidden
    (q := (S.q : ℤ)) (k := (k : ℤ)) (m := (S.mult : ℤ))
    (b := (b : ℤ)) (rho := (S.rho : ℤ))
  · exact_mod_cast hq
  · exact_mod_cast hk3
  · have hki : (k : ℤ) + 2 ≤ (S.q : ℤ) := by exact_mod_cast (show k + 2 ≤ S.q by omega)
    linarith
  · exact_mod_cast S.mult_pos
  · positivity
  · exact_mod_cast S.rho_lt_mult
  · exact h2Z
  · exact hkZ

/-- At `n=2`, every normalized band entry is Boolean, hence the normalized
band table is a Boolean staircase. -/
lemma isBoolStair_gLam_n_two (S : NS) (hq : 4 ≤ S.q)
    (hn : S.Pleft.card = 2) : IsBoolStair S.q (GeneralProfileBands.gLam S) := by
  -- Start with the real staircase constraints.
  have hn2 : 2 ≤ S.Pleft.card := by omega
  have hlam := Paper8.isStairTable_gLam S hq hn2
  refine ⟨hlam.zero, ?_, hlam.wmono, hlam.rmono⟩
  intro r w hr2 hrq hw1 hwW
  -- For `n=2`, `B_r=C(r,r)=1`.
  have harg : 2 + r - 2 = r := by omega
  have hgB : GeneralProfileBands.gB S.Pleft.card r = 1 := by
    unfold GeneralProfileBands.gB
    rw [hn, harg, Nat.choose_self]
  -- Thus the normalized entry is literally the natural band count.
  have hval : GeneralProfileBands.gLam S r w =
      (GeneralProfileBands.gBand S w r : ℚ) := by
    rw [GeneralProfileBands.gLam_def (by omega : w ≠ 0), hgB]
    norm_num
  have hnon := hlam.nonneg r w hr2 hrq hw1 hwW
  have hle := hlam.le_one r w hr2 hrq hw1 hwW
  rw [hval] at hnon hle
  have hleNat : GeneralProfileBands.gBand S w r ≤ 1 := by exact_mod_cast hle
  -- A natural number in `[0,1]` is either zero or one.
  rcases (by omega : GeneralProfileBands.gBand S w r = 0 ∨
      GeneralProfileBands.gBand S w r = 1) with h | h
  · left
    rw [hval, h]
    norm_num
  · right
    rw [hval, h]
    norm_num

/- Reused from D3's independently compiled arithmetic candidate: only the
minimizer range and consecutive-minimizer facts needed by `thm:strict`. -/
/-- The binomial coefficient `C_k = C(n+k-1,k)` as a natural number. -/
def strictC (n k : ℕ) : ℕ := Nat.choose (n + k - 1) k

/-- `k` is a minimizing index of the Paper 6 summands on `[1,q]`. -/
def IsStrictMinimizer (q n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ q ∧ ∀ j, 1 ≤ j → j ≤ q → bTerm q n k ≤ bTerm q n j


/-- The first summand is strictly positive for `q,n ≥ 2`. -/
lemma strict_bTerm_one_pos (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    0 < bTerm q n 1 := by
  -- `C(n,1)=n`, so the product has positive factors `q-1` and `n²-n`.
  unfold bTerm
  simp only [Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_one]
  have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hnpos : (0 : ℤ) < (n : ℤ) ^ 2 - (n : ℤ) := by
    have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℤ) - 1)]
  exact mul_pos hqpos hnpos

/-- The second summand is strictly positive for `q ≥ 3` and `n ≥ 2`. -/
lemma strict_bTerm_two_pos (q n : ℕ) (hq : 3 ≤ q) (hn : 2 ≤ n) :
    0 < bTerm q n 2 := by
  -- The factorial identity `2*C(n+1,2)=n*(n+1)` gives `C(n+1,2)<n²`.
  have hchoose := Nat.two_mul_choose_two (n + 1)
  have hchooseZ : 2 * (Nat.choose (n + 1) 2 : ℤ) =
      ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by exact_mod_cast hchoose
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hlt : (Nat.choose (n + 1) 2 : ℤ) < (n : ℤ) ^ 2 := by
    push_cast at hchooseZ
    nlinarith
  unfold bTerm
  have hqpos : (0 : ℤ) < ((q - 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 2)
  have harg : n + 2 - 1 = n + 1 := by omega
  rw [harg]
  exact mul_pos hqpos (sub_pos.mpr hlt)

/-- The last summand `k=q` vanishes. -/
lemma strict_bTerm_q_eq_zero (q n : ℕ) : bTerm q n q = 0 := by
  -- The natural factor `q-q` is zero.
  unfold bTerm
  simp

/-- At `n ≥ 3`, the third summand is strictly negative for `q ≥ 4`. -/
lemma strict_bTerm_three_neg (q n : ℕ) (hq : 4 ≤ q) (hn : 3 ≤ n) :
    bTerm q n 3 < 0 := by
  -- Use `C(n+2,3)=n²+C(n,3)` and positivity of `C(n,3)`.
  have hchoose := GeneralProfileBands.choose_add_two_three n
  have hchooseZ : (Nat.choose (n + 2) 3 : ℤ) =
      (n : ℤ) ^ 2 + (Nat.choose n 3 : ℤ) := by exact_mod_cast hchoose
  have hcposNat : 0 < Nat.choose n 3 := Nat.choose_pos (by omega)
  have hcpos : (0 : ℤ) < (Nat.choose n 3 : ℤ) := by exact_mod_cast hcposNat
  have hqpos : (0 : ℤ) < ((q - 3 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 3)
  have hneg : (n : ℤ) ^ 2 - (Nat.choose (n + 2) 3 : ℤ) < 0 := by linarith
  unfold bTerm
  have harg : n + 3 - 1 = n + 2 := by omega
  rw [harg]
  exact mul_neg_of_pos_of_neg hqpos hneg

/-- At `n=2`, the fourth summand is strictly negative for `q ≥ 5`. -/
lemma strict_bTerm_four_neg_n_two (q : ℕ) (hq : 5 ≤ q) : bTerm q 2 4 < 0 := by
  -- This is the exact value `-(q-4)`.
  have harg : 2 + 4 - 1 = 5 := by norm_num
  unfold bTerm
  rw [harg]
  have hqpos : (0 : ℤ) < ((q - 4 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 4)
  norm_num [Nat.choose]
  omega

/-- There is always a strictly negative summand in the range of Paper 11. -/
lemma strict_exists_bTerm_neg (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ q ∧ bTerm q n j < 0 := by
  -- Use the third summand except in the binary case, where the fourth works.
  by_cases hn3 : 3 ≤ n
  · exact ⟨3, by omega, by omega, strict_bTerm_three_neg q n (by omega) hn3⟩
  · have hn2 : n = 2 := by omega
    subst n
    exact ⟨4, by omega, by omega, strict_bTerm_four_neg_n_two q (by omega)⟩

/-- The summand at `q-2` lies strictly below the summand at `q-1`. -/
lemma strict_bTerm_qsub2_lt_qsub1 (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) : bTerm q n (q - 2) < bTerm q n (q - 1) := by
  -- Start with Paper 8's exact consecutive-difference identity.
  have hdiff := Paper8.bTerm_sub_succ_mul q n (q - 2) (by omega) (by omega)
  have hidx1 : q - (q - 2) - 1 = 1 := by omega
  rw [hidx1] at hdiff
  have hq1 : q - 2 + 1 = q - 1 := by omega
  rw [hq1] at hdiff
  -- Rewrite its right side using `(q-n)C(n+q-3,q-2)>n²(q-1)`.
  have hineq := Paper8.choose_ineq_q_ge_7 q n hq hn hnq
  have hdiff' : ((q - 1 : ℕ) : ℤ) * (bTerm q n (q - 2) - bTerm q n (q - 1)) =
      ((q - 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 -
        (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((q - n : ℕ) : ℤ) := by
    rw [hdiff]
    have hchoose_idx : n + (q - 2) - 1 = n + q - 3 := by omega
    rw [hchoose_idx]
    have hsub : (q : ℤ) - (n : ℤ) = ((q - n : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : n ≤ q)]
    have hterm : (1 : ℤ) * (n : ℤ) - (q : ℤ) = -((q - n : ℕ) : ℤ) := by
      rw [← hsub]
      ring
    norm_num only [Nat.cast_one]
    rw [hterm]
    ring
  -- The product with positive `q-1` is negative, hence so is the difference.
  have hneg : ((q - 1 : ℕ) : ℤ) * (bTerm q n (q - 2) - bTerm q n (q - 1)) < 0 := by
    rw [hdiff']
    nlinarith
  have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hsubneg : bTerm q n (q - 2) - bTerm q n (q - 1) < 0 := by
    by_contra hge
    push_neg at hge
    exact (not_lt_of_ge (mul_nonneg (le_of_lt hqpos) hge)) hneg
  linarith

/-- Every minimizing index lies between `3` and `q-2`. -/
lemma strict_minimizer_range {q n k : ℕ} (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1)
    (hk : IsStrictMinimizer q n k) : 3 ≤ k ∧ k ≤ q - 2 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  obtain ⟨j, hj1, hjq, hjneg⟩ := strict_exists_bTerm_neg q n hq hn
  have hkneg : bTerm q n k < 0 := lt_of_le_of_lt (hmin j hj1 hjq) hjneg
  -- The indices `1`, `2`, and `q` are excluded by their nonnegative values.
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · exact (not_lt_of_ge (le_of_lt (strict_bTerm_one_pos q n (by omega) hn))) hkneg
    · exact (not_lt_of_ge (le_of_lt (strict_bTerm_two_pos q n (by omega) hn))) hkneg
  have hkq1 : k ≤ q - 1 := by
    by_contra hgt
    have hkqeq : k = q := by omega
    subst k
    rw [strict_bTerm_q_eq_zero] at hkneg
    exact (lt_irrefl 0) hkneg
  -- The index `q-1` is excluded by the strict descent from `q-2`.
  have hkq2 : k ≤ q - 2 := by
    by_contra hgt
    have hkqeq : k = q - 1 := by omega
    subst k
    exact (not_lt_of_ge (hmin (q - 2) (by omega) (by omega)))
      (strict_bTerm_qsub2_lt_qsub1 q n hq hn hnq)
  exact ⟨hk3, hkq2⟩


/-- Once a consecutive difference is nonpositive, the next difference is negative. -/
lemma strict_bTerm_diff_neg_of_nonpos {q n k : ℕ} (hn : 2 ≤ n) (hk : k + 2 ≤ q)
    (hD : bTerm q n k - bTerm q n (k + 1) ≤ 0) :
    bTerm q n (k + 1) - bTerm q n (k + 2) < 0 := by
  -- Name the two binomial coefficients and the residual `X=q-(q-k-1)n`.
  let C : ℤ := (strictC n k : ℤ)
  let D : ℤ := (strictC n (k + 1) : ℤ)
  let a : ℤ := ((q - k - 1 : ℕ) : ℤ)
  let X : ℤ := (q : ℤ) - a * (n : ℤ)
  -- Rewrite the first exact difference identity with these abbreviations.
  have h1 := Paper8.bTerm_sub_succ_mul q n k (by omega) (by omega)
  have h1' : ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) =
      ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 + C * (a * (n : ℤ) - (q : ℤ)) := by
    simpa [C, a, strictC] using h1
  have hleft : ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
  rw [h1'] at hleft
  -- The first nonpositive difference is equivalent to `(k+1)n² ≤ C X`.
  have hsign : C * (a * (n : ℤ) - (q : ℤ)) = -C * X := by
    dsimp [X]
    ring
  rw [hsign] at hleft
  have hupper : ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 ≤ C * X := by
    linarith
  -- Both `C` and `X` are positive in this situation.
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < strictC n k := by
      unfold strictC
      exact Nat.choose_pos (by omega)
    exact_mod_cast this
  have hX : 0 < X := by
    by_contra hnot
    have hX0 : X ≤ 0 := le_of_not_gt hnot
    have hnonneg : 0 ≤ C * (a * (n : ℤ) - (q : ℤ)) := by
      apply mul_nonneg (le_of_lt hC)
      dsimp [X] at hX0
      linarith
    have hfirst : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 := by positivity
    linarith
  -- The binomial stepping identity in integer form.
  have hstepNat := Paper8.choose_step_mul (n := n) (k := k) (by omega : 1 ≤ n)
  have hstepZ : ((k + 1 : ℕ) : ℤ) * (strictC n (k + 1) : ℤ) =
      ((n + k : ℕ) : ℤ) * (strictC n k : ℤ) := by
    unfold strictC
    have harg : n + (k + 1) - 1 = n + k := by omega
    rw [harg]
    exact_mod_cast hstepNat
  have hstep : ((k + 1 : ℕ) : ℤ) * D =
      ((n : ℤ) + (k : ℤ)) * C := by
    simpa only [D, C, Nat.cast_add, Nat.cast_one] using hstepZ
  -- Algebraically, `(n+k)(X+n) > (k+2)X` for `n ≥ 2` and `X>0`.
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hpoly : (((k + 2 : ℕ) : ℤ)) * X <
      ((n : ℤ) + (k : ℤ)) * (X + (n : ℤ)) := by
    have hnonneg : 0 ≤ ((n : ℤ) - 2) * X :=
      mul_nonneg (by linarith) (le_of_lt hX)
    have hpos : 0 < (n : ℤ) * ((n : ℤ) + (k : ℤ)) := by positivity
    push_cast
    nlinarith
  -- Multiply the two comparisons and combine them using the step identity.
  have hmul1 := mul_lt_mul_of_pos_left hpoly hC
  have hmul2 := mul_le_mul_of_nonneg_left hupper
    (show (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) by positivity)
  have hbig : ((k + 1 : ℕ) : ℤ) *
      (((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2) <
      ((k + 1 : ℕ) : ℤ) * (D * (X + (n : ℤ))) := by
    calc
      ((k + 1 : ℕ) : ℤ) * (((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2)
          = ((k + 2 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2) := by ring
      _ ≤ ((k + 2 : ℕ) : ℤ) * (C * X) := hmul2
      _ = C * (((k + 2 : ℕ) : ℤ) * X) := by ring
      _ < C * (((n : ℤ) + (k : ℤ)) * (X + (n : ℤ))) := hmul1
      _ = (((k + 1 : ℕ) : ℤ) * D) * (X + (n : ℤ)) := by rw [hstep]; ring
      _ = ((k + 1 : ℕ) : ℤ) * (D * (X + (n : ℤ))) := by ring
  have hbracket : ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 < D * (X + (n : ℤ)) := by
    exact (mul_lt_mul_iff_of_pos_left (show (0 : ℤ) < ((k + 1 : ℕ) : ℤ) by positivity)).mp hbig
  -- Rewrite the next difference identity; its right side is now negative.
  have h2 := Paper8.bTerm_sub_succ_mul q n (k + 1) (by omega) (by omega)
  rw [show k + 1 + 1 = k + 2 by omega] at h2
  have ha' : ((q - (k + 1) - 1 : ℕ) : ℤ) = a - 1 := by
    have hnat : q - (k + 1) - 1 = (q - k - 1) - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ q - k - 1)]
    dsimp [a]
  have h2' : ((k + 2 : ℕ) : ℤ) * (bTerm q n (k + 1) - bTerm q n (k + 2)) =
      ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 - D * (X + (n : ℤ)) := by
    calc
      ((k + 2 : ℕ) : ℤ) * (bTerm q n (k + 1) - bTerm q n (k + 2))
          = ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 +
              D * (((q - (k + 1) - 1 : ℕ) : ℤ) * (n : ℤ) - (q : ℤ)) := by
                simpa [D, strictC] using h2
      _ = ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 - D * (X + (n : ℤ)) := by
        rw [ha']
        dsimp [X]
        ring
  have hnext : ((k + 2 : ℕ) : ℤ) * (bTerm q n (k + 1) - bTerm q n (k + 2)) < 0 := by
    rw [h2']
    linarith
  -- Cancel the positive multiplier `k+2`.
  by_contra hnonneg
  have hnonneg' : 0 ≤ bTerm q n (k + 1) - bTerm q n (k + 2) := le_of_not_gt hnonneg
  exact (not_lt_of_ge (mul_nonneg (by positivity) hnonneg')) hnext

/-- Two minimizing indices are either equal or consecutive. -/
lemma strict_minimizers_eq_or_consecutive {q n k l : ℕ} (hn : 2 ≤ n)
    (hk : IsStrictMinimizer q n k) (hl : IsStrictMinimizer q n l) : k = l ∨ k + 1 = l ∨ l + 1 = k := by
  -- It suffices to rule out a gap `k+2 ≤ l` when `k<l`; symmetry gives the other gap.
  have hforward : ∀ a b : ℕ, IsStrictMinimizer q n a → IsStrictMinimizer q n b → a < b →
      a + 1 = b := by
    intro a b ha hb hab
    by_contra hgap
    have hab2 : a + 2 ≤ b := by omega
    have hbq : b ≤ q := hb.2.1
    -- From `a` minimal, `D_a ≤ 0`; from `b` minimal, `D_{b-1} ≥ 0`.
    have hDa : bTerm q n a - bTerm q n (a + 1) ≤ 0 := by
      have hle := ha.2.2 (a + 1) (by omega) (by omega)
      linarith
    -- Propagate strict negativity from `a` up to `b-1`.
    have hprop : ∀ d : ℕ, d ≤ b - (a + 1) →
        bTerm q n (a + d) - bTerm q n (a + d + 1) < 0 ∨ d = 0 := by
      intro d
      induction d with
      | zero => intro _; right; rfl
      | succ d ih =>
          intro hd
          left
          have hd' : d ≤ b - (a + 1) := by omega
          rcases ih hd' with hprev | rfl
          · have hstep := strict_bTerm_diff_neg_of_nonpos (q := q) (n := n)
              (k := a + d) hn (by omega) (le_of_lt hprev)
            have hidx1 : a + d + 1 = a + (d + 1) := by omega
            have hidx2 : a + d + 2 = a + (d + 1) + 1 := by omega
            simpa [hidx1, hidx2] using hstep
          · exact strict_bTerm_diff_neg_of_nonpos (q := q) (n := n) (k := a) hn
              (by omega) hDa
    have hlast := hprop (b - (a + 1)) le_rfl
    have hpos : b - (a + 1) ≠ 0 := by omega
    have hneg : bTerm q n (a + (b - (a + 1))) -
        bTerm q n (a + (b - (a + 1)) + 1) < 0 := by
      rcases hlast with h | h
      · exact h
      · exact (hpos h).elim
    have hidx1 : a + (b - (a + 1)) = b - 1 := by omega
    have hidx2 : b - 1 + 1 = b := by omega
    rw [hidx1, hidx2] at hneg
    have hDb : 0 ≤ bTerm q n (b - 1) - bTerm q n b := by
      have hle := hb.2.2 (b - 1) (by omega) (by omega)
      linarith
    linarith
  by_cases hkl : k < l
  · exact Or.inr (Or.inl (hforward k l hk hl hkl))
  by_cases hlk : l < k
  · exact Or.inr (Or.inr (hforward l k hl hk hlk))
  · exact Or.inl (by omega)




/-- An index whose summand equals `Bq` is a global minimizer on `[1,q]`. -/
lemma isStrictMinimizer_of_bTerm_eq {q n j : ℕ} (hj1 : 1 ≤ j) (hjq : j ≤ q)
    (hj : bTerm q n j = Bq q n) : IsStrictMinimizer q n j := by
  refine ⟨hj1, hjq, ?_⟩
  intro i hi1 hiq
  rw [hj]
  exact Bq_le_bTerm (q := q) (n := n) (k := i) (by omega) hi1 hiq

/-- The actual minimizer supplied by `exists_bTerm_eq_Bq`, packaged with the
bounds and the global minimum property. -/
lemma exists_strictMinimizer (q n : ℕ) (hq : 1 ≤ q) :
    ∃ k, IsStrictMinimizer q n k ∧ bTerm q n k = Bq q n := by
  obtain ⟨k, hk, hval⟩ := exists_bTerm_eq_Bq (q := q) (n := n) hq
  rw [Finset.mem_Icc] at hk
  exact ⟨k, isStrictMinimizer_of_bTerm_eq hk.1 hk.2 hval, hval⟩

/-- In the binary case, equality gives one Boolean extreme array, whose
minimizer is excluded by `false_of_extreme_table`. -/
lemma false_of_equality_n_two (S : NS) (hq : 7 ≤ S.q)
    (hn : S.Pleft.card = 2) (hnq : S.Pleft.card ≤ S.q - 1)
    (heq : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ)) : False := by
  -- The whole table is Boolean, so no convex-combination analysis is needed.
  have hn2 : 2 ≤ S.Pleft.card := by omega
  have hb := isBoolStair_gLam_n_two S (by omega) hn
  obtain ⟨k, hk1, hkq, hkmin, hext⟩ :=
    bool_eq_extreme S.q S.Pleft.card (by omega) hn2
      (GeneralProfileBands.gLam S) hb heq
  have hk := isStrictMinimizer_of_bTerm_eq hk1 hkq hkmin
  have hkrange := strict_minimizer_range hq hn2 hnq hk
  exact false_of_extreme_table S hq hn2 hkrange.1 hkrange.2 hext

/-- At depths seven and eight, no consecutive pair can minimize in the range
`2≤n≤q-1`.  This is the explicit finite check used in Step 5 of the paper. -/
lemma no_consecutive_minimizers_q78 {q n k : ℕ}
    (hq7 : 7 ≤ q) (hq8 : q ≤ 8) (hn3 : 3 ≤ n) (hnq : n ≤ q - 1)
    (hk : IsStrictMinimizer q n k) (hnext : IsStrictMinimizer q n (k + 1)) : False := by
  -- Both minimizers have the same summand value.
  have heq : bTerm q n k = bTerm q n (k + 1) := by
    apply le_antisymm
    · exact hk.2.2 (k + 1) (by omega) hnext.2.1
    · exact hnext.2.2 k hk.1 hk.2.1
  -- The hypotheses bound `q,n,k` to a tiny finite box.
  have hkq := hk.2.1
  have hnextq := hnext.2.1
  interval_cases q <;> interval_cases n <;> interval_cases k <;>
    norm_num [bTerm, Nat.choose] at heq <;> omega


/-- The explicit finite proposition checked in depths seven and eight. -/
def Q78AdjacentNonTieCheck : Prop :=
  ∀ q n k : ℕ, 7 ≤ q → q ≤ 8 → 3 ≤ n → n ≤ q - 1 →
    IsStrictMinimizer q n k → IsStrictMinimizer q n (k + 1) → False

/-- The finite proposition holds by the kernel-checked integer computation. -/
theorem q78AdjacentNonTieCheck : Q78AdjacentNonTieCheck := by
  intro q n k hq7 hq8 hn3 hnq hk hnext
  exact no_consecutive_minimizers_q78 hq7 hq8 hn3 hnq hk hnext

/-- **Theorem `thm:strict`.**  For depth `q≥7` and `2≤n≤q-1`, the
profile-corrected band bound has integer margin at least one. -/
theorem thm_strict (S : NS) (hq : 7 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hnq : S.Pleft.card ≤ S.q - 1) :
    Bq S.q S.Pleft.card + 1 ≤
      S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) := by
  -- The ordinary band bound leaves only the equality case to exclude.
  have hband := Paper8.thm_band S (by omega : 4 ≤ S.q) (by omega : 1 ≤ S.Pleft.card)
  by_contra hnot
  push_neg at hnot
  have heqInt : S.W0 - (S.rho : ℤ) +
      (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) = Bq S.q S.Pleft.card := by
    omega
  -- Convert integer equality to equality of the normalized staircase value.
  have heq : Fval S.q S.Pleft.card (GeneralProfileBands.gLam S) =
      (Bq S.q S.Pleft.card : ℚ) := by
    rw [← Paper8.cast_bandexp_eq_Fval S (by omega : 4 ≤ S.q) hn]
    exact_mod_cast heqInt
  -- In this range `Bq<Phi≤0`.
  have hlt := (Paper8.cor_noattain S.q S.Pleft.card hq hn hnq).1
  have hlast := Paper8.bTerm_last_eq_Phi_le_zero S.q S.Pleft.card (by omega) hn
  have hPhi : FinalConditional.Phi S.q S.Pleft.card ≤ 0 := by
    rw [← hlast.1]
    exact hlast.2
  have hBneg : Bq S.q S.Pleft.card < 0 := hlt.trans_le hPhi
  -- The binary case is handled by direct Boolean equality extraction.
  by_cases hn_two : S.Pleft.card = 2
  · exact false_of_equality_n_two S hq hn_two hnq heq
  have hn3 : 3 ≤ S.Pleft.card := by omega
  -- Choose an actual minimizing index when `n≥3`.
  obtain ⟨k, hk, hkval⟩ := exists_strictMinimizer S.q S.Pleft.card (by omega)
  have hkrange := strict_minimizer_range hq hn hnq hk
  by_cases hother : ∃ l, IsStrictMinimizer S.q S.Pleft.card l ∧ l ≠ k
  · -- A second minimizer is consecutive to the chosen one.
    obtain ⟨l, hl, hlk⟩ := hother
    have hlr := strict_minimizer_range hq hn hnq hl
    have hconsec := strict_minimizers_eq_or_consecutive hn hk hl
    have hkl : k + 1 = l ∨ l + 1 = k := by
      rcases hconsec with heq | h | h
      · exact (hlk heq.symm).elim
      · exact Or.inl h
      · exact Or.inr h
    -- Depths seven and eight are settled by the finite non-tie check.
    by_cases hq9 : 9 ≤ S.q
    · -- For `q≥9`, either orientation gives the paired geometric contradiction.
      rcases hkl with hkl | hlk
      · subst l
        have hpair : ∀ j, 1 ≤ j → j ≤ S.q →
            bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card →
              j = k ∨ j = k + 1 := by
          intro j hj1 hjq hjval
          have hj := isStrictMinimizer_of_bTerm_eq hj1 hjq hjval
          have hjk := strict_minimizers_eq_or_consecutive hn hj hk
          have hjl := strict_minimizers_eq_or_consecutive hn hj hl
          rcases hjk with h | h | h <;> rcases hjl with h' | h' | h' <;> omega
        exact false_of_equality_pair S hq9 hn hkrange.1 (by omega) hpair hBneg heq
      · have hpair : ∀ j, 1 ≤ j → j ≤ S.q →
            bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card →
              j = l ∨ j = l + 1 := by
          intro j hj1 hjq hjval
          have hj := isStrictMinimizer_of_bTerm_eq hj1 hjq hjval
          have hjk := strict_minimizers_eq_or_consecutive hn hj hk
          have hjl := strict_minimizers_eq_or_consecutive hn hj hl
          rcases hjk with h | h | h <;> rcases hjl with h' | h' | h' <;> omega
        exact false_of_equality_pair S hq9 hn hlr.1 (by omega) hpair hBneg heq
    · -- Otherwise `q=7` or `q=8`; orient the pair and compute exactly.
      have hq8 : S.q ≤ 8 := by omega
      rcases hkl with hkl | hlk
      · have hl' : IsStrictMinimizer S.q S.Pleft.card (k + 1) := by
          simpa [hkl] using hl
        exact q78AdjacentNonTieCheck S.q S.Pleft.card k hq hq8 hn3 hnq hk hl'
      · have hk' : IsStrictMinimizer S.q S.Pleft.card (l + 1) := by
          simpa [hlk] using hk
        exact q78AdjacentNonTieCheck S.q S.Pleft.card l hq hq8 hn3 hnq hl hk' 
  · -- With no second minimizer, the chosen index is globally unique.
    have hunique : ∀ j, 1 ≤ j → j ≤ S.q →
        bTerm S.q S.Pleft.card j = Bq S.q S.Pleft.card → j = k := by
      intro j hj1 hjq hjval
      have hj := isStrictMinimizer_of_bTerm_eq hj1 hjq hjval
      by_contra hjk
      exact hother ⟨j, hj, hjk⟩
    exact false_of_equality_unique S hq hn hkrange.1 hkrange.2 hunique hBneg heq


/-- The non-attainment gap in the profile-corrected band theorem. -/
noncomputable def strictDelta (S : NS) : ℤ :=
  S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) -
    Bq S.q S.Pleft.card

/-- **Corollary `cor:strictnonattain`.**  The shifted band bound is strict,
and in particular the concentrated unshifted bound has margin at least one. -/
theorem cor_strictnonattain (S : NS) (hq : 7 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hnq : S.Pleft.card ≤ S.q - 1) :
    Bq S.q S.Pleft.card - (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) + 1 ≤
      S.W0 - (S.rho : ℤ) := by
  -- Move the profile correction to the right side of `thm:strict`.
  have h := thm_strict S hq hn hnq
  omega

/-- Concentrated form of `cor:strictnonattain`. -/
theorem cor_strictnonattain_concentrated (S : NS) (hq : 7 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) (hnq : S.Pleft.card ≤ S.q - 1)
    (hconc : IsConcentrated S) : Bq S.q S.Pleft.card + 1 ≤ S.W0 - (S.rho : ℤ) := by
  -- Concentration makes `Lp=0`, so the correction disappears.
  have h := cor_strictnonattain S hq hn hnq
  have hLp : GeneralProfileBands.Lp S = 0 :=
    Paper6Corrected.Lp_eq_zero_of_concentrated (S := S) hconc
  rw [hLp] at h
  norm_num at h
  exact h

/-- **Corollary `cor:equality`.**  If the unshifted value `W0` equals `Bq`,
its gap `δ` is `nLp-ρ`, with `1≤δ≤nLp`; consequently `ρ≤nLp-1`, `Lp≥1`,
and the profile is non-concentrated. -/
theorem cor_equality (S : NS) (hq : 7 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hnq : S.Pleft.card ≤ S.q - 1) (hW : S.W0 = Bq S.q S.Pleft.card) :
    1 ≤ strictDelta S ∧
      strictDelta S = (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - S.rho ∧
      strictDelta S ≤ (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) ∧
      (S.rho : ℤ) ≤ (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - 1 ∧
      1 ≤ GeneralProfileBands.Lp S ∧ ¬ IsConcentrated S := by
  -- The strict theorem gives the lower bound on `δ`.
  have hstrict := thm_strict S hq hn hnq
  have hdlow : 1 ≤ strictDelta S := by
    unfold strictDelta
    omega
  -- The hypothesis `W0=Bq` simplifies `δ` to `nLp-ρ`.
  have hdeq : strictDelta S =
      (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - S.rho := by
    unfold strictDelta
    rw [hW]
    ring
  -- Nonnegativity of `ρ` gives the upper bound on `δ`.
  have hdhigh : strictDelta S ≤
      (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) := by
    rw [hdeq]
    have hrho0 : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
    omega
  -- Rearrange `1≤nLp-ρ` as `ρ≤nLp-1`.
  have hrho : (S.rho : ℤ) ≤
      (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) - 1 := by
    omega
  -- Positivity of `n` turns `1≤nLp` into `1≤Lp`.
  have hnZ : (1 : ℤ) ≤ (S.Pleft.card : ℤ) := by exact_mod_cast (by omega : 1 ≤ S.Pleft.card)
  have hLpZ : (1 : ℤ) ≤ (GeneralProfileBands.Lp S : ℤ) := by
    by_contra hnot
    have hLp0 : (GeneralProfileBands.Lp S : ℤ) = 0 := by
      have : (GeneralProfileBands.Lp S : ℤ) ≤ 0 := by omega
      exact le_antisymm this (by positivity)
    rw [hLp0] at hdhigh
    norm_num at hdhigh
    omega
  have hLp : 1 ≤ GeneralProfileBands.Lp S := by exact_mod_cast hLpZ
  -- A concentrated profile would force `Lp=0`, contradicting `Lp≥1`.
  have hnconc : ¬ IsConcentrated S := by
    intro hconc
    have hzero := Paper6Corrected.Lp_eq_zero_of_concentrated (S := S) hconc
    omega
  exact ⟨hdlow, hdeq, hdhigh, hrho, hLp, hnconc⟩


end NumericalSemigroup.Paper11
