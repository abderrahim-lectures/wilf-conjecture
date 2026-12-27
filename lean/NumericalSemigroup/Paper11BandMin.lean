import NumericalSemigroup.Paper8Equality

/-!
# Paper 11: the exact band minimum for concentrated profiles

This candidate proves `lem:window`, `lem:concexp`, and the Boolean/affine
core of `thm:bandmin`.  The normalized-table notation is inherited from
`Paper6Corrected`; all finite sums are over the exact staircase used there.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.Section5

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11

noncomputable section

/-! ## `lem:window`: support of the concentrated exact-length strata -/

/-- An exact-length `r` stratum element in a concentrated profile lies at or
above level `r`; the lower estimate uses only the lower bound `m` for every
left primitive summand. -/
lemma gbeta_eq_zero_of_lt_of_concentrated (S : NS) (hconc : IsConcentrated S)
    {j r : ℕ} (hr : 1 ≤ r) (hjr : j < r) :
    Depth5Gen.gbeta S S.Pleft j r = 0 := by
  classical
  -- It suffices to prove that the underlying stratum is empty.
  unfold Depth5Gen.gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Depth5Gen.mem_gStratum.mp hx with ⟨hxa, hxsum, -⟩
  -- Extract the level interval and the lower bound for an `r`-fold sum.
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxlev : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  rcases hxlev with ⟨hxlow, hxhigh⟩
  have hxge : r * S.mult ≤ x := sumExact_ge (Depth5Gen.Pleft_ge_mult S) hxsum
  -- If `j < r`, then `(j+1)m ≤ rm`, contradicting the two level estimates.
  have hj1r : j + 1 ≤ r := by omega
  have hmul : (j + 1) * S.mult ≤ r * S.mult :=
    Nat.mul_le_mul_right S.mult hj1r
  have hsub : (j + 1) * S.mult - S.rho ≤ r * S.mult - S.rho :=
    Nat.sub_le_sub_right hmul S.rho
  have hle : (j + 1) * S.mult - S.rho ≤ r * S.mult :=
    le_trans hsub (Nat.sub_le _ _)
  omega

/-- An exact-length `r` stratum element in a concentrated profile lies below
level `2r`.  Apéry membership removes every summand `m`; the remaining
summands lie in `X_1`, hence are strictly below `2m-ρ`. -/
lemma gbeta_eq_zero_of_two_mul_le_of_concentrated (S : NS)
    (hconc : IsConcentrated S) {j r : ℕ} (hr : 1 ≤ r) (hj : 2 * r ≤ j) :
    Depth5Gen.gbeta S S.Pleft j r = 0 := by
  classical
  -- It suffices to prove that the underlying stratum is empty.
  unfold Depth5Gen.gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Depth5Gen.mem_gStratum.mp hx with ⟨hxa, hxsum, -⟩
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
  have hxlev : S.inLevel j x := ((S.mem_Xlevel).1 hxX).2
  rcases hxlev with ⟨hxlow, hxhigh⟩
  have hxap : S.IsApery x := Xlevel_isApery hxX
  -- The Apéry condition supplies precisely the hypothesis of
  -- `sumExact_erase_mult`.
  have hxge : r * S.mult ≤ x := sumExact_ge (Depth5Gen.Pleft_ge_mult S) hxsum
  have hmx : S.mult ≤ x := by
    have hrm : S.mult ≤ r * S.mult := by
      simpa using Nat.mul_le_mul_right S.mult hr
    omega
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hbad
    rcases hxap.2 with hlt | hnotmem
    · omega
    · exact hnotmem hbad.2
  have hxer := sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hxsum hnot
  rw [hconc, erase_mult_firstLevelPrims] at hxer
  -- Every summand in `X_1` is below `2m-ρ`.
  have hBpos : 0 < 2 * S.mult - S.rho := by
    have := S.rho_lt_mult
    have := S.mult_pos
    omega
  have hX1lt : ∀ a ∈ S.Xlevel 1, a < 2 * S.mult - S.rho := by
    intro a ha
    exact ((S.mem_Xlevel).1 ha).2.2
  have hxlt : x < r * (2 * S.mult - S.rho) :=
    sumExact_lt_mul hBpos hX1lt hr hxer
  -- Remove the truncated subtraction in the product; since `r ≥ 1`, this
  -- yields the paper's sharp inequality `x+ρ < 2rm`.
  rw [Nat.mul_sub_left_distrib] at hxlt
  have hprod : r * (2 * S.mult) = 2 * r * S.mult := by ring
  rw [hprod] at hxlt
  have hrho : S.rho ≤ r * S.rho := by
    simpa using Nat.mul_le_mul_right S.rho hr
  have hxsharp : x + S.rho < 2 * r * S.mult := by omega
  -- On the other hand `j ≥ 2r` puts `x` at or above `2rm-ρ`.
  have hmul : 2 * r * S.mult ≤ j * S.mult := by
    have := Nat.mul_le_mul_right S.mult hj
    nlinarith
  have hsub : 2 * r * S.mult - S.rho ≤ j * S.mult - S.rho :=
    Nat.sub_le_sub_right hmul S.rho
  have hmr : S.mult ≤ r * S.mult := by
    simpa using Nat.mul_le_mul_right S.mult hr
  have hrhom : S.rho ≤ 2 * r * S.mult := by
    have := S.rho_lt_mult
    nlinarith
  have hadd : 2 * r * S.mult - S.rho + S.rho = 2 * r * S.mult :=
    Nat.sub_add_cancel hrhom
  omega

/-- **Paper 11, `lem:window`, support part.**  For `2 ≤ r ≤ q`, a
concentrated exact-length stratum `β_{j,r}` vanishes outside
`r ≤ j ≤ 2r-1`. -/
theorem lem_window_support (S : NS) (_hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) {j r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q)
    (hj : ¬ (r ≤ j ∧ j ≤ 2 * r - 1)) :
    Depth5Gen.gbeta S S.Pleft j r = 0 := by
  -- Split the negated interval membership into its two arithmetic sides.
  by_cases hjr : j < r
  · exact gbeta_eq_zero_of_lt_of_concentrated S hconc (by omega) hjr
  · have hupper : 2 * r ≤ j := by omega
    exact gbeta_eq_zero_of_two_mul_le_of_concentrated S hconc (by omega) hupper

/-- **Paper 11, `lem:window`, plateau part.**  Once `r ≤ w ≤ q+1-r`, the
band sum already contains every possibly nonzero stratum, so
`h_r^(w) = T_r`. -/
theorem lem_window (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hrw : r ≤ w)
    (hw : w ≤ S.q + 1 - r) :
    gBand S w r = gT S r := by
  classical
  -- Expand both band counts as sums of exact-length strata.
  rw [gBand_eq_sum_gbeta S (by omega) (by omega)]
  unfold gT
  -- The full sum over `[r,q]` reduces to the band's initial sum; every term
  -- omitted from the latter lies above level `2r-1` and hence vanishes.
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hmin : min S.q (r + w - 1) ≤ S.q := min_le_left _ _
    exact le_trans hj.2 hmin
  · intro j hjfull hjnot
    rw [Finset.mem_Icc] at hjfull
    have hjmin : ¬ j ≤ min S.q (r + w - 1) := by
      intro hle
      exact hjnot (Finset.mem_Icc.mpr ⟨hjfull.1, hle⟩)
    have hjlarge : 2 * r ≤ j := by
      have hwr : 2 * r - 1 ≤ r + w - 1 := by omega
      by_contra hnot
      have hjle : j ≤ 2 * r - 1 := by omega
      have hjle' : j ≤ r + w - 1 := le_trans hjle hwr
      exact hjmin (le_min hjfull.2 hjle')
    exact gbeta_eq_zero_of_two_mul_le_of_concentrated S hconc (by omega) hjlarge

/-- The normalized form of the plateau: all entries with `r ≤ w ≤ W_r` in a
row are equal. -/
lemma gLam_window (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) (hrw : r ≤ w)
    (hw : w ≤ rowW S.q r) :
    gLam S r w = gLam S r (rowW S.q r) := by
  -- Both widths are positive, so the normalized entries are ratios of bands.
  have hw0 : w ≠ 0 := by omega
  have hW0 : rowW S.q r ≠ 0 := by unfold rowW; omega
  rw [gLam_def hw0, gLam_def hW0]
  -- The plateau identifies their numerators; the maximal entry is `T_r`.
  have hrW : r ≤ rowW S.q r := le_trans hrw hw
  have hleft : gBand S w r = gT S r :=
    lem_window S hq hconc hr2 hrq hrw (by simpa [rowW] using hw)
  have hright : gBand S (rowW S.q r) r = gT S r := by
    rw [show rowW S.q r = S.q - r + 1 by unfold rowW; omega]
    exact gBand_max_width S hrq (by omega)
  rw [hleft, hright]


/-! ## `lem:concexp` and the closed-form objective -/

/-- **Paper 11, `lem:concexp`.**  In rational normalized-band coordinates,
the concentrated expansion is exactly `Fval`; this is the statement used in
the threshold argument. -/
theorem lem_concexp_of_two_le (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 2 ≤ S.Pleft.card) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * ((S.q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          EnvelopeBoolean.B S.Pleft.card r *
            (-(S.q : ℚ) * gLam S r (rowW S.q r) +
              (S.Pleft.card : ℚ) *
                ∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w) := by
  -- Paper 6's rational concentrated identity is definitionally this formula.
  exact W0_cast_eq_Fval_of_concentrated S hq hconc hn


/-- In the degenerate case `n=1`, all higher bands vanish and hence
`W₀-ρ=0`.  This is the endpoint needed for the unrestricted `lem:concexp`. -/
lemma W0_sub_rho_eq_zero_of_concentrated_one (S : NS) (hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) (hn1 : S.Pleft.card = 1) :
    S.W0 - (S.rho : ℤ) = 0 := by
  -- The binomial cap is `C(r-1,r)=0` for every higher band.
  have hband0 : ∀ r w, 1 ≤ r → r ≤ S.q → 1 ≤ w → gBand S w r = 0 := by
    intro r w hr1 hrq hw1
    have hle := GeneralProfileBands.gBand_le_choose S (by omega : 2 ≤ S.q) hr1 hw1
    rw [hn1] at hle
    have hchoose : (1 + r - 2).choose r = 0 := by
      rw [show 1 + r - 2 = r - 1 by omega]
      exact Nat.choose_eq_zero_of_lt (by omega : r - 1 < r)
    rw [hchoose] at hle
    exact Nat.eq_zero_of_le_zero hle
  -- Substitute these zeros into Paper 6's integer concentrated expansion.
  have hF := W0_sub_rho_eqF_of_concentrated S hq hconc
  rw [hn1] at hF
  have hsumzero : (∑ r ∈ Finset.Icc 2 S.q,
      (-(S.q : ℤ) * (gT S r : ℤ) +
        ((1 : ℕ) : ℤ) * ∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hgt : gT S r = 0 := by
      have h := GeneralProfileBands.gBand_max_width (S := S) (r := r) hr.2 (by omega : 1 ≤ r)
      rw [← h]
      exact hband0 r (S.q - r + 1) (by omega) hr.2 (by omega)
    have hbsum : (∑ w ∈ Finset.Icc 1 (S.q - r), (gBand S w r : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [Finset.mem_Icc] at hw
      rw [hband0 r w (by omega) hr.2 hw.1]
      simp
    rw [hgt, hbsum]
    simp
  rw [hF, hsumzero]
  ring

/-- **Paper 11, `lem:concexp`, including `n=1`.** -/
theorem lem_concexp (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 1 ≤ S.Pleft.card) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) =
      (S.Pleft.card : ℚ) * ((S.Pleft.card : ℚ) - 1) * ((S.q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 S.q,
          EnvelopeBoolean.B S.Pleft.card r *
            (-(S.q : ℚ) * gLam S r (rowW S.q r) +
              (S.Pleft.card : ℚ) *
                ∑ w ∈ Finset.Icc 1 (S.q - r), gLam S r w) := by
  by_cases hn1 : S.Pleft.card = 1
  · -- At `n=1`, every `B_r` with `r≥2` is zero, so `Fval` is zero.
    have hW0 := W0_sub_rho_eq_zero_of_concentrated_one S hq hconc hn1
    have hzero : ∀ r w, 2 ≤ r → r ≤ S.q → 1 ≤ w → w ≤ rowW S.q r →
        gLam S r w = 0 := by
      intro r w hr2 hrq hw1 hwW
      have hchoose : (1 + r - 2).choose r = 0 := by
        rw [show 1 + r - 2 = r - 1 by omega]
        exact Nat.choose_eq_zero_of_lt (by omega : r - 1 < r)
      have hB : gB 1 r = 0 := by
        unfold gB
        exact hchoose
      simp [gLam, hn1, hB]
    have hFzero : Fval S.q S.Pleft.card (gLam S) = 0 := by
      rw [Fval_congr hzero, hn1, Fval_zero]
      norm_num
    change ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) = Fval S.q S.Pleft.card (gLam S)
    rw [hW0, hFzero]
    norm_num
  · exact lem_concexp_of_two_le S hq hconc (by omega)

/-- The window property of a table: from width `r` through the end of row
`r`, every entry equals the maximal-width entry. -/
def HasRowWindow (q : ℕ) (lam : ℕ → ℕ → ℚ) : Prop :=
  ∀ r w, 2 ≤ r → r ≤ q → r ≤ w → w ≤ rowW q r →
    lam r w = lam r (rowW q r)

/-- The normalized table of a concentrated semigroup has the row-window
property proved in `lem:window`. -/
lemma hasRowWindow_gLam (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S) :
    HasRowWindow S.q (gLam S) := by
  intro r w hr2 hrq hrw hw
  exact gLam_window S hq hconc hr2 hrq hrw hw

/-- Positive thresholds preserve the row-window property. -/
lemma hasRowWindow_thresh {q : ℕ} {lam : ℕ → ℕ → ℚ}
    (hwin : HasRowWindow q lam) (v : ℚ) :
    HasRowWindow q (thresh lam v) := by
  intro r w hr2 hrq hrw hw
  have hrW : r ≤ rowW q r := le_trans hrw hw
  -- Both threshold tests have the same right-hand side by the input window.
  unfold thresh
  rw [hwin r w hr2 hrq hrw hw, hwin r (rowW q r) hr2 hrq hrW le_rfl]

/-- The peeled residual `(λ-v)/(1-v)` also preserves the row-window property. -/
lemma hasRowWindow_peeled {q : ℕ} {lam : ℕ → ℕ → ℚ}
    (hwin : HasRowWindow q lam) (v : ℚ) :
    HasRowWindow q (fun r w => if 0 < lam r w then (lam r w - v) / (1 - v) else 0) := by
  intro r w hr2 hrq hrw hw
  have hrW : r ≤ rowW q r := le_trans hrw hw
  -- Rewrite both input entries before peeling them.
  dsimp only
  rw [hwin r w hr2 hrq hrw hw]

/-- The binomial factor `H_k = C(n+k-1,k)`. -/
abbrev bandH (n k : ℕ) : ℚ := U n k

/-- **The piecewise closed form `F_k(q,n)` in `thm:bandmin`.**  Rational
subtraction is used in the scalar factors, while `a=q+1-k` is the natural
index from the paper. -/
def bandF (q n k : ℕ) : ℚ :=
  if k ≤ (q + 1) / 2 then
    bandH n k * ((n : ℚ) * ((q : ℚ) + 1 - 2 * (k : ℚ)) +
      2 * (k : ℚ) - (q : ℚ)) - (n : ℚ)
  else
    ((q + 1 - k : ℕ) : ℚ) * bandH n (q + 1 - k) +
      ((k : ℚ) - (q : ℚ)) * bandH n k - (n : ℚ)

/-- `L_q(n)` is the minimum of `F_k(q,n)` over `1 ≤ k ≤ q` (and is zero in
the unused empty case `q=0`). -/
noncomputable def Lq (q n : ℕ) : ℚ :=
  if hq : 1 ≤ q then
    (Finset.Icc 1 q).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (bandF q n)
  else 0

/-- Display `L_q` as the defining finite minimum when `q ≥ 1`. -/
lemma Lq_eq_inf {q n : ℕ} (hq : 1 ≤ q) :
    Lq q n = (Finset.Icc 1 q).inf'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (bandF q n) := by
  unfold Lq
  rw [dite_eq_left hq]

/-- Every admissible closed-form summand bounds `L_q` from above. -/
lemma Lq_le_bandF {q n k : ℕ} (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    Lq q n ≤ bandF q n k := by
  rw [Lq_eq_inf hq]
  exact Finset.inf'_le (bandF q n) (Finset.mem_Icc.mpr ⟨hk1, hkq⟩)

/-- The finite minimum `L_q` is attained at an admissible index. -/
lemma exists_bandF_eq_Lq {q n : ℕ} (hq : 1 ≤ q) :
    ∃ k ∈ Finset.Icc 1 q, bandF q n k = Lq q n := by
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.Icc 1 q) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩ (bandF q n)
  refine ⟨k, hk, ?_⟩
  rw [Lq_eq_inf hq]
  exact hval.symm

/-- For `n=1`, every binomial factor `H_k` is one. -/
lemma bandH_one (k : ℕ) : bandH 1 k = 1 := by
  unfold bandH U
  rw [show 1 + k - 1 = k by omega, Nat.choose_self]
  norm_num

/-- For `n=1`, every piecewise summand `F_k(q,1)` is zero. -/
lemma bandF_one (q k : ℕ) (hk : k ≤ q) : bandF q 1 k = 0 := by
  unfold bandF
  split_ifs
  · rw [bandH_one]
    norm_num
  · rw [bandH_one, bandH_one]
    rw [Nat.cast_sub (by omega : k ≤ q + 1)]
    push_cast
    ring

/-- Consequently `L_q(1)=0`, without any finite computation. -/
lemma Lq_one (q : ℕ) (hq : 1 ≤ q) : Lq q 1 = 0 := by
  apply le_antisymm
  · have h := Lq_le_bandF (q := q) (n := 1) (k := 1) hq le_rfl hq
    rwa [bandF_one q 1 hq] at h
  · rw [Lq_eq_inf hq]
    apply Finset.le_inf'
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [bandF_one q k hk.2]


/-! ## Hockey-stick evaluation of the constrained Boolean objective -/

/-- The unweighted hockey-stick formula also holds at the empty endpoint
`k=1`; this wrapper removes the separate endpoint hypothesis. -/
lemma sum_B_Icc_two_ge_one (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) = U n k - (n : ℚ) := by
  by_cases hk1 : k = 1
  · subst k
    have hU1 : U n 1 = (n : ℚ) := by unfold U; simp
    have hempty : Finset.Icc 2 1 = (∅ : Finset ℕ) := by
      ext r
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, hU1]
    ring
  · exact sum_B_Icc_two n k hn (by omega)

/-- The weighted hockey-stick formula also holds at `k=1`. -/
lemma sum_rB_Icc_two_ge_one (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) =
      ((n : ℚ) - 1) * (((k : ℚ) * U n k) / (n : ℚ) - 1) := by
  by_cases hk1 : k = 1
  · subst k
    have hU1 : U n 1 = (n : ℚ) := by unfold U; simp
    have hempty : Finset.Icc 2 1 = (∅ : Finset ℕ) := by
      ext r
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hempty, Finset.sum_empty, hU1]
    simp [hn0]
  · exact sum_rB_Icc_two n k hn (by omega)

/-- Evaluate the objective on rows whose minimal suffix has the window
length `q+2-2r`.  The statement includes `k=1`, where the row sum is empty. -/
lemma window_objective_explicit (q n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ q + 1) :
    (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          ((n : ℚ) * ((q : ℚ) + 1 - 2 * (r : ℚ)) - (q : ℚ)) =
      bandH n k * ((n : ℚ) * ((q : ℚ) + 1 - 2 * (k : ℚ)) +
        2 * (k : ℚ) - (q : ℚ)) - (n : ℚ) := by
  by_cases hk_eq : k = 1
  · subst k
    have hU1 : U n 1 = (n : ℚ) := by unfold U; simp
    have hempty : Finset.Icc 2 1 = (∅ : Finset ℕ) := by
      ext r
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, add_zero]
    change (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) =
      U n 1 * ((n : ℚ) * ((q : ℚ) + 1 - 2 * (1 : ℚ)) +
        2 * (1 : ℚ) - (q : ℚ)) - (n : ℚ)
    rw [hU1]
    ring
  · have hk2 : 2 ≤ k := by omega
    have hS0 := sum_B_Icc_two_ge_one n k hn hk1
    have hS1 := sum_rB_Icc_two_ge_one n k hn hk1
    -- Expand the row sum into the two hockey-stick sums.
    have hsum :
        (∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r *
            ((n : ℚ) * ((q : ℚ) + 1 - 2 * (r : ℚ)) - (q : ℚ))) =
        ((n : ℚ) * ((q : ℚ) + 1) - (q : ℚ)) *
            (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) -
          2 * (n : ℚ) *
            (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    rw [hsum, hS0, hS1]
    change _ = U n k * _ - (n : ℚ)
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
    ring

/-- Evaluate a tail on which the suffix length is `k+1-r`, so the number of
ones before the maximal entry is `k-r`. -/
lemma tail_objective_explicit (q n a k : ℕ) (hn : 2 ≤ n)
    (ha1 : 1 ≤ a) (hak : a ≤ k) (hk1 : 1 ≤ k) :
    (∑ r ∈ Finset.Icc (a + 1) k,
      EnvelopeBoolean.B n r * ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ))) =
      ((k : ℚ) - (q : ℚ)) * U n k +
        ((q : ℚ) - (a : ℚ) - (n : ℚ) * ((k : ℚ) - (a : ℚ))) * U n a := by
  -- Split both hockey-stick sums at `a`.
  have hset : Finset.Icc 2 k = Finset.Icc 2 a ∪ Finset.Icc (a + 1) k := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 a) (Finset.Icc (a + 1) k) := by
    rw [Finset.disjoint_left]
    intro r hra hrt
    rw [Finset.mem_Icc] at hra hrt
    omega
  have hB0 : (∑ r ∈ Finset.Icc (a + 1) k, EnvelopeBoolean.B n r) =
      (U n k - (n : ℚ)) - (U n a - (n : ℚ)) := by
    have hfull := sum_B_Icc_two_ge_one n k hn hk1
    have hlow := sum_B_Icc_two_ge_one n a hn ha1
    rw [hset, Finset.sum_union hdisj] at hfull
    linarith
  have hB1 : (∑ r ∈ Finset.Icc (a + 1) k, (r : ℚ) * EnvelopeBoolean.B n r) =
      ((n : ℚ) - 1) * (((k : ℚ) * U n k) / (n : ℚ) - 1) -
        ((n : ℚ) - 1) * (((a : ℚ) * U n a) / (n : ℚ) - 1) := by
    have hfull := sum_rB_Icc_two_ge_one n k hn hk1
    have hlow := sum_rB_Icc_two_ge_one n a hn ha1
    rw [hset, Finset.sum_union hdisj] at hfull
    linarith
  -- Expand the tail and substitute the two differences of hockey-stick sums.
  have hsum :
      (∑ r ∈ Finset.Icc (a + 1) k,
        EnvelopeBoolean.B n r * ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ))) =
      ((n : ℚ) * (k : ℚ) - (q : ℚ)) *
          (∑ r ∈ Finset.Icc (a + 1) k, EnvelopeBoolean.B n r) -
        (n : ℚ) * (∑ r ∈ Finset.Icc (a + 1) k,
          (r : ℚ) * EnvelopeBoolean.B n r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Nat.cast_sub hr.2]
    ring
  rw [hsum, hB0, hB1]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]
  ring

/-- The lower suffix bound from `thm:bandmin`:
`max(1,k+1-r,q+2-2r)`. -/
def minLen (q k r : ℕ) : ℕ := max 1 (max (k + 1 - r) (q + 2 - 2 * r))

/-- The objective associated with a family of positive-row suffix lengths. -/
def cutoffObjective (q n k : ℕ) (t : ℕ → ℕ) : ℚ :=
  (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
    ∑ r ∈ Finset.Icc 2 k,
      EnvelopeBoolean.B n r * ((n : ℚ) * ((t r : ℚ) - 1) - (q : ℚ))

/-- **Exact hockey-stick evaluation.**  The objective at the row-wise minimal
suffix lengths is precisely the piecewise function `bandF`. -/
theorem cutoffObjective_minLen (q n k : ℕ) (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    cutoffObjective q n k (minLen q k) = bandF q n k := by
  classical
  by_cases hlow : k ≤ (q + 1) / 2
  · -- In the low branch every minimum is the window length `q+2-2r`.
    have hk : 2 * k ≤ q + 1 := by omega
    have hterm : ∀ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r * ((n : ℚ) * ((minLen q k r : ℚ) - 1) - (q : ℚ)) =
        EnvelopeBoolean.B n r *
          ((n : ℚ) * ((q : ℚ) + 1 - 2 * (r : ℚ)) - (q : ℚ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hrk : r ≤ k := hr.2
      have hmin : minLen q k r = q + 2 - 2 * r := by
        unfold minLen
        omega
      rw [hmin]
      have hpos : 1 ≤ q + 2 - 2 * r := by omega
      have hsub : q + 2 - 2 * r - 1 = q + 1 - 2 * r := by omega
      have hcast : ((q + 2 - 2 * r : ℕ) : ℚ) - 1 =
          (q : ℚ) + 1 - 2 * (r : ℚ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hpos, hsub, Nat.cast_sub (by omega : 2 * r ≤ q + 1)]
        push_cast
        ring
      rw [hcast]
    unfold cutoffObjective
    rw [Finset.sum_congr rfl hterm]
    rw [window_objective_explicit q n k hn hk1 hk]
    unfold bandF
    rw [if_pos hlow]
  · -- In the high branch put `a=q+1-k`; rows split after `a`.
    have hhigh : (q + 1) / 2 < k := by omega
    let a := q + 1 - k
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have hak : a ≤ k := by dsimp [a]; omega
    have hakeq : a + k = q + 1 := by dsimp [a]; omega
    have ha2 : 2 * a ≤ q + 1 := by omega
    have hlowrows : ∀ r ∈ Finset.Icc 2 a,
        EnvelopeBoolean.B n r * ((n : ℚ) * ((minLen q k r : ℚ) - 1) - (q : ℚ)) =
        EnvelopeBoolean.B n r *
          ((n : ℚ) * ((q : ℚ) + 1 - 2 * (r : ℚ)) - (q : ℚ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hmin : minLen q k r = q + 2 - 2 * r := by
        unfold minLen
        dsimp [a] at hr
        omega
      rw [hmin]
      have hpos : 1 ≤ q + 2 - 2 * r := by
        dsimp [a] at hr
        omega
      have hsub : q + 2 - 2 * r - 1 = q + 1 - 2 * r := by omega
      have hcast : ((q + 2 - 2 * r : ℕ) : ℚ) - 1 =
          (q : ℚ) + 1 - 2 * (r : ℚ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hpos, hsub, Nat.cast_sub (by omega : 2 * r ≤ q + 1)]
        push_cast
        ring
      rw [hcast]
    have htailrows : ∀ r ∈ Finset.Icc (a + 1) k,
        EnvelopeBoolean.B n r * ((n : ℚ) * ((minLen q k r : ℚ) - 1) - (q : ℚ)) =
        EnvelopeBoolean.B n r * ((n : ℚ) * ((k - r : ℕ) : ℚ) - (q : ℚ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hmin : minLen q k r = k + 1 - r := by
        unfold minLen
        dsimp [a] at hr
        omega
      rw [hmin]
      have hpos : 1 ≤ k + 1 - r := by omega
      have hcast : ((k + 1 - r : ℕ) : ℚ) - 1 = ((k - r : ℕ) : ℚ) := by
        have hc : ((k + 1 - r : ℕ) : ℚ) - 1 = ((k + 1 - r - 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub hpos]
          norm_num
        rw [hc]
        congr 1
        omega
      rw [hcast]
    have hset : Finset.Icc 2 k = Finset.Icc 2 a ∪ Finset.Icc (a + 1) k := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 2 a) (Finset.Icc (a + 1) k) := by
      rw [Finset.disjoint_left]
      intro r hra hrt
      rw [Finset.mem_Icc] at hra hrt
      omega
    unfold cutoffObjective
    rw [hset, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hlowrows, Finset.sum_congr rfl htailrows]
    -- Apply the two evaluations; the first one contains the common constant.
    have hwa := window_objective_explicit q n a hn ha1 ha2
    have hta := tail_objective_explicit q n a k hn ha1 hak hk1
    rw [← add_assoc]
    rw [hwa, hta]
    unfold bandF
    rw [if_neg hlow]
    change U n a * _ - (n : ℚ) + _ = (a : ℚ) * U n a + _ - (n : ℚ)
    have hakeqQ : (a : ℚ) + (k : ℚ) = (q : ℚ) + 1 := by exact_mod_cast hakeq
    have hqeq : (q : ℚ) = (a : ℚ) + (k : ℚ) - 1 := by linarith
    rw [hqeq]
    ring


/-! ## Boolean threshold tables with row windows -/

/-- On a positive Boolean row, the window rule forces the suffix length to be
at least `W_r-r+1 = q+2-2r`. -/
lemma bool_cutoff_window {q r t : ℕ} {b : ℕ → ℕ → ℚ}
    (hb : IsBoolStair q b) (hwin : HasRowWindow q b)
    (hr2 : 2 ≤ r) (hrq : r ≤ q) (htle : t ≤ rowW q r)
    (hspec : ∀ w, 1 ≤ w → w ≤ rowW q r →
      (b r w = 1 ↔ rowW q r - t < w)) (htpos : 1 ≤ t) :
    q + 2 - 2 * r ≤ t := by
  by_cases hrW : r ≤ rowW q r
  · -- Evaluate the window at `w=r` and at the maximal entry.
    have hW1 : 1 ≤ rowW q r := by unfold rowW; omega
    have htop : b r (rowW q r) = 1 :=
      (hspec (rowW q r) hW1 le_rfl).mpr (by omega)
    have hbr : b r r = 1 := by
      rw [hwin r r hr2 hrq le_rfl hrW]
      exact htop
    have hlt := (hspec r (by omega) hrW).mp hbr
    unfold rowW at hlt
    omega
  · -- If `r>W_r`, the requested natural subtraction is already zero.
    unfold rowW at hrW
    omega

/-- **Boolean form of `thm:bandmin`.**  Every Boolean staircase table with the
concentrated row-window property has objective at least `L_q(n)`. -/
theorem Fval_ge_Lq_of_bool (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair q b) (hwin : HasRowWindow q b) :
    Lq q n ≤ Fval q n b := by
  classical
  -- Obtain suffix lengths and their initial-segment parameter `k`.
  obtain ⟨t, ht⟩ := exists_bool_cutoffs hb
  have hstep : ∀ r, 3 ≤ r → r ≤ q → 1 ≤ t r → t r + 1 ≤ t (r - 1) := by
    intro r hr3 hrq htr
    exact bool_cutoff_step hb ht hr3 hrq htr
  obtain ⟨k, hk1, hkq, hk_pos, hk_low⟩ :=
    cutoff_class q (by omega : 2 ≤ q) t hstep
  -- The maximal entry is one exactly on rows `2..k`.
  have htop_eq : ∀ r, 2 ≤ r → r ≤ q →
      b r (rowW q r) = (if r ≤ k then (1 : ℚ) else 0) := by
    intro r hr2 hrq
    have hW1 : 1 ≤ rowW q r := by unfold rowW; omega
    by_cases hrk : r ≤ k
    · simp only [hrk, ite_true]
      have htr : 1 ≤ t r := (hk_pos r hr2 hrq).mpr hrk
      have h := ht r hr2 hrq
      exact (h.2 (rowW q r) hW1 le_rfl).mpr (by omega)
    · simp only [hrk, ite_false]
      have htr0 : t r = 0 := by
        have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
        omega
      have h := ht r hr2 hrq
      rcases hb.bool r (rowW q r) hr2 hrq hW1 le_rfl with h0 | h1
      · exact h0
      · have hlt := (h.2 (rowW q r) hW1 le_rfl).mp h1
        rw [htr0] at hlt
        omega
  -- Rows above `k` contribute zero.
  have hzero_row : ∀ r, 2 ≤ r → r ≤ q → ¬ r ≤ k →
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
    intro r hr2 hrq hrk
    have htr0 : t r = 0 := by
      have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
      omega
    have hrowzero : ∀ w, 1 ≤ w → w ≤ rowW q r → b r w = 0 := by
      intro w hw1 hwW
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · have hlt := (ht r hr2 hrq).2 w hw1 hwW |>.mp h1
        rw [htr0] at hlt
        omega
    have htop0 : b r (rowW q r) = 0 := by
      apply hrowzero
      · unfold rowW; omega
      · rfl
    have hsum0 : (∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [Finset.mem_Icc] at hw
      apply hrowzero w hw.1
      unfold rowW
      omega
    rw [htop0, hsum0]
    ring
  -- On the positive block, the row sum is `t_r-1`.
  have hpos_term : ∀ r ∈ Finset.Icc 2 k,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) =
      EnvelopeBoolean.B n r *
        (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrq : r ≤ q := le_trans hr.2 hkq
    have htr : 1 ≤ t r := (hk_pos r hr.1 hrq).mpr hr.2
    have hspec := (ht r hr.1 hrq).2
    have htle := (ht r hr.1 hrq).1
    have htop1 : b r (rowW q r) = 1 := by
      rw [htop_eq r hr.1 hrq]
      simp only [hr.2, ite_true]
    have hsum := bool_row_sum hb hr.1 hrq htle hspec htr
    rw [htop1, hsum]
    ring
  -- Discard all zero rows above `k`.
  have hsum_split : (∑ r ∈ Finset.Icc 2 q,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w)) =
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * b r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) := by
    symm
    apply Finset.sum_subset
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1, le_trans hr.2 hkq⟩
    · intro r hrq hrnot
      rw [Finset.mem_Icc] at hrq
      have hrk : ¬ r ≤ k := by
        intro hle
        exact hrnot (Finset.mem_Icc.mpr ⟨hrq.1, hle⟩)
      exact hzero_row r hrq.1 hrq.2 hrk
  have hFval_eq : Fval q n b = cutoffObjective q n k t := by
    unfold Fval cutoffObjective
    rw [hsum_split]
    congr 1
    rw [Finset.sum_congr rfl hpos_term]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  -- Combine vertical monotonicity with the new window lower bound.
  have hsum_ge :
      (∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          ((n : ℚ) * ((minLen q k r : ℚ) - 1) - (q : ℚ))) ≤
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          ((n : ℚ) * ((t r : ℚ) - 1) - (q : ℚ)) := by
    apply Finset.sum_le_sum
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrq : r ≤ q := le_trans hr.2 hkq
    have htr : 1 ≤ t r := (hk_pos r hr.1 hrq).mpr hr.2
    have hlinear := hk_low r hr.1 hr.2
    have hwindow := bool_cutoff_window hb hwin hr.1 hrq
      (ht r hr.1 hrq).1 (ht r hr.1 hrq).2 htr
    have hmin : minLen q k r ≤ t r := by
      unfold minLen
      omega
    have hcast : (minLen q k r : ℚ) ≤ (t r : ℚ) := by exact_mod_cast hmin
    apply mul_le_mul_of_nonneg_left _
      (le_of_lt (EnvelopeBoolean.B_pos (n := n) (r := r) hn))
    have hnq : (0 : ℚ) ≤ (n : ℚ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hcast 1) hnq
    linarith
  -- Evaluate the minimal objective and compare with the finite minimum.
  have hobj : bandF q n k ≤ cutoffObjective q n k t := by
    have hge : cutoffObjective q n k (minLen q k) ≤ cutoffObjective q n k t := by
      unfold cutoffObjective
      linarith
    rwa [cutoffObjective_minLen q n k hn hk1 hkq] at hge
  have hFL : bandF q n k ≤ Fval q n b := by rwa [hFval_eq]
  exact le_trans (Lq_le_bandF (by omega) hk1 hkq) hFL


/-! ## Peeling a real table into Boolean threshold tables -/

/-- If every positive entry is at least `v`, with `0<v<1`, then the peeled
residual is again a staircase table. -/
lemma isStairTable_peeled {q : ℕ} {lam : ℕ → ℕ → ℚ} {v : ℚ}
    (hlam : IsStairTable q lam) (hv0 : 0 < v) (hv1 : v < 1)
    (hvmin : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      0 < lam r w → v ≤ lam r w) :
    IsStairTable q (fun r w => if 0 < lam r w then (lam r w - v) / (1 - v) else 0) := by
  have hden : 0 < 1 - v := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- The dummy zero entry stays zero.
    intro r
    rw [hlam.zero r]
    norm_num
  · -- Positive residuals are nonnegative; all other residuals are zero.
    intro r w hr2 hrq hw1 hwW
    have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
    by_cases hpos : 0 < lam r w
    · simp only [hpos, ite_true]
      exact div_nonneg (by linarith [hvmin r w hr2 hrq hw1 hwW hpos]) (le_of_lt hden)
    · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
      simp [hz]
  · -- Division by `1-v` preserves the upper bound one.
    intro r w hr2 hrq hw1 hwW
    have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
    by_cases hpos : 0 < lam r w
    · simp only [hpos, ite_true, div_le_one hden]
      linarith
    · have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
      have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
      simp [hz]
  · -- Width monotonicity follows from monotonicity of the peeling map.
    intro r w hr2 hrq hw1 hw2
    have hmono := hlam.wmono r w hr2 hrq hw1 hw2
    have hnonneg := hlam.nonneg r w hr2 hrq hw1 (by omega)
    have hyv : 0 < lam r (w + 1) → v ≤ lam r (w + 1) := by
      intro hpos
      exact hvmin r (w + 1) hr2 hrq (by omega) hw2 hpos
    exact phi_mono hv0 hv1 hnonneg hmono hyv
  · -- Vertical monotonicity follows from the same peeling-map monotonicity.
    intro r w hr3 hrq hw1 hwW
    have hr2 : 2 ≤ r := by omega
    have hmono := hlam.rmono r w hr3 hrq hw1 hwW
    have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
    have hyv : 0 < lam (r - 1) w → v ≤ lam (r - 1) w := by
      intro hpos
      exact hvmin (r - 1) w (by omega) (by omega) hw1
        (by unfold rowW at hwW ⊢; omega) hpos
    exact phi_mono hv0 hv1 hnonneg hmono hyv

/-- Convex decomposition into the threshold at `v` and the peeled residual. -/
lemma peel_decomposition {q : ℕ} {lam : ℕ → ℕ → ℚ} {v : ℚ}
    (hlam : IsStairTable q lam) (hv0 : 0 < v) (hv1 : v < 1)
    (hvmin : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      0 < lam r w → v ≤ lam r w) :
    ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = v * thresh lam v r w +
        (1 - v) * (if 0 < lam r w then (lam r w - v) / (1 - v) else 0) := by
  intro r w hr2 hrq hw1 hwW
  have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
  by_cases hpos : 0 < lam r w
  · -- At a positive entry the threshold is one and the residual is the
    -- displayed quotient.
    have hvle := hvmin r w hr2 hrq hw1 hwW hpos
    have hb : thresh lam v r w = 1 := by simp [thresh, hvle]
    rw [hb]
    simp only [hpos, ite_true]
    have hden : (1 : ℚ) - v ≠ 0 := by linarith
    field_simp [hden]
    ring
  · -- At zero both the threshold and residual vanish.
    have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
    have hnot : ¬ v ≤ lam r w := by rw [hz]; exact not_le.mpr hv0
    have hb : thresh lam v r w = 0 := by simp [thresh, hnot]
    rw [hb]
    simp only [hpos, ite_false]
    rw [hz]
    ring


/-- Finite-threshold induction for the concentrated lower bound.  The finite
set `T` contains all positive values on the staircase; each induction step
peels off its least element. -/
private lemma Fval_ge_Lq_aux (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    ∀ K : ℕ, ∀ (T : Finset ℚ) (lam : ℕ → ℕ → ℚ),
      T.card = K → IsStairTable q lam → HasRowWindow q lam →
      (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        0 < lam r w → lam r w ∈ T) →
      (∀ v ∈ T, 0 < v ∧ v ≤ 1) →
      Lq q n ≤ Fval q n lam := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro T lam hTcard hlam hwin hmem hTpos
    classical
    by_cases hTempty : T = ∅
    · -- With no positive value the table is the zero table, which is Boolean.
      have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          lam r w = 0 := by
        intro r w hr2 hrq hw1 hwW
        have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
        by_contra hne
        have hpos : 0 < lam r w := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        rw [hTempty] at hmemT
        exact (Finset.notMem_empty _) hmemT
      have hb0 : IsBoolStair q (fun _ _ => (0 : ℚ)) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intros; rfl
        · intros; exact Or.inl rfl
        · intros; rfl
        · intros; rfl
      have hw0 : HasRowWindow q (fun _ _ => (0 : ℚ)) := by
        unfold HasRowWindow
        intros; rfl
      have hbound := Fval_ge_Lq_of_bool q n hq hn (fun _ _ => (0 : ℚ)) hb0 hw0
      rw [Fval_congr hzero]
      exact hbound
    · -- Peel off the least positive value `v`.
      have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hTempty
      let v := T.min' hTne
      have hv_mem : v ∈ T := Finset.min'_mem T hTne
      have hv_pos : 0 < v := (hTpos v hv_mem).1
      have hv_le1 : v ≤ 1 := (hTpos v hv_mem).2
      have hv_min : ∀ t ∈ T, v ≤ t := fun t ht => Finset.min'_le T t ht
      let b := thresh lam v
      have hb : IsBoolStair q b := thresh_isBoolStair hlam hv_pos
      have hwb : HasRowWindow q b := hasRowWindow_thresh hwin v
      have hbbound : Lq q n ≤ Fval q n b := Fval_ge_Lq_of_bool q n hq hn b hb hwb
      by_cases hv1 : v = 1
      · -- If `v=1`, the original table already equals its threshold.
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
        rw [Fval_congr hlam_b]
        exact hbbound
      · -- Otherwise the residual has strictly fewer positive values.
        have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
        let phi : ℚ → ℚ := fun t => (t - v) / (1 - v)
        let T' : Finset ℚ := (T.erase v).image phi
        let lam' : ℕ → ℕ → ℚ :=
          fun r w => if 0 < lam r w then (lam r w - v) / (1 - v) else 0
        have hden_pos : 0 < 1 - v := by linarith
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
            intro heq
            have hval : lam' r w = 0 := by
              dsimp [lam']
              simp only [hpos, ite_true]
              rw [heq]
              simp
            rw [hval] at hpos'
            exact lt_irrefl 0 hpos'
          have hmemE : lam r w ∈ T.erase v := Finset.mem_erase.mpr ⟨hne, hmemT⟩
          refine Finset.mem_image.mpr ⟨lam r w, hmemE, ?_⟩
          dsimp [phi, lam']
          simp only [hpos, ite_true]
        have hvmin : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            0 < lam r w → v ≤ lam r w := by
          intro r w hr2 hrq hw1 hwW hpos
          exact hv_min _ (hmem r w hr2 hrq hw1 hwW hpos)
        have hlam' : IsStairTable q lam' := isStairTable_peeled hlam hv_pos hv_lt1 hvmin
        have hwin' : HasRowWindow q lam' := hasRowWindow_peeled hwin v
        have hT'card_lt : T'.card < K := by
          have hle : T'.card ≤ (T.erase v).card := Finset.card_image_le
          have herase : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hv_mem
          have hTposcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        have hlam'_bound : Lq q n ≤ Fval q n lam' :=
          ih T'.card hT'card_lt T' lam' rfl hlam' hwin' hmem' hT'pos
        have hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            lam r w = v * b r w + (1 - v) * lam' r w := by
          intro r w hr2 hrq hw1 hwW
          dsimp [b, lam']
          exact peel_decomposition hlam hv_pos hv_lt1 hvmin r w hr2 hrq hw1 hwW
        have haffine : Fval q n lam = v * Fval q n b + (1 - v) * Fval q n lam' :=
          Fval_affine v (1 - v) (by ring) b lam' lam hrel
        rw [haffine]
        have hv0 : 0 ≤ v := le_of_lt hv_pos
        have h1v0 : 0 ≤ 1 - v := by linarith
        have h1 := mul_le_mul_of_nonneg_left hbbound hv0
        have h2 := mul_le_mul_of_nonneg_left hlam'_bound h1v0
        have hcomb := add_le_add h1 h2
        have hleft : v * Lq q n + (1 - v) * Lq q n = Lq q n := by ring
        rwa [hleft] at hcomb

/-- **Real-table form of `thm:bandmin`.**  Finite threshold decomposition
proves the lower bound for every staircase table with the row-window rule. -/
theorem Fval_ge_Lq (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam) (hwin : HasRowWindow q lam) :
    Lq q n ≤ Fval q n lam := by
  classical
  -- Collect the finitely many positive values attained on the staircase.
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
  exact Fval_ge_Lq_aux q n hq hn T.card T lam rfl hlam hwin hmem hTpos


/-! ## `thm:bandmin` for concentrated numerical semigroups -/

/-- The normalized concentrated table satisfies the real-table bound. -/
theorem thm_bandmin_of_two_le (S : NS) (hq : 4 ≤ S.q)
    (hconc : IsConcentrated S) (hn : 2 ≤ S.Pleft.card) :
    Lq S.q S.Pleft.card ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) := by
  -- Rewrite `W₀-ρ` as `Fval` and apply the finite-threshold bound.
  rw [lem_concexp S hq hconc (by omega : 1 ≤ S.Pleft.card)]
  exact Fval_ge_Lq S.q S.Pleft.card hq hn (gLam S)
    (Paper8.isStairTable_gLam S hq hn) (hasRowWindow_gLam S hq hconc)

/-- **Paper 11, `thm:bandmin`.**  For every concentrated numerical semigroup
of depth `q≥4`, `W₀-ρ` is at least the exact finite minimum `L_q(n)`.  The
statement uses the project's standard rational cast; `n≥1` is made explicit,
as in Paper 6's concentrated theorem. -/
theorem thm_bandmin_with_n (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S)
    (hn : 1 ≤ S.Pleft.card) :
    Lq S.q S.Pleft.card ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) := by
  by_cases hn1 : S.Pleft.card = 1
  · -- At `n=1`, `L_q(1)=0`; Paper 6 already proves `0≤W₀-ρ`.
    rw [hn1, Lq_one S.q (by omega)]
    have h := (thm_corrected S hq hconc hn).1
    rw [hn1, Bq_one S.q (by omega)] at h
    exact_mod_cast h
  · exact thm_bandmin_of_two_le S hq hconc (by omega)


/-- **Paper 11, `thm:bandmin`, exact semigroup interface.**  The hypothesis
`n≥1` is automatic because the multiplicity is a left primitive at depth at
least two. -/
theorem thm_bandmin (S : NS) (hq : 4 ≤ S.q) (hconc : IsConcentrated S) :
    Lq S.q S.Pleft.card ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) := by
  have hn : 1 ≤ S.Pleft.card := by
    apply Finset.card_pos.mpr
    exact ⟨S.mult, GeneralProfileBands.mult_mem_Pleft_gen (by omega)⟩
  exact thm_bandmin_with_n S hq hconc hn


end
end NumericalSemigroup.Paper11
