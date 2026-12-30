import NumericalSemigroup.Paper30Notation
import NumericalSemigroup.Paper30Core
import NumericalSemigroup.Paper30Compressed

/-!
# Paper 17, direction D6: compressed Apéry quotients

This module uses the literal quotient `Paper30Notation.Q` and its canonical
graded basis. The Hilbert function below is therefore a dimension formula,
not a new algebraic definition of compression. The combinatorial hypotheses
(H1) and (H2) are expressed using exact sums of the first Apéry level.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper17M8

open Section5 Depth5Bands Depth5Gen GeneralProfileBands

noncomputable section

/-- The first nonzero Apéry level, called `X₁` in the paper. -/
noncomputable abbrev X1 (S : NS) : Finset ℕ := S.Xlevel 1

/-- A concentrated profile: every left primitive lies in level one. -/
def Concentrated (S : NS) : Prop := S.Pleft = firstLevelPrims S

/-- The degree-`r` Hilbert function, computed from the canonical quotient basis. -/
noncomputable def hilbertQ (S : NS) (w r : ℕ) : ℕ :=
  (Paper30Notation.survivorsW S w r).card

/-- (H1) at one exact length: all multiset sums are distinct, Apéry, and in level `r+1`. -/
def H1At (S : NS) (r : ℕ) : Prop :=
  (sumExact (X1 S) r).card = (S.Pleft.card + r - 2).choose r ∧
    ∀ x ∈ sumExact (X1 S) r, S.IsApery x ∧ S.inLevel (r + 1) x

/-- The full level-placement hypothesis (H1) of `thm:compressed`. -/
def H1 (S : NS) : Prop := ∀ r, 2 ≤ r → r ≤ S.q - 1 → H1At S r

/-- (H2): no exact `q`-sum of first-level elements is Apéry. -/
def H2 (S : NS) : Prop := ∀ x ∈ sumExact (X1 S) S.q, ¬ S.IsApery x

/-- Equality with the Hilbert function of `K[Y₁,…,Y_s]/(Y₁,…,Y_s)^d`. -/
def CompressedHilbert (S : NS) (w d : ℕ) : Prop :=
  ∀ r, hilbertQ S w r =
    if r < d then Paper30.monoDeg (S.Pleft.card - 1) r else 0

/-- Under concentration, `B = Pleft \ {m}` is exactly `X₁`. -/
lemma B_eq_X1 (S : NS) (hconc : Concentrated S) : Paper30.B S = X1 S := by
  -- Unfold `B` and replace `Pleft` by `{m} ∪ X₁`.
  unfold Paper30.B Concentrated at *
  rw [hconc]
  -- The project already proves that erasing `m` from `firstLevelPrims` gives `X₁`.
  exact erase_mult_firstLevelPrims S

/-- Under concentration, the number of left primitives is `|X₁| + 1`. -/
lemma Pleft_card_eq_X1_card_add_one (S : NS) (hconc : Concentrated S) :
    S.Pleft.card = (X1 S).card + 1 := by
  -- Rewrite `Pleft` as the insertion of the multiplicity into `X₁`.
  rw [hconc]
  -- The multiplicity is not Apéry, hence is not in `X₁`.
  exact Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)

/-- The stars-and-bars coefficient `B_r` agrees with `monoDeg` in `n-1` variables. -/
lemma monoDeg_eq_choose_left (S : NS) (hconc : Concentrated S) (r : ℕ) :
    Paper30.monoDeg (S.Pleft.card - 1) r = (S.Pleft.card + r - 2).choose r := by
  -- Start with the library stars-and-bars formula.
  rw [Paper30.monoDeg_eq_choose]
  -- Concentration relates `n - 1` to `|X₁|` and supplies `1 ≤ n`.
  have hn := Pleft_card_eq_X1_card_add_one S hconc
  -- Both binomial arguments simplify by natural arithmetic.
  congr 1
  omega

/-- Degree zero of every quotient is one-dimensional. -/
lemma hilbertQ_zero (S : NS) (w : ℕ) : hilbertQ S w 0 = 1 := by
  -- The canonical degree-zero survivor set is the singleton `{0}`.
  unfold hilbertQ
  rw [Paper30Notation.survivorsW_zero]
  rfl

/-- Every positive-degree survivor is an exact first-level sum in a unique Apéry level. -/
lemma exists_level_of_survivor (S : NS) (hconc : Concentrated S)
    {w r x : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hx : x ∈ Paper30Notation.survivorsW S w r) :
    ∃ j, j ∈ Finset.Icc r (min S.q (r + w - 1)) ∧
      x ∈ aperyLevel S j ∧ x ∈ sumExact (X1 S) r ∧
      x ∉ sumLe S.Pleft (r - 1) := by
  -- Identify the literal survivors with the general band survivors.
  rw [Paper30Notation.survivorsW_eq_bandSurv] at hx
  -- Use the proved partition of band survivors into exact-length strata.
  rw [bandSurv_eq_biUnion_gStratum_gen S hr hw] at hx
  rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
  -- Unpack the stratum into its level, exact sum, and minimality conditions.
  rcases mem_gStratum.mp hxj with ⟨hxa, hexact, hr0 | hshort⟩
  · omega
  refine ⟨j, hj, hxa, ?_, hshort⟩
  -- On an Apéry element, sums from `Pleft` and sums from `Pleft \ {m}` agree.
  have hB := (Paper30.sumExact_A_iff_B_of_mem_aperyLevel hxa r).mp hexact
  -- Concentration identifies the latter generating set with `X₁`.
  rwa [B_eq_X1 S hconc] at hB

/-- A positive-degree survivor is in particular an exact first-level sum. -/
lemma sumExact_X1_of_survivor (S : NS) (hconc : Concentrated S)
    {w r x : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hx : x ∈ Paper30Notation.survivorsW S w r) : x ∈ sumExact (X1 S) r := by
  -- Take the exact-sum component of the preceding level decomposition.
  obtain ⟨j, hj, hxa, hxsum, hshort⟩ :=
    exists_level_of_survivor S hconc hr hw hx
  exact hxsum

/-- A survivor is Apéry and lies in the level supplied by its stratum. -/
lemma apery_of_survivor (S : NS) (hconc : Concentrated S)
    {w r x : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hx : x ∈ Paper30Notation.survivorsW S w r) :
    ∃ j ≤ min S.q (r + w - 1), S.IsApery x ∧ S.inLevel j x := by
  -- Apply the level decomposition and read the Apéry property from `Xlevel`.
  obtain ⟨j, hj, hxa, hxsum, hshort⟩ :=
    exists_level_of_survivor S hconc hr hw hx
  have hxX := aperyLevel_subset_Xlevel S j hxa
  exact ⟨j, (Finset.mem_Icc.mp hj).2, Xlevel_isApery hxX, ((S.mem_Xlevel).mp hxX).2⟩

/-- In degree one, the survivor basis is exactly `X₁`. -/
lemma survivorsW_one (S : NS) (hconc : Concentrated S) {w : ℕ} (hw : 1 ≤ w) :
    Paper30Notation.survivorsW S w 1 = X1 S := by
  classical
  -- Prove equality by the explicit cumulative-badness criterion.
  ext x
  rw [Paper30Notation.mem_survivorsW]
  constructor
  · rintro ⟨hxle, hxgood⟩
    -- A sum of length at most one is either zero or a generator.
    rw [mem_sumLe] at hxle
    rcases hxle with ⟨s, hs, hxs⟩
    have hs1 : s = 1 := by
      -- Length zero is killed by the `(U)` condition.
      by_contra hsne
      have hs0 : s = 0 := by omega
      subst s
      have hx0 : x = 0 := mem_sumExact_zero.mp hxs
      subst x
      exact hxgood (Or.inl ⟨le_rfl, mem_sumLe_zero.mpr rfl⟩)
    subst s
    -- A degree-one generator is either `m` or an element of `X₁`.
    have hxA : x ∈ S.Pleft := mem_sumExact_one.mp hxs
    rw [hconc] at hxA
    rcases Finset.mem_insert.mp hxA with rfl | hxX
    · -- The multiplicity is killed by the Apéry ideal.
      have hmzero : S.mult - S.mult ∈ S := by
        rw [Nat.sub_self]
        exact S.zero_mem
      exact False.elim (hxgood (Or.inr (Or.inl ⟨le_rfl, hmzero⟩)))
    · exact hxX
  · intro hxX
    -- Every `x ∈ X₁` is a degree-one sum from `firstLevelPrims = Pleft`.
    have hxA : x ∈ S.Pleft := by
      rw [hconc]
      exact Finset.mem_insert_of_mem hxX
    have hxsum : x ∈ sumExact S.Pleft 1 := mem_sumExact_one.mpr hxA
    refine ⟨sumExact_subset_sumLe hxsum, ?_⟩
    -- Exclude the three possible causes of death.
    rintro (hshort | hap | hhi)
    · -- A shorter representation would force `x = 0`, impossible in level one.
      have hx0 : x = 0 := mem_sumLe_zero.mp hshort.2
      subst x
      exact (Nat.not_lt_of_ge (Xlevel_pos (by norm_num) hxX)) (by simp)
    · -- The Apéry condition rules out subtracting `m` inside `S`.
      have hAp := Xlevel_isApery hxX
      rcases hAp.2 with hlt | hnot
      · exact (Nat.not_lt_of_ge (Xlevel_ge_mult (by norm_num) hxX)) hlt
      · exact hnot hap.2
    · -- The high-degree cutoff is above the whole first level when `w ≥ 1`.
      have hup := Xlevel_lt_upper hxX
      have hcut := hhi.2.2
      have hmul : 1 * S.mult + (w - 1) * S.mult = w * S.mult := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [hmul] at hcut
      have hwmul : 2 * S.mult ≤ (w + 1) * S.mult := by
        apply Nat.mul_le_mul_right
        omega
      have hwr : w * S.mult + (S.mult - S.rho) = (w + 1) * S.mult - S.rho := by
        rw [Nat.add_mul]
        have hrho := S.rho_lt_mult
        omega
      rw [hwr] at hcut
      have htwo : (1 + 1) * S.mult - S.rho ≤ (w + 1) * S.mult - S.rho :=
        Nat.sub_le_sub_right hwmul S.rho
      norm_num at htwo
      omega

/-- The degree-one Hilbert number is `n - 1`. -/
lemma hilbertQ_one (S : NS) (hconc : Concentrated S) {w : ℕ} (hw : 1 ≤ w) :
    hilbertQ S w 1 = S.Pleft.card - 1 := by
  -- Use `survivorsW_one` and the cardinality identity for `Pleft`.
  unfold hilbertQ
  rw [survivorsW_one S hconc hw]
  have hn := Pleft_card_eq_X1_card_add_one S hconc
  omega

/-- An (H1) sum is in the Apéry level `r+1`, including the decomposable top level. -/
lemma mem_aperyLevel_of_H1At (S : NS) {r x : ℕ} (hr : 2 ≤ r)
    (hrq : r ≤ S.q - 1) (hx : x ∈ sumExact (X1 S) r) (h : H1At S r) :
    x ∈ aperyLevel S (r + 1) := by
  -- Unpack the Apéry and level assertions of (H1).
  have hxdata := h.2 x hx
  have hxX : x ∈ S.Xlevel (r + 1) :=
    (S.mem_Xlevel).mpr ⟨(S.mem_apery).mpr hxdata.1, hxdata.2⟩
  by_cases htop : r + 1 = S.q
  · -- At the top, exact sums of length at least two are decomposable.
    rw [htop, mem_aperyLevel_q]
    apply Finset.mem_filter.mpr
    have hxXq : x ∈ S.Xlevel S.q := by rwa [← htop]
    refine ⟨hxXq, ?_⟩
    intro hp
    have hpos : ∀ a ∈ X1 S, 0 < a := fun a ha => Xlevel_pos (by norm_num) ha
    have hmem : ∀ a ∈ X1 S, a ∈ S := fun a ha => Xlevel_mem_S ha
    exact not_isPrimitive_of_sumExact hpos hmem hr hx ((S.mem_primitives).mp hp)
  · -- Below the top, `aperyLevel` is simply `Xlevel`.
    have hlt : r + 1 < S.q := by omega
    exact (mem_aperyLevel_of_lt hlt).mpr hxX

/-- (H1) at all smaller lengths forces exact minimality of an `r`-sum. -/
lemma not_mem_sumLe_of_H1 (S : NS) (hconc : Concentrated S) (h1 : H1 S)
    {r x : ℕ} (hr : 2 ≤ r) (hrq : r ≤ S.q - 1)
    (hx : x ∈ sumExact (X1 S) r) : x ∉ sumLe S.Pleft (r - 1) := by
  -- Suppose there were a representation of some length `s < r`.
  intro hshort
  rw [mem_sumLe] at hshort
  rcases hshort with ⟨s, hs, hxs⟩
  -- Remove any occurrence of `m`, using that `x` is Apéry.
  have hxdata := (h1 r hr hrq).2 x hx
  have hnot : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
    intro hsub
    rcases hxdata.1.2 with hlt | hnot
    · exact (Nat.not_lt_of_ge hsub.1) hlt
    · exact hnot hsub.2
  have hxB := sumExact_erase_mult (Depth5Gen.Pleft_subset_S S) hxs hnot
  change x ∈ sumExact (Paper30.B S) s at hxB
  rw [B_eq_X1 S hconc] at hxB
  by_cases hs2 : 2 ≤ s
  · -- For `s ≥ 2`, (H1) puts the same integer in level `s+1` as well as `r+1`.
    have hslevel := (h1 s hs2 (by omega)).2 x hxB |>.2
    have heq := inLevel_unique hslevel hxdata.2
    omega
  · -- The remaining lengths zero and one contradict positivity or level uniqueness.
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with rfl | rfl
    · have hx0 : x = 0 := mem_sumExact_zero.mp hxB
      subst x
      have hpos := level_lower_pos (j := r + 1) (by omega) hxdata.2
      omega
    · have hxX : x ∈ X1 S := mem_sumExact_one.mp hxB
      have hlevel1 := ((S.mem_Xlevel).mp hxX).2
      have heq := inLevel_unique hlevel1 hxdata.2
      omega

/-- Under (H1), every exact `r`-sum survives at width at least two. -/
lemma survivor_of_H1 (S : NS) (hconc : Concentrated S) (h1 : H1 S)
    {w r x : ℕ} (hw : 2 ≤ w) (hr : 2 ≤ r) (hrq : r ≤ S.q - 1)
    (hx : x ∈ sumExact (X1 S) r) : x ∈ Paper30Notation.survivorsW S w r := by
  -- Rewrite to the band-stratum characterization of survivors.
  rw [Paper30Notation.survivorsW_eq_bandSurv]
  rw [bandSurv_eq_biUnion_gStratum_gen S (by omega) (by omega)]
  apply Finset.mem_biUnion.mpr
  -- All (H1) sums belong to the single stratum at level `r+1`.
  refine ⟨r + 1, ?_, ?_⟩
  · apply Finset.mem_Icc.mpr
    constructor
    · omega
    · apply le_min
      · omega
      · omega
  · apply mem_gStratum.mpr
    have hxa := mem_aperyLevel_of_H1At S hr hrq hx (h1 r hr hrq)
    refine ⟨hxa, ?_, Or.inr (not_mem_sumLe_of_H1 S hconc h1 hr hrq hx)⟩
    -- Convert an `X₁` sum back to a `Pleft` sum.
    have hxB : x ∈ sumExact (Paper30.B S) r := by rwa [B_eq_X1 S hconc]
    exact sumExact_mono_subset (Paper30.B_subset_A S) hxB

/-- At width at least two and degree `2 ≤ r ≤ q-1`, (H1) identifies all survivors. -/
lemma survivorsW_eq_sumExact_of_H1 (S : NS) (hconc : Concentrated S) (h1 : H1 S)
    {w r : ℕ} (hw : 2 ≤ w) (hr : 2 ≤ r) (hrq : r ≤ S.q - 1) :
    Paper30Notation.survivorsW S w r = sumExact (X1 S) r := by
  -- One inclusion is the general survivor decomposition; the other is `survivor_of_H1`.
  ext x
  constructor
  · exact sumExact_X1_of_survivor S hconc (by omega) (by omega)
  · exact survivor_of_H1 S hconc h1 hw hr hrq

/-- At width one, (H1) kills every degree from two through `q-1`. -/
lemma survivorsW_one_empty_of_H1 (S : NS) (hconc : Concentrated S) (h1 : H1 S)
    {r : ℕ} (hr : 2 ≤ r) (hrq : r ≤ S.q - 1) :
    Paper30Notation.survivorsW S 1 r = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  -- A width-one survivor has level at most `r`, while (H1) forces level `r+1`.
  obtain ⟨j, hj, hxa, hxsum, hshort⟩ :=
    exists_level_of_survivor S hconc (by omega) (by norm_num) hx
  have hxlevel := ((S.mem_Xlevel).mp (aperyLevel_subset_Xlevel S j hxa)).2
  have hHlevel := (h1 r hr hrq).2 x hxsum |>.2
  have heq := inLevel_unique hxlevel hHlevel
  have hjle := (Finset.mem_Icc.mp hj).2
  simp only [Nat.add_sub_cancel] at hjle
  have hjle' := hjle.trans (min_le_right _ _)
  omega

/-- (H2) kills all survivors in degree `q`, at every positive width. -/
lemma survivorsW_q_empty_of_H2 (S : NS) (hconc : Concentrated S) (h2 : H2 S)
    {w : ℕ} (hw : 1 ≤ w) : Paper30Notation.survivorsW S w S.q = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  -- A degree-`q` survivor would be an Apéry exact `q`-sum, forbidden by (H2).
  have hxsum := sumExact_X1_of_survivor S hconc S.q_pos hw hx
  obtain ⟨j, hj, hxap, hxlevel⟩ := apery_of_survivor S hconc S.q_pos hw hx
  exact h2 x hxsum hxap

/-- Degree greater than `q` has no survivors, independently of (H1) and (H2). -/
lemma hilbertQ_zero_of_gt (S : NS) {w r : ℕ} (hr : S.q < r) : hilbertQ S w r = 0 := by
  -- This is the finite-support theorem for the canonical basis.
  unfold hilbertQ
  rw [Paper30Notation.survivorsW_eq_empty_of_gt hr]
  rfl

/-- **Theorem `thm:compressed`, Hilbert-function form.** -/
theorem thm_compressed_hilbert (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hconc : Concentrated S) (h1 : H1 S) (h2 : H2 S) :
    CompressedHilbert S 1 2 ∧ ∀ w, 2 ≤ w → CompressedHilbert S w S.q := by
  -- Prove the width-one compressed Hilbert function first.
  constructor
  · intro r
    by_cases hr0 : r = 0
    · subst r
      simp [hilbertQ_zero, Paper30.monoDeg_eq_choose]
    by_cases hr1 : r = 1
    · subst r
      rw [if_pos (by norm_num : 1 < 2), hilbertQ_one S hconc (w := 1) (by norm_num),
        Paper30.monoDeg_eq_choose]
      simp
    have hr : 2 ≤ r := by omega
    have hrhs : ¬ r < 2 := by omega
    rw [if_neg hrhs]
    unfold hilbertQ
    by_cases hrq : r ≤ S.q - 1
    · rw [survivorsW_one_empty_of_H1 S hconc h1 hr hrq]
      rfl
    · have hqle : S.q ≤ r := by omega
      rcases eq_or_lt_of_le hqle with heq | hgt
      · subst r
        rw [survivorsW_q_empty_of_H2 S hconc h2 (by norm_num)]
        rfl
      · rw [Paper30Notation.survivorsW_eq_empty_of_gt hgt]
        rfl
  · intro w hw r
    by_cases hrq : r < S.q
    · -- Below degree `q`, all exact sums survive by (H1).
      rw [if_pos hrq]
      by_cases hr0 : r = 0
      · subst r
        simp [hilbertQ_zero, Paper30.monoDeg_eq_choose]
      by_cases hr1 : r = 1
      · subst r
        rw [hilbertQ_one S hconc (w := w) (by omega), Paper30.monoDeg_eq_choose]
        simp
      have hr : 2 ≤ r := by omega
      have hrq' : r ≤ S.q - 1 := by omega
      unfold hilbertQ
      rw [survivorsW_eq_sumExact_of_H1 S hconc h1 hw hr hrq']
      rw [(h1 r hr hrq').1]
      exact (monoDeg_eq_choose_left S hconc r).symm
    · -- At and above degree `q`, (H2) and finiteness give zero.
      rw [if_neg hrq]
      have hqle : S.q ≤ r := by omega
      rcases eq_or_lt_of_le hqle with heq | hgt
      · subst r
        unfold hilbertQ
        rw [survivorsW_q_empty_of_H2 S hconc h2 (by omega)]
        rfl
      · exact hilbertQ_zero_of_gt S hgt

/-- Compressed first two quotients force the degree-`r` survivor set to be the whole sumset. -/
lemma survivorsW_two_eq_sumExact_of_compressed (S : NS) (hconc : Concentrated S)
    (hQ1 : CompressedHilbert S 1 2) (hQ2 : CompressedHilbert S 2 S.q)
    {r : ℕ} (hr : 2 ≤ r) (hrq : r ≤ S.q - 1) :
    Paper30Notation.survivorsW S 2 r = sumExact (X1 S) r := by
  classical
  -- Every survivor is an exact sum, so it suffices to compare cardinalities.
  have hsub : Paper30Notation.survivorsW S 2 r ⊆ sumExact (X1 S) r := by
    intro x hx
    exact sumExact_X1_of_survivor S hconc (by omega) (by norm_num) hx
  -- The sumset has at most the stars-and-bars number of elements.
  have hcap := Depth5Bands.card_sumExact_le (X1 S) r
  have hn := Pleft_card_eq_X1_card_add_one S hconc
  have hcap' : (sumExact (X1 S) r).card ≤ (S.Pleft.card + r - 2).choose r := by
    convert hcap using 1 <;> congr 1 <;> omega
  -- Compression of `Q₂` makes the survivor cardinality attain that cap.
  have hdim := hQ2 r
  rw [if_pos (by omega : r < S.q), monoDeg_eq_choose_left S hconc r] at hdim
  unfold hilbertQ at hdim
  -- A subset between finite sets of the same cardinality is the whole set.
  apply Finset.eq_of_subset_of_card_le hsub
  omega

/-- The converse half of `thm:h1h2` for the level-placement hypothesis (H1). -/
lemma H1_of_compressed (S : NS) (hconc : Concentrated S)
    (hQ1 : CompressedHilbert S 1 2) (hQ2 : CompressedHilbert S 2 S.q) : H1 S := by
  intro r hr hrq
  -- Identify all `Q₂` survivors with exact sums using the cardinality argument.
  have heq := survivorsW_two_eq_sumExact_of_compressed S hconc hQ1 hQ2 hr hrq
  constructor
  · -- The required sumset cardinality is exactly the compressed degree-`r` dimension.
    have hdim := hQ2 r
    rw [if_pos (by omega : r < S.q), monoDeg_eq_choose_left S hconc r] at hdim
    unfold hilbertQ at hdim
    rw [← heq]
    exact hdim
  · intro x hx
    -- Read off a level from the `Q₂` survivor decomposition.
    have hx2 : x ∈ Paper30Notation.survivorsW S 2 r := by rwa [heq]
    obtain ⟨j, hj, hxa, hxsum, hshort⟩ :=
      exists_level_of_survivor S hconc (by omega) (by norm_num) hx2
    have hxX := aperyLevel_subset_Xlevel S j hxa
    have hjrange := Finset.mem_Icc.mp hj
    have hjup : j ≤ r + 1 := by
      have h1 := hjrange.2.trans (min_le_right _ _)
      norm_num at h1
      omega
    have hjcases : j = r ∨ j = r + 1 := by omega
    refine ⟨Xlevel_isApery hxX, ?_⟩
    -- If the level were `r`, the same monomial would survive in `Q₁`.
    have hjr : j ≠ r := by
      intro hjeq
      have hx1 : x ∈ Paper30Notation.survivorsW S 1 r := by
        rw [Paper30Notation.survivorsW_eq_bandSurv]
        rw [bandSurv_eq_biUnion_gStratum_gen S (by omega) (by norm_num)]
        apply Finset.mem_biUnion.mpr
        refine ⟨j, ?_, ?_⟩
        · apply Finset.mem_Icc.mpr
          refine ⟨hjrange.1, ?_⟩
          have hjle := hjrange.2
          have hjq : j ≤ S.q := by omega
          have hjr' : j ≤ r := by omega
          simpa only [Nat.add_sub_cancel] using (le_min hjq hjr' :
            j ≤ min S.q (r + 1 - 1))
        · apply mem_gStratum.mpr
          have hxB : x ∈ sumExact (Paper30.B S) r := by rwa [B_eq_X1 S hconc]
          have hexact := sumExact_mono_subset (Paper30.B_subset_A S) hxB
          exact ⟨hxa, hexact, Or.inr hshort⟩
      have hzero := hQ1 r
      rw [if_neg (by omega : ¬ r < 2)] at hzero
      unfold hilbertQ at hzero
      have hempty : Paper30Notation.survivorsW S 1 r = ∅ := Finset.card_eq_zero.mp hzero
      rw [hempty] at hx1
      exact Finset.notMem_empty x hx1
    -- The only remaining level is `r+1`.
    have hlevel := ((S.mem_Xlevel).mp hxX).2
    rcases hjcases with hjeq | hjeq
    · exact (hjr hjeq).elim
    · rwa [← hjeq]

/-- (H1) in the last degree implies (H2): a level interval has width only `m`. -/
lemma H2_of_H1 (S : NS) (hq : 3 ≤ S.q) (h1 : H1 S) : H2 S := by
  intro x hx hxap
  -- Split a `q`-sum into a `(q-1)`-sum and one final first-level element.
  rw [show S.q = (S.q - 1) + 1 by omega, mem_sumExact_succ] at hx
  rcases hx with ⟨y, hy, a, ha, rfl⟩
  -- (H1) places the shorter sum in level `q`.
  have hylast := (h1 (S.q - 1) (by omega) le_rfl).2 y hy
  have hylevel := hylast.2
  -- Any Apéry `q`-sum also lies in level `q`, by comparing its lower bound with level upper bounds.
  have hxmem : y + a ∈ S.apery := (S.mem_apery).mpr hxap
  obtain ⟨j, hjq, hxlevel⟩ := exists_level_of_apery hxmem
  have hxge : S.q * S.mult ≤ y + a :=
    sumExact_ge (fun b hb => Xlevel_ge_mult (by norm_num) hb)
      (show y + a ∈ sumExact (X1 S) S.q from by
        rw [show S.q = (S.q - 1) + 1 by omega, mem_sumExact_succ]
        exact ⟨y, hy, a, ha, rfl⟩)
  have hjq' : S.q = j := by
    have hup := hxlevel.2
    have hrho := S.rho_lt_mult
    by_contra hne
    have hlt : j + 1 ≤ S.q := by omega
    have hmul : (j + 1) * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hlt
    omega
  subst j
  -- Two elements of the same level differ by less than `m`, contradicting `a ≥ m`.
  have hxupper := hxlevel.2
  have hylevelQ : S.inLevel S.q y := by
    convert hylevel using 1 <;> omega
  have hylower := hylevelQ.1
  have ham : S.mult ≤ a := Xlevel_ge_mult (by norm_num) ha
  have hwidth : (S.q + 1) * S.mult - S.rho = (S.q * S.mult - S.rho) + S.mult := by
    rw [Nat.add_mul]
    have hcr := S.conductor_add_rho
    omega
  omega

/-- **Theorem `thm:h1h2`, compressed-Hilbert-function equivalence.** -/
theorem thm_h1h2_compressed_iff (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hconc : Concentrated S) :
    (H1 S ∧ H2 S) ↔ (CompressedHilbert S 1 2 ∧ CompressedHilbert S 2 S.q) := by
  constructor
  · -- The forward implication is the previously proved compression theorem at `w = 1,2`.
    rintro ⟨h1, h2⟩
    have h := thm_compressed_hilbert S hq hn hconc h1 h2
    exact ⟨h.1, h.2 2 (by norm_num)⟩
  · -- Conversely, recover (H1) from the two Hilbert functions; the last level then gives (H2).
    rintro ⟨hQ1, hQ2⟩
    have h1 := H1_of_compressed S hconc hQ1 hQ2
    exact ⟨h1, H2_of_H1 S (by omega) h1⟩


/-- Stars-and-bars sum used in the shifted moment formula. -/
def BD (q n : ℕ) : ℕ := ∑ r ∈ Finset.Icc 2 (q - 1), (n + r - 2).choose r

/-- First moment of the stars-and-bars coefficients. -/
def BJ (q n : ℕ) : ℕ := ∑ r ∈ Finset.Icc 2 (q - 1), (r + 1) * (n + r - 2).choose r

/-- A telescoping form of the hockey-stick identity. -/
lemma momentIdentity (q n : ℕ) (hq : 3 ≤ q) :
    (n : ℤ) * ((n : ℤ) - 1) + ((n : ℤ) - 1) * (BD q n : ℤ) =
      (q : ℤ) * ((n + q - 2).choose q : ℤ) := by
  induction q, hq using Nat.le_induction with
  | base =>
      have hD : BD 3 n = n.choose 2 := by
        unfold BD
        rw [show Finset.Icc 2 (3 - 1) = {2} by decide]
        simp
      rw [hD]
      by_cases hn : n = 0
      · subst n
        norm_num [Nat.choose]
      have h2 := Nat.two_mul_choose_two n
      have h3 := Nat.add_one_mul_choose_eq n 2
      have h2Z : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) h2
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h
        convert h using 1 <;> ring
      have h3' : (n + 1) * n.choose 2 = 3 * (n + 1).choose 3 := by
        convert h3 using 1 <;> ring
      have h3Z : ((n : ℤ) + 1) * (n.choose 2 : ℤ) =
          (3 : ℤ) * ((n + 1).choose 3 : ℤ) := by
        exact_mod_cast h3'
      have harg : n + 3 - 2 = n + 1 := by omega
      rw [harg]
      linear_combination h3Z - h2Z
  | succ q hq ih =>
      have hI : Finset.Icc 2 (q + 1 - 1) = insert q (Finset.Icc 2 (q - 1)) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : q ∉ Finset.Icc 2 (q - 1) := by
        simp only [Finset.mem_Icc]
        omega
      unfold BD at *
      rw [hI, Finset.sum_insert hnot]
      have hrec := Nat.add_one_mul_choose_eq (n + q - 2) q
      have harg' : n + q - 2 + 1 = n + q - 1 := by omega
      rw [harg'] at hrec
      rw [Nat.mul_comm ((n + q - 1).choose (q + 1)) (q + 1)] at hrec
      have hrecZ : ((n : ℤ) + (q : ℤ) - 1) * ((n + q - 2).choose q : ℤ) =
          ((q : ℤ) + 1) * ((n + q - 1).choose (q + 1) : ℤ) := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) hrec
        push_cast [Nat.cast_sub (by omega : 1 ≤ n + q)] at h
        convert h using 1 <;> ring
      have harg : n + (q + 1) - 2 = n + q - 1 := by omega
      rw [harg]
      push_cast at *
      linear_combination ih + hrecZ

/-- The integer value produced by the compressed level counts. -/
def compressedMomentValue (q n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1) +
    ((n : ℤ) - 1) * (q : ℤ) * (BD q n : ℤ) - (n : ℤ) * (BJ q n : ℤ)

/-- The compressed level-count moment is exactly `Phi_q(n)`. -/
lemma compressedMomentValue_eq_Phi (q n : ℕ) (hq : 4 ≤ q) :
    compressedMomentValue q n = NumericalSemigroup.FinalConditional.Phi q n := by
  induction q, hq using Nat.le_induction with
  | base =>
      by_cases hn : n = 0
      · subst n
        decide
      have hD : BD 4 n = n.choose 2 + (n + 1).choose 3 := by
        unfold BD
        rw [show Finset.Icc 2 (4 - 1) = {2, 3} by decide]
        simp [add_comm]
      have hJ : BJ 4 n = 3 * n.choose 2 + 4 * (n + 1).choose 3 := by
        unfold BJ
        rw [show Finset.Icc 2 (4 - 1) = {2, 3} by decide]
        simp
      have h2 := Nat.two_mul_choose_two n
      have h3 := Nat.add_one_mul_choose_eq n 2
      have h2Z : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        have h := congrArg (fun x : ℕ => (x : ℤ)) h2
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h
        convert h using 1 <;> ring
      have h3' : (n + 1) * n.choose 2 = 3 * (n + 1).choose 3 := by
        convert h3 using 1 <;> ring
      have h3Z : ((n : ℤ) + 1) * (n.choose 2 : ℤ) =
          (3 : ℤ) * ((n + 1).choose 3 : ℤ) := by
        exact_mod_cast h3'
      have hC : (n + 2).choose 3 = n + n.choose 2 + (n + 1).choose 3 := by
        rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
        simp [Nat.add_assoc]
      rw [compressedMomentValue, hD, hJ, GeneralProfileBands.Phi_closed_form 4 n (by norm_num)]
      have hCZ : ((n + 2).choose 3 : ℤ) =
          (n : ℤ) + (n.choose 2 : ℤ) + ((n + 1).choose 3 : ℤ) := by
        exact_mod_cast hC
      have harg : n + 4 - 2 = n + 2 := by omega
      rw [harg]
      norm_num at ⊢
      rw [hCZ]
      push_cast at *
      linear_combination h3Z - 2 * h2Z
  | succ q hq ih =>
      have hI : Finset.Icc 2 (q + 1 - 1) = insert q (Finset.Icc 2 (q - 1)) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : q ∉ Finset.Icc 2 (q - 1) := by
        simp only [Finset.mem_Icc]
        omega
      have hD : BD (q + 1) n = BD q n + (n + q - 2).choose q := by
        unfold BD
        rw [hI, Finset.sum_insert hnot]
        ring
      have hJ : BJ (q + 1) n = BJ q n + (q + 1) * (n + q - 2).choose q := by
        unfold BJ
        rw [hI, Finset.sum_insert hnot]
        ring
      rw [compressedMomentValue, hD, hJ, GeneralProfileBands.Phi_succ q n hq]
      have hM := momentIdentity q n (by omega)
      rw [compressedMomentValue] at ih
      push_cast at *
      linear_combination ih + hM

/-- Every Apéry level element has an exact first-level representation of length at most its level. -/
lemma exists_exact_X1_of_aperyLevel (S : NS) (hconc : Concentrated S)
    {j x : ℕ} (hj : 1 ≤ j) (hjq : j ≤ S.q) (hx : x ∈ aperyLevel S j) :
    ∃ r ∈ Finset.Icc 1 j, x ∈ sumExact (X1 S) r := by
  -- The general stratum decomposition supplies an exact `Pleft` representation.
  obtain ⟨r, hr, hxr⟩ := exists_gStratum_of_aperyLevel_gen hj hjq hx
  -- Convert it to a representation from `Pleft \ {m} = X₁`.
  have hxa := (mem_gStratum.mp hxr).1
  have hexact := (mem_gStratum.mp hxr).2.1
  have hxB := (Paper30.sumExact_A_iff_B_of_mem_aperyLevel hxa r).mp hexact
  rw [B_eq_X1 S hconc] at hxB
  exact ⟨r, hr, hxB⟩

/-- (H1) identifies the whole Apéry level `r+1` with the exact `r`-fold sumset. -/
lemma aperyLevel_eq_sumExact_of_H1 (S : NS) (hconc : Concentrated S) (h1 : H1 S)
    {r : ℕ} (hr : 2 ≤ r) (hrq : r ≤ S.q - 1) :
    aperyLevel S (r + 1) = sumExact (X1 S) r := by
  ext x
  constructor
  · intro hx
    -- Take a shortest supplied representation and compare the two level formulas.
    obtain ⟨s, hs, hxs⟩ := exists_exact_X1_of_aperyLevel S hconc (by omega) (by omega) hx
    have hxlevel := ((S.mem_Xlevel).mp (aperyLevel_subset_Xlevel S (r + 1) hx)).2
    by_cases hs2 : 2 ≤ s
    · by_cases hsr : s = r + 1
      · -- The only possible longer representation is excluded by (H1), or by (H2) at the top.
        have hxap := Xlevel_isApery (aperyLevel_subset_Xlevel S (r + 1) hx)
        by_cases hsq : s = S.q
        · have h2 := H2_of_H1 S (by omega) h1
          have hxsq : x ∈ sumExact (X1 S) S.q := by rwa [← hsq]
          exact (h2 x hxsq hxap).elim
        · have hslevel := (h1 s hs2 (by omega)).2 x hxs |>.2
          have heq := inLevel_unique hslevel hxlevel
          omega
      · have hsle : s ≤ r := by
          have hs' := Finset.mem_Icc.mp hs
          omega
        have hslevel := (h1 s hs2 (by omega)).2 x hxs |>.2
        have heq := inLevel_unique hslevel hxlevel
        have hs' : s = r := by omega
        rwa [← hs']
    · have hs1 : s = 1 := by
        have hs' := Finset.mem_Icc.mp hs
        omega
      subst s
      have hxX1 : x ∈ X1 S := mem_sumExact_one.mp hxs
      have hlevel1 := ((S.mem_Xlevel).mp hxX1).2
      have heq := inLevel_unique hlevel1 hxlevel
      omega
  · intro hx
    exact mem_aperyLevel_of_H1At S hr hrq hx (h1 r hr hrq)

/-- For positive levels at most `q`, `alpha` is the cardinality of `aperyLevel`. -/
lemma alpha_eq_card_aperyLevel (S : NS) {j : ℕ} (hj : 1 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = (aperyLevel S j).card := by
  by_cases htop : j = S.q
  · subst j
    simp [NS.alpha, aperyLevel]
  · have hlt : j < S.q := by omega
    simp [NS.alpha, aperyLevel, htop, hlt]

/-- The second Apéry level vanishes under concentration and (H1). -/
lemma alpha_two_of_H1 (S : NS) (hq : 4 ≤ S.q) (hconc : Concentrated S) (h1 : H1 S) :
    S.alpha 2 = 0 := by
  rw [alpha_eq_card_aperyLevel S (by norm_num) (by omega)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  -- A level-two element has exact length one or two; both alternatives contradict its level.
  obtain ⟨r, hr, hxr⟩ := exists_exact_X1_of_aperyLevel S hconc (by norm_num) (by omega) hx
  have hxlevel := ((S.mem_Xlevel).mp (aperyLevel_subset_Xlevel S 2 hx)).2
  have hr12 : r = 1 ∨ r = 2 := by
    have hr' := Finset.mem_Icc.mp hr
    omega
  rcases hr12 with rfl | rfl
  · have hxX1 : x ∈ X1 S := mem_sumExact_one.mp hxr
    have hlevel1 := ((S.mem_Xlevel).mp hxX1).2
    have heq := inLevel_unique hlevel1 hxlevel
    omega
  · have hlevel3 := (h1 2 (by norm_num) (by omega)).2 x hxr |>.2
    have heq := inLevel_unique hlevel3 hxlevel
    omega

/-- Higher level counts under (H1) are the shifted stars-and-bars numbers. -/
lemma alpha_of_H1 (S : NS) (hconc : Concentrated S) (h1 : H1 S)
    {j : ℕ} (hj : 3 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = (S.Pleft.card + (j - 1) - 2).choose (j - 1) := by
  -- Set `r = j - 1` and apply the level/sumset equality.
  have hr : 2 ≤ j - 1 := by omega
  have hrq : j - 1 ≤ S.q - 1 := by omega
  rw [alpha_eq_card_aperyLevel S (by omega) hjq]
  have hset := aperyLevel_eq_sumExact_of_H1 S hconc h1 hr hrq
  have hjr : j - 1 + 1 = j := by omega
  rw [← hjr, hset]
  exact (h1 (j - 1) hr hrq).1

/-- In a concentrated profile, all left primitives are exactly the level-one primitives. -/
lemma Pleft_eq_Plevel_one_of_concentrated (S : NS) (hq : 2 ≤ S.q)
    (hconc : Concentrated S) : S.Pleft = S.Plevel 1 := by
  -- Both sets are `{m} ∪ X₁` by definition and by the level-one lemma.
  exact hconc.trans (Depth5Gen.Plevel_one_eq (S := S) hq).symm

/-- The first profile entry is `n`. -/
lemma p_one_of_concentrated (S : NS) (hq : 2 ≤ S.q) (hconc : Concentrated S) :
    S.p 1 = S.Pleft.card := by
  -- Use `Pleft = Plevel 1` and `p₁ = |Plevel 1|`.
  unfold NS.p
  rw [← Pleft_eq_Plevel_one_of_concentrated S hq hconc]

/-- Every other left-primitive profile entry below `q` vanishes. -/
lemma p_eq_zero_of_concentrated (S : NS) (hq : 2 ≤ S.q) (hconc : Concentrated S)
    {j : ℕ} (hj : 2 ≤ j) (hjq : j ≤ S.q - 1) : S.p j = 0 := by
  unfold NS.p
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  -- A level-`j` primitive would also belong to `Pleft = Plevel 1`.
  have hxleft : x ∈ S.Pleft := by
    apply (S.mem_Pleft).mpr
    exact ⟨(S.mem_Plevel.mp hx).2.2, Plevel_lt_conductor_gen (by omega) (by omega) hx⟩
  rw [Pleft_eq_Plevel_one_of_concentrated S hq hconc] at hxleft
  have hlevelj := (S.mem_Plevel.mp hx).2.1
  have hlevel1 := (S.mem_Plevel.mp hxleft).2.1
  have heq := inLevel_unique hlevelj hlevel1
  omega

/-- The profile-weighted sum `Lp` vanishes under concentration. -/
lemma Lp_eq_zero_of_concentrated (S : NS) (hq : 2 ≤ S.q) (hconc : Concentrated S) :
    Lp S = 0 := by
  unfold Lp
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Icc] at hj
  by_cases hj1 : j = 1
  · subst j
    simp
  · rw [p_eq_zero_of_concentrated S hq hconc (by omega) hj.2]
    simp

/-- The non-profile level total at `j` agrees with the shifted binomial coefficient. -/
lemma bLevel_of_H1 (S : NS) (hq : 4 ≤ S.q) (hconc : Concentrated S) (h1 : H1 S)
    {j : ℕ} (hj : 2 ≤ j) (hjq : j ≤ S.q) :
    bLevel S j = if j = 2 then 0 else (S.Pleft.card + (j - 1) - 2).choose (j - 1) := by
  by_cases hj2 : j = 2
  · -- Level two has neither a profile contribution nor an Apéry contribution.
    subst j
    rw [if_pos rfl]
    have halpha := alpha_two_of_H1 S hq hconc h1
    have hpa := alpha_eq_p_add_bLevel (S := S) (j := 2) (by omega : 2 ≤ S.q)
      (by norm_num) (by omega)
    rw [p_eq_zero_of_concentrated S (by omega) hconc (by norm_num) (by omega), halpha] at hpa
    omega
  · rw [if_neg hj2]
    by_cases htop : j = S.q
    · -- At the top, `alpha_q = b_q` directly.
      subst j
      rw [← alpha_q_eq_bLevel (S := S) (by omega : 2 ≤ S.q)]
      exact alpha_of_H1 S hconc h1 (by omega) hjq
    · -- Below the top, the profile entry is zero and `alpha_j = b_j`.
      have hpa := alpha_eq_p_add_bLevel (S := S) (j := j) (by omega : 2 ≤ S.q) hj (by omega)
      rw [p_eq_zero_of_concentrated S (by omega) hconc hj (by omega)] at hpa
      have ha := alpha_of_H1 S hconc h1 (by omega) hjq
      omega

/-- Reindex the binomial sum `BD` by levels `j = r+1`. -/
lemma BD_eq_level_sum (q n : ℕ) (hq : 2 ≤ q) :
    BD q n = ∑ j ∈ Finset.Icc 2 q,
      (if j = 2 then 0 else (n + (j - 1) - 2).choose (j - 1)) := by
  classical
  have hI : Finset.Icc 2 q = insert 2 (Finset.Icc 3 q) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.sum_insert (by simp)]
  simp only [ite_true, zero_add]
  unfold BD
  apply Finset.sum_bij (fun r _ => r + 1)
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr2 : r + 1 ≠ 2 := by omega
    simp [hr2]

/-- Reindex the weighted binomial sum `BJ` by levels `j = r+1`. -/
lemma BJ_eq_level_sum (q n : ℕ) (hq : 2 ≤ q) :
    BJ q n = ∑ j ∈ Finset.Icc 2 q, j *
      (if j = 2 then 0 else (n + (j - 1) - 2).choose (j - 1)) := by
  classical
  have hI : Finset.Icc 2 q = insert 2 (Finset.Icc 3 q) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.sum_insert (by simp)]
  simp only [ite_true, mul_zero, zero_add]
  unfold BJ
  apply Finset.sum_bij (fun r _ => r + 1)
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    have hr2 : r + 1 ≠ 2 := by omega
    simp [hr2]

/-- The total number of higher strata is `BD`. -/
lemma Dtotal_eq_BD_of_H1 (S : NS) (hq : 4 ≤ S.q) (hconc : Concentrated S) (h1 : H1 S) :
    Dtotal S = BD S.q S.Pleft.card := by
  rw [BD_eq_level_sum _ _ (by omega : 2 ≤ S.q)]
  unfold Dtotal
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact bLevel_of_H1 S hq hconc h1 hj.1 hj.2

/-- The level-weighted total of higher strata is `BJ`. -/
lemma Jtotal_eq_BJ_of_H1 (S : NS) (hq : 4 ≤ S.q) (hconc : Concentrated S) (h1 : H1 S) :
    Jtotal S = BJ S.q S.Pleft.card := by
  rw [BJ_eq_level_sum _ _ (by omega : 2 ≤ S.q)]
  unfold Jtotal
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [bLevel_of_H1 S hq hconc h1 hj.1 hj.2]

/-- **Theorem `thm:h1h2`, exact shifted `W₀` identity.** -/
theorem W0_sub_rho_eq_Phi_of_H1 (S : NS) (hq : 4 ≤ S.q) (hconc : Concentrated S)
    (h1 : H1 S) : S.W0 - (S.rho : ℤ) = NumericalSemigroup.FinalConditional.Phi S.q S.Pleft.card := by
  -- Start with the project's exact `D,J` expansion of `W₀ - ρ`.
  have h := expansion_beta_DJ S hq
  -- Concentration and (H1) evaluate all three level sums.
  rw [Lp_eq_zero_of_concentrated S (by omega) hconc,
    Dtotal_eq_BD_of_H1 S hq hconc h1, Jtotal_eq_BJ_of_H1 S hq hconc h1] at h
  -- The remaining expression is the binomial moment identity proved above.
  rw [← compressedMomentValue_eq_Phi S.q S.Pleft.card hq]
  unfold compressedMomentValue
  push_cast
  linear_combination h

/-- Complete packaged form of `thm:h1h2` used in the report. -/
theorem thm_h1h2 (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hconc : Concentrated S) :
    ((H1 S ∧ H2 S) ↔ (CompressedHilbert S 1 2 ∧ CompressedHilbert S 2 S.q)) ∧
      ((H1 S ∧ H2 S) →
        (∀ w, 2 ≤ w → CompressedHilbert S w S.q) ∧
          S.W0 - (S.rho : ℤ) = NumericalSemigroup.FinalConditional.Phi S.q S.Pleft.card) := by
  -- Reuse the equivalence and then evaluate the compressed moments.
  refine ⟨thm_h1h2_compressed_iff S hq hn hconc, ?_⟩
  rintro ⟨h1, h2⟩
  have hc := thm_compressed_hilbert S hq hn hconc h1 h2
  exact ⟨hc.2, W0_sub_rho_eq_Phi_of_H1 S hq hconc h1⟩

/-- Explicit recalled input for the shifted-family construction of Adrabi and Fahid.
It records the stronger Apéry/distinctness facts proved in the construction,
not merely the shorter printed level inclusion. -/
def ShiftedFamilyExistence : Prop :=
  ∀ q n, 4 ≤ q → 2 ≤ n → ∃ S : NS,
    S.q = q ∧ S.Pleft.card = n ∧ Concentrated S ∧
      S.W0 - (S.rho : ℤ) = NumericalSemigroup.FinalConditional.Phi q n ∧
      (∀ r, 2 ≤ r → r ≤ q - 1 → H1At S r) ∧
      (∀ x ∈ sumExact (X1 S) q, S.conductor + S.mult < x)

/-- **Theorem `thm:shifted`**, conditional on the explicitly named recalled construction. -/
theorem thm_shifted (hshift : ShiftedFamilyExistence) (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ Concentrated S ∧
      S.W0 - (S.rho : ℤ) = NumericalSemigroup.FinalConditional.Phi q n ∧
      (∀ r, 2 ≤ r → r ≤ q - 1 →
        ∀ x ∈ sumExact (X1 S) r, S.inLevel (r + 1) x) ∧
      (∀ x ∈ sumExact (X1 S) q, S.conductor + S.mult < x) := by
  -- Take the constructed semigroup and project the level condition out of `H1At`.
  obtain ⟨S, hqS, hnS, hconc, hW, h1, htail⟩ := hshift q n hq hn
  refine ⟨S, hqS, hnS, hconc, hW, ?_, htail⟩
  intro r hr hrq x hx
  exact (h1 r hr hrq).2 x hx |>.2

/-- **Corollary `cor:existence`**, again with the recalled construction made explicit. -/
theorem cor_existence (hshift : ShiftedFamilyExistence) (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    ∃ S : NS, S.q = q ∧ S.Pleft.card = n ∧ Concentrated S ∧ H1 S ∧ H2 S := by
  -- The recalled data contain (H1) directly; the last-level argument gives (H2).
  obtain ⟨S, hqS, hnS, hconc, hW, h1, htail⟩ := hshift q n hq hn
  have h1S : H1 S := by
    intro r hr hrq
    apply h1 r hr
    rw [← hqS]
    exact hrq
  have h2S : H2 S := by
    intro x hx hxap
    -- A `q`-sum above `c+m` cannot be Apéry.
    rw [hqS] at hx
    have hlt := htail x hx
    have hbound := S.apery_lt_conductor_add_mult hxap
    omega
  exact ⟨S, hqS, hnS, hconc, h1S, h2S⟩

/-- A finite Hilbert table, with zero entries beyond its explicit list. -/
def HilbertList (S : NS) (w : ℕ) (h : List ℕ) : Prop :=
  ∀ r, hilbertQ S w r = h.getD r 0

/-- Noncompression can be certified by a single degree. -/
lemma not_compressedHilbert_of_degree_ne (S : NS) {w d r : ℕ}
    (hne : hilbertQ S w r ≠
      if r < d then Paper30.monoDeg (S.Pleft.card - 1) r else 0) :
    ¬ CompressedHilbert S w d := by
  -- A compressed Hilbert function would contradict the unequal value in that degree.
  intro hc
  exact hne (hc r)

/-- Exact data for `S₁₁`; realization is kept separate from the noncompression deduction. -/
structure S11Data (S : NS) : Prop where
  q : S.q = 11
  n : S.Pleft.card = 10
  m : S.mult = 1000
  c : S.conductor = 10999
  rho : S.rho = 1
  e : S.embeddingDim = 931
  W0 : S.W0 = 3112
  p1 : S.p 1 = 4
  p2 : S.p 2 = 6
  prest : ∀ j, 3 ≤ j → j ≤ 10 → S.p j = 0
  Q1 : HilbertList S 1 [1, 3, 3, 3]
  Q2 : HilbertList S 2 [1, 9, 6, 4]
  Q11 : HilbertList S 11 [1, 9, 17, 19, 15, 15, 3]

/-- The printed `S₁₁` Hilbert tables imply noncompression of `Q₁` and `Q₂`. -/
theorem S11_noncompressed (S : NS) (h : S11Data S) :
    ¬ CompressedHilbert S 1 2 ∧ ¬ CompressedHilbert S 2 11 := by
  constructor
  · -- Degree two is nonzero in the table but zero in the square Veronese model.
    apply not_compressedHilbert_of_degree_ne S (r := 2)
    have hh := h.Q1 2
    norm_num at hh ⊢
    omega
  · -- Degree two is `6`, not the compressed value `45` in nine variables.
    apply not_compressedHilbert_of_degree_ne S (r := 2)
    have hh := h.Q2 2
    norm_num at hh ⊢
    rw [h.n]
    norm_num [Paper30.monoDeg_eq_choose, Nat.choose] at hh ⊢
    omega

/-- Exact data for `S₁₂`. -/
structure S12Data (S : NS) : Prop where
  q : S.q = 12
  n : S.Pleft.card = 12
  m : S.mult = 1000
  c : S.conductor = 11999
  rho : S.rho = 1
  W0 : S.W0 = 5209
  p1 : S.p 1 = 4
  p2 : S.p 2 = 8
  prest : ∀ j, 3 ≤ j → j ≤ 11 → S.p j = 0
  Q1 : HilbertList S 1 [1, 3, 3, 3]
  Q2 : HilbertList S 2 [1, 11, 6, 3]
  Q12 : HilbertList S 12 [1, 11, 20, 20, 17, 17, 17]

/-- The printed `S₁₂` Hilbert tables imply noncompression of `Q₁`, `Q₂`, and `Q₁₂`. -/
theorem S12_noncompressed (S : NS) (h : S12Data S) :
    ¬ CompressedHilbert S 1 2 ∧ ¬ CompressedHilbert S 2 12 ∧
      ¬ CompressedHilbert S 12 12 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Use the nonzero degree-two entry of `Q₁`.
    apply not_compressedHilbert_of_degree_ne S (r := 2)
    have hh := h.Q1 2
    norm_num at hh ⊢
    omega
  · -- The degree-two entry `6` differs from the two-variable-index benchmark `66`.
    apply not_compressedHilbert_of_degree_ne S (r := 2)
    have hh := h.Q2 2
    norm_num at hh ⊢
    rw [h.n]
    norm_num [Paper30.monoDeg_eq_choose, Nat.choose] at hh ⊢
    omega
  · -- The same degree also distinguishes `Q₁₂` from the depth-twelve compressed model.
    apply not_compressedHilbert_of_degree_ne S (r := 2)
    have hh := h.Q12 2
    norm_num at hh ⊢
    rw [h.n]
    norm_num [Paper30.monoDeg_eq_choose, Nat.choose] at hh ⊢
    omega

end

/-- Exact realization data for the Delgado family at parameter `R ≥ 2`. -/
structure DelgadoData (S : NS) (R : ℕ) : Prop where
  hR : 2 ≤ R
  q : S.q = 2 * R
  m : S.mult = R ^ 2 + 4 * R + 2
  rho : S.rho = 0
  n : S.Pleft.card = 3
  conc : Concentrated S
  W0 : S.W0 = -(R.choose 2 : ℤ)
  Wpos : 0 < S.W
  beta_low : ∀ i, 1 ≤ i → i ≤ R → Paper30.beta S (2 * i - 1) i = i + 1
  beta_top : Paper30.beta S (2 * R) (R + 1) = R + 2
  beta_zero : ∀ j r,
    (∀ i, 1 ≤ i → i ≤ R → (j, r) ≠ (2 * i - 1, i)) →
      (j ≠ 2 * R ∨ r ≠ R + 1) → Paper30.beta S j r = 0
  qsum_above : ∀ x ∈ sumExact (X1 S) (2 * R), S.conductor + S.mult < x
  Q1 : ∀ r, hilbertQ S 1 r = if r < 2 then r + 1 else 0
  Qw : ∀ w, 2 ≤ w → w ≤ 2 * R → ∀ r, hilbertQ S w r =
    if w < R then (if r < w + 1 then r + 1 else 0)
    else (if r < R + 2 then r + 1 else 0)

/-- The monomial count in two variables is the consecutive integer sequence. -/
lemma monoDeg_two_variables (S : NS) (hn : S.Pleft.card = 3) (r : ℕ) :
    Paper30.monoDeg (S.Pleft.card - 1) r = r + 1 := by
  -- Apply stars and bars with `s = 2`.
  rw [hn, Paper30.monoDeg_eq_choose]
  -- The resulting upper binomial argument is `r + 1`.
  have harg : 3 - 1 + r - 1 = r + 1 := by omega
  rw [harg]
  exact Nat.choose_succ_self_right r

/-- Delgado (H2) follows immediately from the exact lower bound on `q`-sums. -/
lemma delgado_H2_of_data (S : NS) {R : ℕ} (h : DelgadoData S R) : H2 S := by
  -- Rewrite depth `q = 2R` and use `x > c+m`, incompatible with Apéry's upper bound.
  intro x hx hxap
  rw [h.q] at hx
  have hgt := h.qsum_above x hx
  have hlt := S.apery_lt_conductor_add_mult hxap
  omega

/-- For `R ≥ 3`, (H1) fails at `r = 3`, as witnessed by the level-five stratum. -/
lemma delgado_not_H1At_three_of_data (S : NS) {R : ℕ} (hR : 3 ≤ R)
    (h : DelgadoData S R) : ¬ H1At S 3 := by
  -- The beta count at `(j,r) = (5,3)` is four, so choose one of its elements.
  have hbeta := h.beta_low 3 (by norm_num) hR
  have hcard : 0 < (Paper30.betaStratum S 5 3).card := by
    rw [show (Paper30.betaStratum S 5 3).card = Paper30.beta S 5 3 from rfl, hbeta]
    norm_num
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  -- Any (H1) witness would put this same element in level four instead of level five.
  intro hH
  have hxdata := Paper30.mem_betaStratum.mp hx
  have hxlevel5 := ((S.mem_Xlevel).mp (aperyLevel_subset_Xlevel S 5 hxdata.1)).2
  have hxX1 : x ∈ sumExact (X1 S) 3 := by
    have hB := hxdata.2.1
    rwa [B_eq_X1 S h.conc] at hB
  have hxlevel4 := hH.2 x hxX1 |>.2
  have heq := inLevel_unique hxlevel5 hxlevel4
  norm_num at heq

/-- Delgado quotients are noncompressed at every width `2 ≤ w ≤ 2R` when `R ≥ 3`. -/
theorem delgado_noncompressed_of_data (S : NS) {R : ℕ} (hR : 3 ≤ R)
    (h : DelgadoData S R) (w : ℕ) (hw : 2 ≤ w) (hwq : w ≤ 2 * R) :
    ¬ CompressedHilbert S w (2 * R) := by
  -- At degree `R+2`, the displayed quotient has vanished while the compressed model has not.
  apply not_compressedHilbert_of_degree_ne S (w := w) (d := 2 * R) (r := R + 2)
  have hh := h.Qw w hw hwq (R + 2)
  have hzero : hilbertQ S w (R + 2) = 0 := by
    by_cases hwr : w < R
    · rw [if_pos hwr, if_neg (by omega : ¬ R + 2 < w + 1)] at hh
      exact hh
    · rw [if_neg hwr, if_neg (by omega : ¬ R + 2 < R + 2)] at hh
      exact hh
  rw [hzero]
  -- Evaluate the compressed two-variable benchmark at the same degree.
  have hpos : (if R + 2 < 2 * R then Paper30.monoDeg (S.Pleft.card - 1) (R + 2) else 0) ≠ 0 := by
    rw [if_pos (by omega : R + 2 < 2 * R), h.n]
    have hmono : Paper30.monoDeg (3 - 1) (R + 2) = R + 3 := by
      rw [Paper30.monoDeg_eq_choose]
      have harg : 3 - 1 + (R + 2) - 1 = R + 3 := by omega
      rw [harg]
      exact Nat.choose_succ_self_right (R + 2)
    rw [hmono]
    omega
  intro hEq
  exact hpos hEq.symm

/-- At `R = 2`, the Delgado quotient formulas are exactly the compressed formulas. -/
theorem delgado_compressed_R_two_of_data (S : NS) (h : DelgadoData S 2) (w : ℕ)
    (hw : 2 ≤ w) (hwq : w ≤ 4) :
    CompressedHilbert S 1 2 ∧ CompressedHilbert S w 4 := by
  constructor
  · intro r
    rw [h.Q1 r, h.n]
    by_cases hr : r < 2
    · rw [if_pos hr, if_pos hr]
      have hm := monoDeg_two_variables S h.n r
      rw [h.n] at hm
      exact hm.symm
    · rw [if_neg hr, if_neg hr]
  · intro r
    have hh := h.Qw w hw (by simpa using hwq) r
    rw [if_neg (by omega : ¬ w < 2)] at hh
    rw [h.n]
    by_cases hr : r < 4
    · rw [if_pos hr] at hh ⊢
      rw [hh]
      have hm := monoDeg_two_variables S h.n r
      rw [h.n] at hm
      exact hm.symm
    · rw [if_neg hr] at hh ⊢
      exact hh

end Paper17M8
end NumericalSemigroup
