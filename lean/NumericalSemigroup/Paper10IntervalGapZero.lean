import NumericalSemigroup.Paper7GapJ
import NumericalSemigroup.AperyCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper10

open AperyCertificate

/-- Local copy of Paper 10's `Δ = {δ : m + δ ∈ X₁}` definition. -/
noncomputable def intervalGapDelta (S : NS) : Finset ℕ :=
  (S.Xlevel 1).image (fun x => x - S.mult)

/-- Minimum of a finite set of naturals, defaulting to zero when empty. -/
noncomputable def intervalGapMinOf (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.min' h else 0

/-- Maximum of a finite set of naturals, defaulting to zero when empty. -/
noncomputable def intervalGapMaxOf (A : Finset ℕ) : ℕ :=
  if h : A.Nonempty then A.max' h else 0

/-- The minimum member belongs to a nonempty finite set. -/
theorem intervalGapMinOf_mem {A : Finset ℕ} (h : A.Nonempty) :
    intervalGapMinOf A ∈ A := by
  simp only [intervalGapMinOf, dif_pos h]
  exact Finset.min'_mem A h

/-- The minimum member is a lower bound. -/
theorem intervalGapMinOf_le {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) :
    intervalGapMinOf A ≤ d := by
  have hne : A.Nonempty := ⟨d, hd⟩
  simp only [intervalGapMinOf, dif_pos hne]
  exact Finset.min'_le A d hd

/-- The maximum member belongs to a nonempty finite set. -/
theorem intervalGapMaxOf_mem {A : Finset ℕ} (h : A.Nonempty) :
    intervalGapMaxOf A ∈ A := by
  simp only [intervalGapMaxOf, dif_pos h]
  exact Finset.max'_mem A h

/-- The maximum member is an upper bound. -/
theorem intervalGapLe_maxOf {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) :
    d ≤ intervalGapMaxOf A := by
  have hne : A.Nonempty := ⟨d, hd⟩
  simp only [intervalGapMaxOf, dif_pos hne]
  exact Finset.le_max' A d hd

/-- The minimum and maximum offset, exactly as in `Paper10Core`. -/
noncomputable def intervalGapAlphaDelta (S : NS) : ℕ := intervalGapMinOf (intervalGapDelta S)

/-- The maximum offset, exactly as in `Paper10Core`. -/
noncomputable def intervalGapBetaDelta (S : NS) : ℕ := intervalGapMaxOf (intervalGapDelta S)

/-- Depth-four concentration, exactly as in `Paper10Core`. -/
def intervalGapConcentratedQ4 (S : NS) : Prop :=
  S.q = 4 ∧ S.Pleft = Section5.firstLevelPrims S

/-- Region B, with the same predicate as `Paper10.RegionBQ4`. -/
def intervalGapRegionBQ4 (S : NS) : Prop :=
  intervalGapConcentratedQ4 S ∧ 2 * intervalGapAlphaDelta S ≥ S.mult ∧
    2 * intervalGapBetaDelta S ≥ S.mult + intervalGapAlphaDelta S

/-- Generators of a small Region B example with `p₄ = 0`. -/
def regionBZeroGens : List ℕ := [8, 12, 13, 14]

/-- Apéry table of `⟨8,12,13,14⟩ ∪ [32,∞)`, indexed by residues mod `8`. -/
def regionBZeroW : List ℕ := [0, 25, 26, 27, 12, 13, 14, 39]

/-- Generator representations certifying the nonzero Apéry table entries. -/
def regionBZeroReps : List (List ℕ) :=
  [[], [12, 13], [12, 14], [13, 14], [12], [13], [14], [12, 13, 14]]

/-- The numerical semigroup `⟨8,12,13,14⟩ ∪ [32,∞)`. -/
def regionBZeroNS : NS :=
  ofGenerators 8 (by norm_num) (by norm_num) regionBZeroGens
    (by decide) (by decide) 32 (by norm_num) (by norm_num)

/-- The Apéry table as a function on all residue labels. -/
def regionBZeroTable (r : ℕ) : ℕ := regionBZeroW.getD r 0

/-- The finite Apéry certificate passes by kernel computation. -/
theorem regionBZero_check :
    checkApery 8 regionBZeroGens 32 regionBZeroW regionBZeroReps = true := by
  decide

/-- Soundness of the Apéry certificate for the explicit semigroup. -/
theorem regionBZero_apery : IsAperyTable regionBZeroNS regionBZeroTable :=
  checkApery_sound 8 (by norm_num) (by norm_num) regionBZeroGens
    (by decide) (by decide) 32 (by norm_num) (by norm_num)
    regionBZeroW regionBZeroReps regionBZero_check

/-- The multiplicity is `8`. -/
theorem regionBZero_mult : regionBZeroNS.mult = 8 :=
  mult_ofGenerators 8 (by norm_num) (by norm_num) regionBZeroGens
    (by decide) (by decide) 32 (by norm_num) (by norm_num)

/-- The conductor is `32`, read from the largest Apéry entry `39`. -/
theorem regionBZero_conductor : regionBZeroNS.conductor = 32 := by
  rw [conductor_eq_table_sup regionBZero_apery, regionBZero_mult]
  have hsup : Finset.sup (Finset.range 8) regionBZeroTable = 39 := by
    decide
  rw [hsup]

/-- The depth is `4`. -/
theorem regionBZero_q : regionBZeroNS.q = 4 := by
  unfold NS.q
  rw [regionBZero_conductor, regionBZero_mult]

/-- The depth offset is `ρ = 0`. -/
theorem regionBZero_rho : regionBZeroNS.rho = 0 := by
  unfold NS.rho
  rw [regionBZero_q, regionBZero_mult, regionBZero_conductor]

/-- A computable primitivity test extracted from the certified Apéry table. -/
def regionBZeroPrimCheck (x : ℕ) : Bool :=
  decide (0 < x) && decide (regionBZeroTable (x % 8) ≤ x) &&
    (List.range x).all (fun y =>
      decide (¬ (0 < y ∧ regionBZeroTable (y % 8) ≤ y ∧
        regionBZeroTable ((x - y) % 8) ≤ x - y)))

/-- The computable primitivity test agrees with `NS.IsPrimitive`. -/
theorem regionBZeroPrimCheck_iff (x : ℕ) :
    regionBZeroPrimCheck x = true ↔ regionBZeroNS.IsPrimitive x := by
  rw [isPrimitive_iff_table regionBZero_apery x, regionBZero_mult]
  unfold regionBZeroPrimCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hpos, hle⟩, hall⟩
    refine ⟨hpos, hle, ?_⟩
    intro y hypos hylt hconj
    exact (hall y (List.mem_range.mpr hylt)) ⟨hypos, hconj.1, hconj.2⟩
  · rintro ⟨hpos, hle, hno⟩
    refine ⟨⟨hpos, hle⟩, ?_⟩
    intro y hy hconj
    exact hno y hconj.1 (List.mem_range.mp hy) ⟨hconj.2.1, hconj.2.2⟩

/-- No integer in the top interval `[32,40)` is primitive. -/
theorem regionBZero_not_primitive_top (x : ℕ) (hlo : 32 ≤ x) (hhi : x < 40) :
    ¬ regionBZeroNS.IsPrimitive x := by
  intro hprim
  have hcheck := (regionBZeroPrimCheck_iff x).2 hprim
  have hx : x = 32 ∨ x = 33 ∨ x = 34 ∨ x = 35 ∨
      x = 36 ∨ x = 37 ∨ x = 38 ∨ x = 39 := by omega
  have hfalse : regionBZeroPrimCheck x = false := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hfalse] at hcheck
  contradiction

/-- The fourth primitive level is empty. -/
theorem regionBZero_Plevel_four : regionBZeroNS.Plevel 4 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  have hx' := regionBZeroNS.mem_Plevel.mp hx
  have hprim := regionBZeroNS.mem_primitives.mp hx'.2.2
  have hlev : regionBZeroNS.inLevel regionBZeroNS.q x := by
    rw [regionBZero_q]
    exact hx'.2.1
  have hb := regionBZeroNS.inLevel_q_iff.mp hlev
  rw [regionBZero_conductor, regionBZero_mult] at hb
  exact regionBZero_not_primitive_top x (by omega) (by omega) hprim

/-- In particular, `p₄ = 0`. -/
theorem regionBZero_p4 : regionBZeroNS.p 4 = 0 := by
  unfold NS.p
  rw [regionBZero_Plevel_four]
  rfl

/-- The left primitives are computed by the finite table-based filter. -/
theorem regionBZero_Pleft_eq_filter : regionBZeroNS.Pleft =
    ((List.range 32).filter regionBZeroPrimCheck).toFinset := by
  classical
  ext x
  rw [NS.mem_Pleft, NS.mem_primitives]
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hprim, hlt⟩
    exact ⟨by simpa [regionBZero_conductor] using hlt,
      (regionBZeroPrimCheck_iff x).2 hprim⟩
  · rintro ⟨hlt, hcheck⟩
    exact ⟨(regionBZeroPrimCheck_iff x).1 hcheck,
      by simpa [regionBZero_conductor] using hlt⟩

/-- The left primitives are exactly `{8,12,13,14}`. -/
theorem regionBZero_Pleft : regionBZeroNS.Pleft = {8, 12, 13, 14} := by
  rw [regionBZero_Pleft_eq_filter]
  decide

/-- The full Apéry set is the eight-entry certified table. -/
theorem regionBZero_apery_set : regionBZeroNS.apery =
    {0, 12, 13, 14, 25, 26, 27, 39} := by
  rw [apery_eq_image regionBZero_apery, regionBZero_mult]
  decide

/-- The first Apéry level is `{12,13,14}`. -/
theorem regionBZero_Xlevel_one : regionBZeroNS.Xlevel 1 = {12, 13, 14} := by
  ext x
  rw [NS.mem_Xlevel, regionBZero_apery_set]
  unfold NS.inLevel
  rw [regionBZero_mult, regionBZero_rho]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The semigroup is concentrated in the sense of Paper 10. -/
theorem regionBZero_concentrated : intervalGapConcentratedQ4 regionBZeroNS := by
  refine ⟨regionBZero_q, ?_⟩
  unfold Section5.firstLevelPrims
  rw [regionBZero_Pleft, regionBZero_Xlevel_one, regionBZero_mult]

/-- Its offset set is `Δ = {4,5,6}`. -/
theorem regionBZero_Delta : intervalGapDelta regionBZeroNS = {4, 5, 6} := by
  unfold intervalGapDelta
  rw [regionBZero_Xlevel_one, regionBZero_mult]
  decide

/-- The minimum offset is `α = 4`. -/
theorem regionBZero_alphaDelta : intervalGapAlphaDelta regionBZeroNS = 4 := by
  unfold intervalGapAlphaDelta
  rw [regionBZero_Delta]
  have hne : (intervalGapDelta regionBZeroNS).Nonempty := by
    refine ⟨4, ?_⟩
    rw [regionBZero_Delta]
    decide
  have hmem := intervalGapMinOf_mem hne
  have hle := intervalGapMinOf_le (A := intervalGapDelta regionBZeroNS) (d := 4) (by
    rw [regionBZero_Delta]
    decide)
  rw [regionBZero_Delta] at hmem hle
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact by omega

/-- The maximum offset is `β = 6`. -/
theorem regionBZero_betaDelta : intervalGapBetaDelta regionBZeroNS = 6 := by
  unfold intervalGapBetaDelta
  rw [regionBZero_Delta]
  have hne : (intervalGapDelta regionBZeroNS).Nonempty := by
    refine ⟨6, ?_⟩
    rw [regionBZero_Delta]
    decide
  have hmem := intervalGapMaxOf_mem hne
  have hge := intervalGapLe_maxOf (A := intervalGapDelta regionBZeroNS) (d := 6) (by
    rw [regionBZero_Delta]
    decide)
  rw [regionBZero_Delta] at hmem hge
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact by omega

/-- The explicit semigroup belongs to Region B. -/
theorem regionBZero_regionB : intervalGapRegionBQ4 regionBZeroNS := by
  refine ⟨regionBZero_concentrated, ?_, ?_⟩
  · rw [regionBZero_alphaDelta, regionBZero_mult]
  · rw [regionBZero_betaDelta, regionBZero_alphaDelta, regionBZero_mult]

/-- **Proposition `prop:intervalgap`.** No fixed positive real constant `c`
can satisfy `p₄ ≥ c m` for every Region B concentrated depth-four semigroup.
The direct witness has `p₄ = 0`, so the proof does not use the paper's false
assertion that avoiding intervals have size at most `d₄`. -/
theorem prop_intervalgap :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ S : NS, intervalGapRegionBQ4 S →
      c * (S.mult : ℝ) ≤ (S.p 4 : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  have h := hbound regionBZeroNS regionBZero_regionB
  rw [regionBZero_mult, regionBZero_p4] at h
  norm_num at h
  nlinarith


end Paper10
end NumericalSemigroup
