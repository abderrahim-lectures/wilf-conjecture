import NumericalSemigroup.Q7SmallWeight

set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup
open Section5

namespace GeneralProfilesD7
namespace Q7Small
attribute [local irreducible] profList cuOf typeAt numTypes stratumAll repList

noncomputable section

lemma typeAt_lo_ge_r (p : List Nat) (c : Cell) (ti : Fin (numTypes p c)) :
    (typeAt p c ti).r ≤ (typeAt p c ti).lo := by
  rcases typeAt_spec p c ti with ⟨r0, cu, hmk⟩
  have hinv := mkType_some_inv hmk
  have hlo : (typeAt p c ti).lo = (typeLoInt p c r0 cu).toNat := by
    simpa using congrArg TypeInfo.lo hinv.2.2
  have htr : (typeAt p c ti).r = r0 := mkType_some_r hmk
  rw [hlo, htr]
  have hr0nonneg : (0 : Int) ≤ Int.ofNat r0 := Int.natCast_nonneg r0
  have hmax : (Int.ofNat r0) ≤ typeLoInt p c r0 cu := by
    unfold typeLoInt
    dsimp only
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnonneg : (0 : Int) ≤ typeLoInt p c r0 cu := le_trans hr0nonneg hmax
  have hcast : ((typeLoInt p c r0 cu).toNat : Int) = typeLoInt p c r0 cu :=
    Int.toNat_of_nonneg hnonneg
  have hle : ((r0 : Nat) : Int) ≤ ((typeLoInt p c r0 cu).toNat : Int) := by
    rw [hcast]; exact hmax
  exact_mod_cast hle

/-- Generic split of a natural-level indicator sum into level fibers. -/
lemma sum_card_filters_eq_indicator {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → Nat) (J : Finset Nat) :
    (∑ j ∈ J, ((U.filter (fun z => f z = j)).card : ℚ)) =
      ∑ z ∈ U, (if f z ∈ J then (1 : ℚ) else 0) := by
  classical
  have h1 : ∀ j ∈ J, ((U.filter (fun z => f z = j)).card : ℚ) =
      ∑ z ∈ U, (if f z = j then (1 : ℚ) else 0) := by
    intro j hj
    have hcard : (U.filter (fun z => f z = j)).card =
        ∑ z ∈ U, if f z = j then (1 : Nat) else 0 := by
      rw [← Finset.sum_filter]
      simp
    calc ((U.filter (fun z => f z = j)).card : ℚ)
        = ((∑ z ∈ U, if f z = j then (1 : Nat) else 0 : Nat) : ℚ) := by rw [hcard]
      _ = ∑ z ∈ U, (if f z = j then (1 : ℚ) else 0) := by
            rw [Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro z hz
            by_cases h : f z = j <;> simp [h]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hzJ : f z ∈ J
  · rw [Finset.sum_eq_single (f z)]
    · simp [hzJ]
    · intro b hb hne; simp [hne.symm]
    · intro hnot; exact absurd hzJ hnot
  · have hzero : ∀ b ∈ J, (if f z = b then (1 : ℚ) else 0) = 0 := by
      intro b hb; by_cases h : f z = b
      · exfalso; exact hzJ (h ▸ hb)
      · simp [h]
    rw [Finset.sum_eq_zero hzero, if_neg hzJ]

/-- Splitting a level-dependent sum over a `typeFilter` into exact-level fibers. -/
lemma sum_typeFilter_weight_eq_levels (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (ti : Fin (numTypes (profList S) c)) (u : Nat → ℚ) :
    (∑ z ∈ typeFilter S c ti, u (levelOf S z)) =
      ∑ j ∈ Finset.Icc (typeAt (profList S) c ti).r 7,
        u j * (((typeFilter S c ti).filter (fun z => levelOf S z = j)).card : ℚ) := by
  let t := typeAt (profList S) c ti
  have hb : ∀ z ∈ typeFilter S c ti, t.r ≤ levelOf S z ∧ levelOf S z ≤ 7 := by
    intro z hz
    have h1 := typeFilter_level_mem S hq hp6 hcell hc ti hz
    have h2 := typeAt_lo_ge_r (profList S) c ti
    have h3 := typeAt_hi_le_seven (profList S) c ti
    change (typeAt (profList S) c ti).r ≤ levelOf S z ∧ levelOf S z ≤ 7
    omega
  exact (sum_fiber_weight (typeFilter S c ti) (levelOf S) t.r 7 hb u).symm

lemma biUnion_typeFilter_eq_stratumAll (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    (Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r)).biUnion (fun ti => typeFilter S c ti)
      = stratumAll S r := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨ti, hti, hzti⟩
    rw [Finset.mem_filter] at hti
    rw [typeFilter, Finset.mem_filter] at hzti
    rw [hti.2] at hzti
    exact hzti.1
  · intro hz
    rcases exists_typeAt_cuOf S hq hp6 hcell hc hr2 hr7 hz with ⟨ti, hcu, htr⟩
    refine Finset.mem_biUnion.mpr ⟨ti, ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ ti, htr⟩
    · rw [typeFilter, Finset.mem_filter]
      exact ⟨by rw [htr]; exact hz, by rw [htr]; exact hcu.symm⟩

lemma pairwiseDisjoint_typeFilter (S : NS) {c : Cell} {r : Nat} :
    (↑(Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r)) : Set _).PairwiseDisjoint
      (fun ti => typeFilter S c ti) := by
  intro ti1 h1 ti2 h2 hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have h1m : ti1 ∈ Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
      (typeAt (profList S) c ti).r = r) := by simpa using h1
  have h2m : ti2 ∈ Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
      (typeAt (profList S) c ti).r = r) := by simpa using h2
  rw [Finset.mem_filter] at h1m h2m
  unfold typeFilter at hz1 hz2
  rw [Finset.mem_filter] at hz1 hz2
  apply hne
  apply typeAt_inj_cuOf (p := profList S) (c := c) (S := S) (r := r) (z := z)
  · rw [h1m.2] at hz1; exact hz1.2.symm
  · exact h1m.2
  · rw [h2m.2] at hz2; exact hz2.2.symm
  · exact h2m.2

lemma sum_typeFilter_cards (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    (∑ ti ∈ Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r), (((typeFilter S c ti).card : Nat) : ℚ))
      = ∑ j ∈ Finset.Icc r 7, (Depth5Gen.gbeta S (Bset S) j r : ℚ) := by
  have hcard := Finset.card_biUnion (pairwiseDisjoint_typeFilter (S := S) (c := c) (r := r))
  rw [biUnion_typeFilter_eq_stratumAll S hq hp6 hcell hc hr2 hr7,
    card_stratumAll S hq hr2] at hcard
  have hcast := congrArg (fun n : Nat => (n : ℚ)) hcard
  push_cast at hcast
  exact hcast.symm

lemma biUnion_filtered_typeFilter_eq_AStrata (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r j0 : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    (Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r)).biUnion
        (fun ti => (typeFilter S c ti).filter (fun z => levelOf S z = j0))
      = AStrata S j0 r := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨ti, hti, hzti⟩
    rw [Finset.mem_filter] at hti hzti
    have hz1 : z ∈ typeFilter S c ti := hzti.1
    rw [typeFilter, Finset.mem_filter] at hz1
    have hzlev : levelOf S z = j0 := hzti.2
    have hmem := mem_AStrata_levelOf S hz1.1
    rw [hzlev] at hmem
    rw [hti.2] at hmem
    exact hmem
  · intro hz
    have hzlev : levelOf S z = j0 := levelOf_eq_of_inLevel S (AStrata_inLevel hz)
    have hrj : r ≤ j0 := AStrata_r_le_level S hr2 hz
    have hzAll : z ∈ stratumAll S r := by
      rw [mem_stratumAll]
      refine ⟨j0, Finset.mem_Icc.mpr ⟨hrj, ?_⟩, hz⟩
      exact AStrata_level_le_seven S hq (by omega) hz
    rcases exists_typeAt_cuOf S hq hp6 hcell hc hr2 hr7 hzAll with ⟨ti, hcu, htr⟩
    refine Finset.mem_biUnion.mpr ⟨ti, ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ ti, htr⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, hzlev⟩
      rw [typeFilter, Finset.mem_filter]
      exact ⟨by rw [htr]; exact hzAll, by rw [htr]; exact hcu.symm⟩

lemma sum_typeFilter_level_card (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r j0 : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    (∑ ti ∈ Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r),
        ((((typeFilter S c ti).filter (fun z => levelOf S z = j0)).card : Nat) : ℚ))
      = (Depth5Gen.gbeta S (Bset S) j0 r : ℚ) := by
  have hdisj : (↑(Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
      (typeAt (profList S) c ti).r = r)) : Set _).PairwiseDisjoint
      (fun ti => (typeFilter S c ti).filter (fun z => levelOf S z = j0)) := by
    intro ti1 h1 ti2 h2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    have h1m : ti1 ∈ Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r) := by simpa using h1
    have h2m : ti2 ∈ Finset.univ.filter (fun ti : Fin (numTypes (profList S) c) =>
        (typeAt (profList S) c ti).r = r) := by simpa using h2
    have hd := pairwiseDisjoint_typeFilter (S := S) (c := c) (r := r) h1m h2m hne
    exact (Finset.disjoint_left.mp hd) hz1.1 hz2.1
  have hcard := Finset.card_biUnion hdisj
  rw [biUnion_filtered_typeFilter_eq_AStrata S hq hp6 hcell hc hr2 hr7] at hcard
  rw [card_AStrata_eq_gbeta (S := S) (u := j0) (r := r) (by omega)] at hcard
  have hcast := congrArg (fun n : Nat => (n : ℚ)) hcard
  push_cast at hcast
  exact hcast.symm


lemma sum_xVal_type_eq (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    (ti0 : Fin (numTypes (profList S) c)) :
    (∑ x : XVar (profList S) c,
        (if x.val.1 = ti0 then (1 : ℚ) else 0) * xVal S c x)
      = ((typeFilter S c ti0).card : ℚ) := by
  rw [sum_xVal_weight S hq hp6 hcell hc (fun ti _j => if ti = ti0 then (1 : ℚ) else 0)]
  rw [Finset.sum_eq_single ti0]
  · simp [Finset.sum_const, nsmul_eq_mul]
  · intro ti hti hne
    apply Finset.sum_eq_zero
    intro z hz
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ ti0) hnot

lemma sum_xVal_r_levelWeight (S : NS) (hq : S.q = 7) (hp6 : S.p 6 = 0)
    {c : Cell} (hcell : c ∈ cells) (hc : c.Contains S.rho S.mult)
    {r : Nat} (hr2 : 2 ≤ r) (hr7 : r ≤ 7) (u : Nat → ℚ) :
    (∑ x : XVar (profList S) c,
        (if (xType (profList S) c x).r = r then u (xLevel (profList S) c x) else 0) *
          xVal S c x)
      = ∑ j ∈ Finset.Icc r 7, u j * (Depth5Gen.gbeta S (Bset S) j r : ℚ) := by
  classical
  have hwt := sum_xVal_weight S hq hp6 hcell hc
    (fun ti j => if (typeAt (profList S) c ti).r = r then u j else (0 : ℚ))
  have hstep : ∀ ti : Fin (numTypes (profList S) c),
      (∑ z ∈ typeFilter S c ti,
          (if (typeAt (profList S) c ti).r = r then u (levelOf S z) else 0))
        = if (typeAt (profList S) c ti).r = r then
            ∑ j ∈ Finset.Icc r 7,
              u j * (((typeFilter S c ti).filter (fun z => levelOf S z = j)).card : ℚ)
          else 0 := by
    intro ti
    by_cases h : (typeAt (profList S) c ti).r = r
    · rw [if_pos h]
      have hcongr : (∑ z ∈ typeFilter S c ti,
          (if (typeAt (profList S) c ti).r = r then u (levelOf S z) else 0))
          = ∑ z ∈ typeFilter S c ti, u (levelOf S z) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [if_pos h]
      rw [hcongr]
      rw [sum_typeFilter_weight_eq_levels S hq hp6 hcell hc ti u, h]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro z hz
      rw [if_neg h]
  have hsum1 : (∑ x : XVar (profList S) c,
      (if (xType (profList S) c x).r = r then u (xLevel (profList S) c x) else 0) *
        xVal S c x)
      = ∑ ti : Fin (numTypes (profList S) c), ∑ z ∈ typeFilter S c ti,
          (if (typeAt (profList S) c ti).r = r then u (levelOf S z) else 0) := by
    rw [← hwt]
    apply Finset.sum_congr rfl
    intro x hx
    rfl
  rw [hsum1]
  rw [Finset.sum_congr rfl (fun ti hti => hstep ti)]
  rw [← Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  rw [sum_typeFilter_level_card S hq hp6 hcell hc hr2 hr7]


end

end Q7Small
end GeneralProfilesD7
