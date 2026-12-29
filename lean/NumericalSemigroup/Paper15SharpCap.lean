import NumericalSemigroup.Paper15Freezing
/-!
# Paper 15: sharpened capacity

The finite level multisets and the symmetric-power capacities are those of
`Paper9Capacity`.  The sharpening here is the second factor
`|J'_{lambda,j} ∩ ℤ|`: for a fixed level multiset, all sums lie in the exact
integer intersection of the target-level interval and the offset interval.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper15
namespace SharpCap

open Freezing

/-- `r* = m-1-ρ`. -/
noncomputable def rstar (S : NS) : ℕ := S.mult - 1 - S.rho

/-- The exact integer interval `J'_{lambda,j}` from `prop:sharpcap`. -/
noncomputable def sharpInterval (S : NS) (j : ℕ) (lambda : Multiset ℕ) : Finset ℤ :=
  let r : ℤ := (lambda.card : ℤ)
  let s : ℤ := (lambda.sum : ℤ)
  let c1 : ℤ := (lambda.count 1 : ℤ)
  let m : ℤ := (S.mult : ℤ)
  let rho : ℤ := (S.rho : ℤ)
  (Finset.Ico (((j : ℤ) - s) * m - rho) (((j : ℤ) + 1 - s) * m - rho)) ∩
    (Finset.Ico (c1 - (r - c1) * rho) (r * (rstar S : ℤ) + 1))

/-- The paper's capacities `b₁ = α₁` and `bᵢ = pᵢ` for `i ≥ 2`. -/
noncomputable def paperB (S : NS) (i : ℕ) : ℕ :=
  if i = 1 then S.alpha 1 else S.p i

/-- The symmetric-power capacity with the paper's exact `bᵢ` convention. -/
noncomputable def paperCapacityWeight (S : NS) (lambda : Multiset ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 (S.q - 1),
    (paperB S i + lambda.count i - 1).choose (lambda.count i)

lemma paperCapacityWeight_eq (S : NS) (hq : 2 ≤ S.q) (lambda : Multiset ℕ) :
    Paper9.capacityWeight S lambda = paperCapacityWeight S lambda := by
  unfold Paper9.capacityWeight paperCapacityWeight
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = 1
  · subst i
    simp [paperB, Paper9.profileB, Paper9.p_one_sub_one_eq_alpha_one S hq]
  · simp [paperB, Paper9.profileB, hi]

/-- One summand of the sharpened capacity: the smaller of symmetric-power
capacity and the exact interval cardinality. -/
noncomputable def sharpWeight (S : NS) (j : ℕ) (lambda : Multiset ℕ) : ℕ :=
  min (paperCapacityWeight S lambda) (sharpInterval S j lambda).card

/-- The sharpened capacity sum at level `j`. -/
noncomputable def sharpCapacityBound (S : NS) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 j, ∑ lambda ∈ Paper9.levelWindow S j r,
    sharpWeight S j lambda

/-- Level-fiber representations whose actual sum lies in the target level. -/
noncomputable def sharpFiber (S : NS) (j r : ℕ) (lambda : Multiset ℕ) :
    Finset (Multiset ℕ) := by
  classical
  exact (Paper9.levelFiber (Paper9.leftPrimsNoM S) r
    (fun p => Paper28Section2.levelOf S p) lambda).filter
      (fun ms => S.inLevel j ms.sum)

lemma mem_sharpFiber {S : NS} {j r : ℕ} {lambda ms : Multiset ℕ} :
    ms ∈ sharpFiber S j r lambda ↔
      (ms.card = r ∧ (∀ p ∈ ms, p ∈ Paper9.leftPrimsNoM S) ∧
        ms.map (fun p => Paper28Section2.levelOf S p) = lambda) ∧
      S.inLevel j ms.sum := by
  classical
  unfold sharpFiber
  rw [Finset.mem_filter, Paper9.mem_levelFiber]

/-- Candidate sums attached to all sharp level fibers. -/
noncomputable def sharpCandidates (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 j).biUnion (fun r =>
    (Paper9.levelWindow S j r).biUnion (fun lambda =>
      (sharpFiber S j r lambda).image Multiset.sum))

/-- Lower offset bound, with level-one terms bounded by `1` and all other
terms by `-ρ`. -/
lemma offsetSum_lower_sharp (ms : Multiset ℕ) (ell : ℕ → ℕ) (m rho : ℤ)
    (hone : ∀ p ∈ ms, ell p = 1 → 1 ≤ (p : ℤ) - (ell p : ℤ) * m)
    (hother : ∀ p ∈ ms, ell p ≠ 1 → -rho ≤ (p : ℤ) - (ell p : ℤ) * m)
    (hrho : 0 ≤ rho) :
    (((ms.map ell).count 1 : ℤ) -
        (((ms.card : ℤ) - ((ms.map ell).count 1 : ℤ)) * rho)) ≤
      (ms.map (fun p : ℕ => (p : ℤ) - (ell p : ℤ) * m)).sum := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      have ha1 : ell a = 1 → 1 ≤ (a : ℤ) - (ell a : ℤ) * m :=
        hone a (Multiset.mem_cons_self a s)
      have ha2 : ell a ≠ 1 → -rho ≤ (a : ℤ) - (ell a : ℤ) * m :=
        hother a (Multiset.mem_cons_self a s)
      have ih' := ih
        (fun p hp => hone p (Multiset.mem_cons_of_mem hp))
        (fun p hp => hother p (Multiset.mem_cons_of_mem hp))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      by_cases ha : ell a = 1
      · rw [ha, Multiset.count_cons_self]
        push_cast
        have haa := ha1 ha
        ring_nf at *
        nlinarith
      · rw [Multiset.count_cons_of_ne (Ne.symm ha)]
        have haa := ha2 ha
        push_cast
        ring_nf at *
        nlinarith

/-- Every left-primitive shifted offset is at most `r*`. -/
lemma offset_le_rstar {S : NS} {p : ℕ} (hp : p ∈ S.Pleft) :
    (p : ℤ) - (Paper28Section2.levelOf S p : ℤ) * (S.mult : ℤ) ≤
      (rstar S : ℤ) := by
  have hlev : S.inLevel (Paper28Section2.levelOf S p) p :=
    (Paper28Section2.inLevel_iff_levelOf S _ p).mpr rfl
  have hb := Paper9.inLevel_int_bounds hlev |>.2
  have hm := S.mult_pos
  have hrho := S.rho_lt_mult
  have hrstar : (rstar S : ℤ) = (S.mult : ℤ) - 1 - (S.rho : ℤ) := by
    unfold rstar
    rw [Nat.cast_sub (by omega : S.rho ≤ S.mult - 1),
      Nat.cast_sub (by omega : 1 ≤ S.mult)]
    simp
  rw [hrstar]
  nlinarith [hb]

/-- The offset attached to a representation with prescribed level multiset. -/
noncomputable def sharpOffset (S : NS) (lambda ms : Multiset ℕ) : ℤ :=
  (ms.sum : ℤ) - (lambda.sum : ℤ) * (S.mult : ℤ)

/-- The offset of a sharp fiber lies in `J'_{lambda,j}`. -/
lemma offset_mem_sharpInterval {S : NS} {j r : ℕ} {lambda ms : Multiset ℕ}
    (hm : ms ∈ sharpFiber S j r lambda) :
    sharpOffset S lambda ms ∈ sharpInterval S j lambda := by
  classical
  obtain ⟨⟨hcard, hsupp, hmap⟩, hlevel⟩ := mem_sharpFiber.mp hm
  let ell : ℕ → ℤ := fun p => (Paper28Section2.levelOf S p : ℤ)
  let U : ℤ := (ms.map (fun p : ℕ => (p : ℤ) - ell p * (S.mult : ℤ))).sum
  have hP : ∀ p ∈ ms, p ∈ S.Pleft := by
    intro p hp
    exact (Finset.mem_erase.mp (hsupp p hp)).2
  have hone : ∀ p ∈ ms, Paper28Section2.levelOf S p = 1 →
      1 ≤ (p : ℤ) - (Paper28Section2.levelOf S p : ℤ) * (S.mult : ℤ) := by
    intro p hp hplevel
    have hpm := (Finset.mem_erase.mp (hsupp p hp)).1
    have h := primitive_levelOne_offset (hP p hp) hpm hplevel
    simpa [offsetZ, hplevel] using h
  have hother : ∀ p ∈ ms, Paper28Section2.levelOf S p ≠ 1 →
      -(S.rho : ℤ) ≤ (p : ℤ) -
        (Paper28Section2.levelOf S p : ℤ) * (S.mult : ℤ) := by
    intro p hp _
    have hlev : S.inLevel (Paper28Section2.levelOf S p) p :=
      (Paper28Section2.inLevel_iff_levelOf S _ p).mpr rfl
    have hb := (Paper9.inLevel_int_bounds hlev).1
    linarith
  have hlower := offsetSum_lower_sharp ms
    (fun p => Paper28Section2.levelOf S p) (S.mult : ℤ) (S.rho : ℤ)
    hone hother (by positivity)
  have hupper_each : ∀ a ∈ ms.map (fun p : ℕ =>
      (p : ℤ) - ell p * (S.mult : ℤ)), a ≤ (rstar S : ℤ) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
    exact offset_le_rstar (hP p hp)
  have hupper := Paper9.multiset_sum_le_card_mul
    (ms.map (fun p : ℕ => (p : ℤ) - ell p * (S.mult : ℤ))) hupper_each
  rw [Multiset.card_map] at hupper
  have hshift := Paper9.sum_shift_decomp ms ell (S.mult : ℤ)
  have hcast := Paper9.sum_map_natCast ms
  have hU : U = sharpOffset S lambda ms := by
    dsimp only [U]
    rw [hshift, hcast, ← Paper9.cast_levelOf_sum S ms, hmap]
    rfl
  have hU' : U = (ms.sum : ℤ) - (lambda.sum : ℤ) * (S.mult : ℤ) := by
    rw [hU]
    rfl
  have hcount : (ms.map (fun p => Paper28Section2.levelOf S p)).count 1 =
      lambda.count 1 := by rw [hmap]
  have hl := Paper9.inLevel_int_bounds hlevel
  have hlambdaCard : lambda.card = ms.card := by
    rw [← hmap, Multiset.card_map]
  unfold sharpInterval
  dsimp only
  rw [← hcount, hlambdaCard]
  apply Finset.mem_inter.mpr
  constructor
  · apply Finset.mem_Ico.mpr
    constructor
    · change ((j : ℤ) - (lambda.sum : ℤ)) * (S.mult : ℤ) - (S.rho : ℤ) ≤
        sharpOffset S lambda ms
      rw [← hU]
      linarith [hU', hl.1]
    · change sharpOffset S lambda ms <
        ((j : ℤ) + 1 - (lambda.sum : ℤ)) * (S.mult : ℤ) - (S.rho : ℤ)
      rw [← hU]
      linarith [hU', hl.2]
  · apply Finset.mem_Ico.mpr
    constructor
    · change ((ms.map (fun p => Paper28Section2.levelOf S p)).count 1 : ℤ) -
        ((ms.card : ℤ) - ((ms.map (fun p =>
          Paper28Section2.levelOf S p)).count 1 : ℤ)) * (S.rho : ℤ) ≤
          sharpOffset S lambda ms
      rw [← hU]
      exact hlower
    · change sharpOffset S lambda ms < (ms.card : ℤ) * (rstar S : ℤ) + 1
      rw [← hU]
      exact lt_of_le_of_lt hupper (by linarith)

/-- A representation key.  The level sum and offset together recover the
represented natural number. -/
noncomputable def sharpKey (S : NS) (ms : Multiset ℕ) : ℕ × ℤ :=
  ((ms.map (fun p => Paper28Section2.levelOf S p)).sum,
    (ms.sum : ℤ) - ((ms.map (fun p => Paper28Section2.levelOf S p)).sum : ℤ) *
      (S.mult : ℤ))

lemma sharpKey_injective_sum {S : NS} {ms ns : Multiset ℕ}
    (h : sharpKey S ms = sharpKey S ns) : ms.sum = ns.sum := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only [sharpKey] at h1 h2
  have hz : (ms.sum : ℤ) = (ns.sum : ℤ) := by
    rw [h1] at h2
    linarith
  exact_mod_cast hz

/-- Candidate keys attached to all sharp level fibers. -/
noncomputable def sharpKeyCandidates (S : NS) (j : ℕ) : Finset (ℕ × ℤ) := by
  classical
  exact (Finset.Icc 2 j).biUnion (fun r =>
    (Paper9.levelWindow S j r).biUnion (fun lambda =>
      (sharpFiber S j r lambda).image (sharpKey S)))

lemma sharpKey_snd_mem_interval {S : NS} {j r : ℕ} {lambda : Multiset ℕ}
    {k : ℕ × ℤ} (hk : k ∈ (sharpFiber S j r lambda).image (sharpKey S)) :
    k.2 ∈ sharpInterval S j lambda := by
  classical
  obtain ⟨ms, hm, rfl⟩ := Finset.mem_image.mp hk
  have hmap := (mem_sharpFiber.mp hm).1.2.2
  simpa [sharpKey, sharpOffset, hmap] using offset_mem_sharpInterval hm

/-- For a fixed level multiset, second projection injects the sharp keys into
`J'_{lambda,j}`. -/
lemma card_sharpKey_image_le_interval (S : NS) (j r : ℕ) (lambda : Multiset ℕ) :
    ((sharpFiber S j r lambda).image (sharpKey S)).card ≤
      (sharpInterval S j lambda).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun k : ℕ × ℤ => k.2)
  · intro k hk
    exact sharpKey_snd_mem_interval (by simpa using hk)
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ (sharpFiber S j r lambda).image (sharpKey S) := by simpa using hk₁
    have hk₂' : k₂ ∈ (sharpFiber S j r lambda).image (sharpKey S) := by simpa using hk₂
    obtain ⟨ms₁, hm₁, rfl⟩ := Finset.mem_image.mp hk₁'
    obtain ⟨ms₂, hm₂, rfl⟩ := Finset.mem_image.mp hk₂'
    have hmap₁ := (mem_sharpFiber.mp hm₁).1.2.2
    have hmap₂ := (mem_sharpFiber.mp hm₂).1.2.2
    apply Prod.ext
    · dsimp only [sharpKey]
      rw [hmap₁, hmap₂]
    · exact heq

lemma card_sharpKey_image_le_capacity (S : NS) (hq : 2 ≤ S.q) (j r : ℕ)
    {lambda : Multiset ℕ} (hlambda : ∀ i ∈ lambda, i ∈ Finset.Icc 1 (S.q - 1)) :
    ((sharpFiber S j r lambda).image (sharpKey S)).card ≤
      paperCapacityWeight S lambda := by
  classical
  calc
    ((sharpFiber S j r lambda).image (sharpKey S)).card ≤
        (sharpFiber S j r lambda).card := Finset.card_image_le
    _ ≤ (Paper9.levelFiber (Paper9.leftPrimsNoM S) r
        (fun p => Paper28Section2.levelOf S p) lambda).card := by
      apply Finset.card_le_card
      exact Finset.filter_subset _ _
    _ ≤ Paper9.capacityWeight S lambda :=
      Paper9.card_levelFiber_le_capacityWeight S r hlambda
    _ = paperCapacityWeight S lambda := paperCapacityWeight_eq S hq lambda

lemma card_sharpKey_image_le_sharpWeight (S : NS) (hq : 2 ≤ S.q) (j r : ℕ)
    {lambda : Multiset ℕ} (hlambda : ∀ i ∈ lambda, i ∈ Finset.Icc 1 (S.q - 1)) :
    ((sharpFiber S j r lambda).image (sharpKey S)).card ≤
      sharpWeight S j lambda := by
  unfold sharpWeight
  exact le_min (card_sharpKey_image_le_capacity S hq j r hlambda)
    (card_sharpKey_image_le_interval S j r lambda)

/-- Sharpened capacity bound for the decomposable Apéry elements at one
level. -/
theorem decompAt_card_le_sharpCapacity (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    (Paper9.decompAt S j).card ≤ sharpCapacityBound S j := by
  classical
  let ell : ℕ → ℕ := fun p => Paper28Section2.levelOf S p
  let F : Finset (Multiset ℕ) := (Finset.Icc 2 j).biUnion (fun r =>
    (Paper9.levelWindow S j r).biUnion (fun lambda => sharpFiber S j r lambda))
  have hrep : ∀ x ∈ Paper9.decompAt S j, ∃ ms : Multiset ℕ,
      ms.sum = x ∧ ms ∈ F := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxnotprim⟩
    have hxap : x ∈ S.apery := (S.mem_Xlevel.mp hxX).1
    have hxS : x ∈ S := (S.mem_apery.mp hxap).1
    have hxpos : 0 < x := Paper9.Xlevel_pos_of_one_le (by omega) hxX
    have hxD : x ∈ Paper7.Dset S :=
      (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).mpr
        (fun hp => hxnotprim ((S.mem_primitives).mpr hp))
    obtain ⟨ms, hmP, hmcard, hmsum⟩ := Paper9.exists_left_primitive_multiset hxap hxD
    have hmPleft : ∀ p ∈ ms, p ∈ S.Pleft := fun p hp => (hmP p hp).1
    have hwin := Paper9.window_multiset (S := S) (j := j) hjq hxX hxD
      hmPleft hmcard hmsum
    have hlambda := Paper9.levelOf_map_mem_levelWindow hjq hxX hxD hmPleft hmcard hmsum
    have hmA : ∀ p ∈ ms, p ∈ Paper9.leftPrimsNoM S := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨(hmP p hp).2, (hmP p hp).1⟩
    refine ⟨ms, hmsum, ?_⟩
    dsimp only [F]
    rw [Finset.mem_biUnion]
    refine ⟨ms.card, Finset.mem_Icc.mpr ⟨hmcard, hwin.2.2⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨ms.map ell, hlambda, ?_⟩
    exact mem_sharpFiber.mpr ⟨⟨rfl, hmA, rfl⟩,
      by simpa only [hmsum] using (S.mem_Xlevel.mp hxX).2⟩
  let rep : ℕ → Multiset ℕ := fun x =>
    if hx : x ∈ Paper9.decompAt S j then Classical.choose (hrep x hx) else 0
  have hrep_spec (x : ℕ) (hx : x ∈ Paper9.decompAt S j) :
      (rep x).sum = x ∧ rep x ∈ F := by
    dsimp only [rep]
    rw [dif_pos hx]
    exact Classical.choose_spec (hrep x hx)
  let key : ℕ → ℕ × ℤ := fun x => sharpKey S (rep x)
  have hmaps : Set.MapsTo key (↑(Paper9.decompAt S j) : Set ℕ)
      (↑(sharpKeyCandidates S j) : Set (ℕ × ℤ)) := by
    intro x hx
    have hx' : x ∈ Paper9.decompAt S j := by simpa using hx
    have hF := (hrep_spec x hx').2
    dsimp only [F] at hF
    obtain ⟨r, hr, hrest⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨lambda, hlambda, hms⟩ := Finset.mem_biUnion.mp hrest
    apply Finset.mem_biUnion.mpr
    refine ⟨r, hr, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨lambda, hlambda, Finset.mem_image.mpr ⟨rep x, hms, rfl⟩⟩
  have hinj : (↑(Paper9.decompAt S j) : Set ℕ).InjOn key := by
    intro x hx y hy hxy
    have hx' : x ∈ Paper9.decompAt S j := by simpa using hx
    have hy' : y ∈ Paper9.decompAt S j := by simpa using hy
    have hs : (rep x).sum = (rep y).sum := sharpKey_injective_sum hxy
    rw [(hrep_spec x hx').1, (hrep_spec y hy').1] at hs
    exact hs
  calc
    (Paper9.decompAt S j).card ≤ (sharpKeyCandidates S j).card :=
      Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ ∑ r ∈ Finset.Icc 2 j,
        ((Paper9.levelWindow S j r).biUnion (fun lambda =>
          (sharpFiber S j r lambda).image (sharpKey S))).card := by
      unfold sharpKeyCandidates
      exact Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.Icc 2 j, ∑ lambda ∈ Paper9.levelWindow S j r,
        ((sharpFiber S j r lambda).image (sharpKey S)).card := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.card_biUnion_le
    _ ≤ sharpCapacityBound S j := by
      unfold sharpCapacityBound
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro lambda hlambda
      exact card_sharpKey_image_le_sharpWeight S hq j r
        (Paper9.mem_levelWindow.mp hlambda).2.1

/-- **Paper 15, `prop:sharpcap`.**  For `2 ≤ j ≤ q`, the decomposable count
`η_j` is bounded by the sum over level multisets of the minimum of the
symmetric-power capacity and the exact integer interval cardinality. -/
theorem prop_sharpcap (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    Paper9.eta S j ≤ sharpCapacityBound S j := by
  rw [Paper9.eta_eq_card_decomp S hj2 hjq]
  exact decompAt_card_le_sharpCapacity S hq hj2 hjq

/-- Interior-level form `α_j-p_j` of `prop:sharpcap`. -/
theorem prop_sharpcap_interior (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) :
    S.alpha j - S.p j ≤ sharpCapacityBound S j := by
  have h := prop_sharpcap S hq hj2 (by omega)
  unfold Paper9.eta at h
  rw [if_neg (by omega : j ≠ S.q)] at h
  exact h

/-- Top-level form `α_q` of `prop:sharpcap`. -/
theorem prop_sharpcap_top (S : NS) (hq : 2 ≤ S.q) :
    S.alpha S.q ≤ sharpCapacityBound S S.q := by
  have h := prop_sharpcap S hq (by omega) (le_refl S.q)
  unfold Paper9.eta at h
  rw [if_pos rfl] at h
  exact h

end SharpCap
end Paper15
end NumericalSemigroup
