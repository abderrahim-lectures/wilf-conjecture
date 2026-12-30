import Mathlib
import NumericalSemigroup.Basic
import NumericalSemigroup.Paper18Core
import NumericalSemigroup.Paper18Sumset
import NumericalSemigroup.Paper18Wrappers

/-!
# Paper 18: Kneser's stabilizer criterion

Kneser's theorem itself is not in Mathlib.  We isolate its classical
stabilizer form as the explicit proposition `KneserStabilizerLower m` and
derive Theorem `thm:kneser`, the divisor screen and the corollaries from it.
All other ingredients (`H ⊆ L_r`, divisors, order of `r*`, level-sumset
inclusions, ceiling estimates) are proved here.
-/

open scoped BigOperators Pointwise
open Finset

namespace NumericalSemigroup
namespace Paper18

noncomputable section

attribute [local instance] Classical.propDecidable

open Sumsets

/-! ## Stabilizer of a finite subset of `ZMod m` -/

/-- A subgroup of a finite additive group, viewed as a `Finset` of ambient
elements. -/
def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) : Finset G :=
  (Finset.univ : Finset H).image (fun h : H => h.1)

lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H : AddSubgroup G} {g : G} :
    g ∈ subgroupFinset H ↔ g ∈ H := by
  classical
  constructor
  · intro hg
    rcases Finset.mem_image.mp hg with ⟨h, -, rfl⟩
    exact h.2
  · intro hg
    exact Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩

lemma card_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) :
    (subgroupFinset H).card = Nat.card H := by
  classical
  unfold subgroupFinset
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  rw [Nat.card_eq_fintype_card]

/-- The stabilizer subgroup of a finite subset of an additive commutative group:
`g ∈ stab A` iff translation by `g` maps `A` into itself. -/
def stabSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    AddSubgroup G where
  carrier := {g | ∀ a ∈ A, a + g ∈ A}
  zero_mem' := by
    intro a ha
    simpa using ha
  add_mem' := by
    intro g h hg hh a ha
    have h1 : a + g ∈ A := hg a ha
    have h2 : (a + g) + h ∈ A := hh (a + g) h1
    simpa [add_assoc] using h2
  neg_mem' := by
    intro g hg a ha
    -- Translation by `g` is injective on `A`, hence maps `A` onto `A`.
    have hmap : A.image (fun x => x + g) ⊆ A := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hg x hx
    have hcard : (A.image (fun x => x + g)).card = A.card :=
      Finset.card_image_of_injective A (by
        intro x y hxy
        simpa using hxy)
    have heq : A.image (fun x => x + g) = A :=
      Finset.eq_of_subset_of_card_le hmap (by omega)
    have hamem : a ∈ A.image (fun x => x + g) := by rwa [heq]
    rcases Finset.mem_image.mp hamem with ⟨b, hb, hbg⟩
    have hba : a + -g = b := by
      have hbg' : b + g = a := hbg
      rw [← hbg']
      abel
    simpa [hba] using hb

lemma mem_stabSet {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {g : G} :
    g ∈ stabSet A ↔ ∀ a ∈ A, a + g ∈ A := Iff.rfl

lemma stabSet_add_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G}
    (h0 : (0 : G) ∈ A) : A + subgroupFinset (stabSet A) = A := by
  classical
  ext x
  constructor
  · rw [Finset.mem_add]
    rintro ⟨a, ha, h, hh, rfl⟩
    exact (mem_stabSet.mp (by simpa [subgroupFinset] using hh)) a ha
  · intro hx
    rw [Finset.mem_add]
    refine ⟨x, hx, 0, ?_, by simp⟩
    simp [subgroupFinset]


/-- The ceiling estimate for a finite set `X` and a finite subgroup `H`: the
`H`-saturation `X + H` is a disjoint union of `H`-cosets, so its size is
`|H|` times the number of cosets meeting `X`, at least
`|H| * ceil(|X| / |H|)`. -/
lemma card_add_subgroup_ge_mul_ceil {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (H : AddSubgroup G) :
    Nat.card H * ((X.card + Nat.card H - 1) / Nat.card H) ≤
      (X + subgroupFinset H).card := by
  classical
  set d := Nat.card H with hddef
  set HF := subgroupFinset H with hHFdef
  have hHFcard : HF.card = d := card_subgroupFinset H
  have hdpos : 0 < d := by
    rw [hddef, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨0⟩
  let coset : G → Finset G := fun x => ({x} : Finset G) + HF
  have hcosetcard : ∀ x, (coset x).card = d := by
    intro x
    dsimp [coset]
    have heq : ({x} : Finset G) + HF = HF.image (fun h => x + h) := by
      ext y
      simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨a, rfl, h, hh, rfl⟩
        exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨x, rfl, h, hh, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (add_right_injective x), hHFcard]
  let C : Finset (Finset G) := X.image coset
  let S := X + HF
  -- `X + H` is the union of the distinct cosets `coset x`, `x ∈ X`.
  have hSunion : S = C.biUnion id := by
    ext z
    constructor
    · intro hz
      rw [Finset.mem_add] at hz
      rcases hz with ⟨x, hx, h, hh, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨coset x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      exact Finset.mem_add.mpr
        ⟨x, Finset.mem_singleton_self x, h, hh, rfl⟩
    · intro hz
      rw [Finset.mem_biUnion] at hz
      rcases hz with ⟨c, hc, hzc⟩
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      dsimp [coset] at hzc
      rw [Finset.mem_add] at hzc
      rcases hzc with ⟨a, ha, h, hh, rfl⟩
      rw [Finset.mem_singleton] at ha
      subst a
      exact Finset.mem_add.mpr ⟨x, hx, h, hh, rfl⟩
  -- Distinct cosets are disjoint.
  have hpair : Set.PairwiseDisjoint (C : Set (Finset G)) id := by
    intro c hc c' hc' hne
    change Disjoint c c'
    rw [Finset.disjoint_left]
    intro z hzc hzc'
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hc' with ⟨y, hy, rfl⟩
    dsimp [coset] at hzc hzc'
    rw [Finset.mem_add] at hzc hzc'
    rcases hzc with ⟨a, ha, h, hh, hz1⟩
    rcases hzc' with ⟨b, hb, h', hh', hz2⟩
    rw [Finset.mem_singleton] at ha hb
    subst a; subst b
    have hhH : h ∈ H := (mem_subgroupFinset.mp hh)
    have hh'H : h' ∈ H := (mem_subgroupFinset.mp hh')
    have hz_eq : x + h = y + h' := by rw [hz1, hz2]
    have hyx : y - x = h + -h' := by
      have hy_eq : y = x + h + -h' := by
        calc y = (y + h') + -h' := by abel
          _ = (x + h) + -h' := by rw [← hz_eq]
      rw [hy_eq]
      abel
    have hyxH : y - x ∈ H := by
      rw [hyx]
      exact H.add_mem hhH (H.neg_mem hh'H)
    have hsub1 : coset y ⊆ coset x := by
      intro w hw
      dsimp [coset] at hw ⊢
      rw [Finset.mem_add] at hw ⊢
      rcases hw with ⟨b, hb, k, hk, rfl⟩
      rw [Finset.mem_singleton] at hb
      subst b
      have hkH : k ∈ H := mem_subgroupFinset.mp hk
      refine ⟨x, Finset.mem_singleton_self x, (y - x) + k, ?_, ?_⟩
      · exact mem_subgroupFinset.mpr (H.add_mem hyxH hkH)
      · abel
    have hsub2 : coset x ⊆ coset y := by
      have hyxH' : x - y ∈ H := by
        have : x - y = -(y - x) := by abel
        rw [this]
        exact H.neg_mem hyxH
      intro w hw
      dsimp [coset] at hw ⊢
      rw [Finset.mem_add] at hw ⊢
      rcases hw with ⟨a, ha, k, hk, rfl⟩
      rw [Finset.mem_singleton] at ha
      subst a
      have hkH : k ∈ H := mem_subgroupFinset.mp hk
      refine ⟨y, Finset.mem_singleton_self y, (x - y) + k, ?_, ?_⟩
      · exact mem_subgroupFinset.mpr (H.add_mem hyxH' hkH)
      · abel
    exact hne (le_antisymm hsub2 hsub1)
  -- cardinal of the disjoint union
  have hScard : S.card = C.card * d := by
    rw [hSunion, Finset.card_biUnion (by
      intro c hc c' hc' hne
      exact hpair hc hc' hne)]
    calc (∑ c ∈ C, c.card) = ∑ c ∈ C, d := by
          apply Finset.sum_congr rfl
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨x, -, rfl⟩
          exact hcosetcard x
      _ = C.card * d := by rw [Finset.sum_const, smul_eq_mul]
  -- every coset contains at most `d` elements of `X`
  have hfiber : ∀ c ∈ C, {a ∈ X | coset a = c}.card ≤ d := by
    intro c hc
    have hsub : {a ∈ X | coset a = c} ⊆ c := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [← ha.2]
      dsimp [coset]
      refine Finset.mem_add.mpr ⟨a, Finset.mem_singleton_self a, 0, ?_, by simp⟩
      exact mem_subgroupFinset.mpr H.zero_mem
    have hcardc : c.card = d := by
      rcases Finset.mem_image.mp hc with ⟨x, -, rfl⟩
      exact hcosetcard x
    calc {a ∈ X | coset a = c}.card ≤ c.card := Finset.card_le_card hsub
      _ = d := hcardc
  have hXle : X.card ≤ C.card * d := by
    calc X.card = ∑ c ∈ C, {a ∈ X | coset a = c}.card :=
          Finset.card_eq_sum_card_fiberwise (by
            intro x hx
            exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      _ ≤ ∑ c ∈ C, d := Finset.sum_le_sum hfiber
      _ = C.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hdvd : d * ((X.card + d - 1) / d) ≤ d * C.card := by
    apply Nat.mul_le_mul_left
    rw [Nat.div_le_iff_le_mul_add_pred hdpos]
    have hcomm : X.card ≤ d * C.card := by simpa [Nat.mul_comm] using hXle
    omega
  calc d * ((X.card + d - 1) / d) ≤ d * C.card := hdvd
    _ = C.card * d := by rw [Nat.mul_comm]
    _ = S.card := hScard.symm
    _ = (X + subgroupFinset H).card := rfl


/-! ## Iterated sumsets and the recalled Kneser stabilizer inequality -/

/-- The sumset of a finite family of `k` subsets of `ZMod m`, with the empty
sum equal to `{0}`. -/
def sumFin (m : ℕ) : (k : ℕ) → (Fin k → Finset (ZMod m)) → Finset (ZMod m)
  | 0, _ => {0}
  | k + 1, A => A 0 + sumFin m k (fun i => A i.succ)

lemma zero_mem_sumFin (m : ℕ) {k : ℕ} {A : Fin k → Finset (ZMod m)}
    (h0 : ∀ t, (0 : ZMod m) ∈ A t) : (0 : ZMod m) ∈ sumFin m k A := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
      rw [sumFin]
      exact Finset.mem_add.mpr
        ⟨0, h0 0, 0, ih (fun i => h0 i.succ), by simp⟩

lemma sumFin_one (m : ℕ) (A : Fin 1 → Finset (ZMod m)) :
    sumFin m 1 A = A 0 := by
  ext x
  simp only [sumFin, Finset.mem_add, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, z, hz, rfl⟩
    subst z
    simpa using ha
  · intro hx
    exact ⟨x, hx, 0, by simp, by simp⟩

/-- The classical Kneser stabilizer inequality for a finite family of sets in
`ZMod m`, isolated as an explicit source hypothesis. -/
def KneserStabilizerLower (m : ℕ) [NeZero m] : Prop :=
  ∀ (k : ℕ) (A : Fin k → Finset (ZMod m)), 1 ≤ k →
    (∀ t, (A t).Nonempty) →
      let S := sumFin m k A
      let H := stabSet S
      (∑ t : Fin k, (A t + subgroupFinset H).card) ≤
        Nat.card H * (k - 1) + S.card

/-! ## Residues in a subgroup and divisibility by its index -/

/-- The residue representatives `[0,m)` lying in a subgroup `H ≤ ZMod m`. -/
def subgroupResidues (m : ℕ) (H : AddSubgroup (ZMod m)) : Finset ℕ :=
  (Finset.range m).filter (fun i => (i : ZMod m) ∈ H)

lemma mem_subgroupResidues {m : ℕ} {H : AddSubgroup (ZMod m)} {i : ℕ} :
    i ∈ subgroupResidues m H ↔ i < m ∧ (i : ZMod m) ∈ H := by
  simp [subgroupResidues]

lemma card_subgroupResidues (m : ℕ) [NeZero m] (H : AddSubgroup (ZMod m)) :
    (subgroupResidues m H).card = Nat.card H := by
  classical
  have hcardH : (Finset.univ : Finset H).card = Nat.card H := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← hcardH]
  symm
  refine Finset.card_bij (s := (Finset.univ : Finset H))
    (t := subgroupResidues m H) (fun x _ => x.1.val) ?_ ?_ ?_
  · intro x _
    rw [mem_subgroupResidues]
    exact ⟨ZMod.val_lt x.1, by simpa [ZMod.natCast_zmod_val] using x.2⟩
  · intro x _ y _ hxy
    apply Subtype.ext
    apply ZMod.val_injective m
    exact hxy
  · intro i hi
    rw [mem_subgroupResidues] at hi
    refine ⟨⟨(i : ZMod m), hi.2⟩, Finset.mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt hi.1

/-- If `|H| = d` and `m = d*q`, every element of `H` has residue divisible
by `q`. -/
lemma subgroup_val_dvd_of_card (m : ℕ) [NeZero m] (H : AddSubgroup (ZMod m))
    {d q : ℕ} (hd : Nat.card H = d) (hqm : m = d * q) :
    ∀ x : ZMod m, x ∈ H → q ∣ x.val := by
  classical
  intro x hx
  have hdpos : 0 < d := by
    rw [← hd]
    exact Nat.card_pos
  have horder : addOrderOf (⟨x, hx⟩ : H) ∣ d := by
    have h := addOrderOf_dvd_natCard (⟨x, hx⟩ : H)
    rwa [hd] at h
  have hns : d • (⟨x, hx⟩ : H) = 0 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mp horder
  have hns_amb : d • x = 0 := by
    have h := congrArg Subtype.val hns
    simpa using h
  have hzero : ((d * x.val : ℕ) : ZMod m) = 0 := by
    have h1 : (d : ZMod m) * x = 0 := by
      simpa [nsmul_eq_mul] using hns_amb
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    simpa [Nat.cast_mul, mul_assoc] using h1
  have hmem : m ∣ d * x.val :=
    (ZMod.natCast_eq_zero_iff (d * x.val) m).mp hzero
  have hmem2 : d * q ∣ d * x.val := by
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    calc d * x.val = m * c := hc
      _ = (d * q) * c := by rw [hqm]
  exact Nat.dvd_of_mul_dvd_mul_left hdpos hmem2


/-! ## Iterated level inclusion -/

lemma castResidues_mono (m : ℕ) {X Y : Finset ℕ} (h : X ⊆ Y) :
    castResidues m X ⊆ castResidues m Y := by
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  exact Finset.mem_image.mpr ⟨x, h hx, rfl⟩

lemma zero_mem_castResidues_Lcum (S : NS) (r : ℕ) :
    (0 : ZMod S.mult) ∈ castResidues S.mult (Lcum S r) := by
  refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
  rw [mem_Lcum]
  exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩

/-- Iterating `lem:sumset`: the sum of `k` sets `L_{a_t}` is contained in
`L_{∑ a_t + k - 1}`. -/
lemma sumFin_level_subset (S : NS) :
    ∀ (k : ℕ) (a : Fin k → ℕ), 1 ≤ k → (∀ t, 1 ≤ a t) →
      (∑ t : Fin k, a t) + k - 1 ≤ S.q - 1 →
      sumFin S.mult k (fun t => castResidues S.mult (Lcum S (a t))) ⊆
        castResidues S.mult (Lcum S ((∑ t : Fin k, a t) + k - 1))
  | 0, _, hk, _, _ => by omega
  | 1, a, _, _, _ => by
      rw [sumFin_one]
      have hr : (∑ t : Fin 1, a t) + 1 - 1 = a 0 := by
        rw [Fin.sum_univ_one]
        omega
      rw [hr]
  | k + 2, a, _, ha, hsum => by
      let atTail : Fin (k + 1) → ℕ := fun i => a i.succ
      have hsum_split : (∑ t : Fin (k + 2), a t) =
          a 0 + ∑ t : Fin (k + 1), atTail t := by
        change (∑ t : Fin ((k + 1) + 1), a t) = _
        rw [Fin.sum_univ_succ]
      have htail_bound : (∑ t : Fin (k + 1), atTail t) + (k + 1) - 1 ≤ S.q - 1 := by
        have ha0 : 1 ≤ a 0 := ha 0
        omega
      have htail := sumFin_level_subset S (k + 1) atTail (by omega)
        (fun t => ha t.succ) htail_bound
      -- abbreviations for the relevant level indices
      let tailSum := ∑ t : Fin (k + 1), atTail t
      let rtail := tailSum + (k + 1) - 1
      let rtotal := (∑ t : Fin (k + 2), a t) + (k + 2) - 1
      have hrtotal_eq : a 0 + rtail + 1 = rtotal := by
        dsimp [rtail, rtotal]
        omega
      have hcarry := carrykunz_Lcum_subset S (a 0) rtail (by omega)
      -- assemble the inclusions
      rw [show sumFin S.mult (k + 2) (fun t => castResidues S.mult (Lcum S (a t)))
          = castResidues S.mult (Lcum S (a 0)) +
              sumFin S.mult (k + 1) (fun i => castResidues S.mult (Lcum S (atTail i))) from rfl]
      calc castResidues S.mult (Lcum S (a 0)) +
            sumFin S.mult (k + 1) (fun i => castResidues S.mult (Lcum S (atTail i)))
          ⊆ castResidues S.mult (Lcum S (a 0)) +
              castResidues S.mult (Lcum S rtail) :=
            Finset.add_subset_add_left htail
        _ = castResidues S.mult (sumsetMod S.mult (Lcum S (a 0)) (Lcum S rtail)) := by
            rw [castResidues_add]
        _ ⊆ castResidues S.mult (Lcum S (a 0 + rtail + 1)) :=
            castResidues_mono S.mult hcarry
        _ = castResidues S.mult (Lcum S rtotal) := by rw [hrtotal_eq]


/-- Cardinality of the multiples of `q` in `[0,d*q)`: exactly `d`. -/
lemma card_multiples_range_mul {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    ((Finset.range (d * q)).filter (fun i => q ∣ i)).card = d := by
  classical
  have himg : (Finset.range (d * q)).filter (fun i => q ∣ i) =
      (Finset.range d).image (fun t => t * q) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi_lt, hqi⟩
      have hdivle : i / q * q ≤ i := Nat.div_mul_le_self i q
      have hltq : i / q < d := by
        by_contra hge
        have hdleq : d ≤ i / q := Nat.le_of_not_gt hge
        have : d * q ≤ (i / q) * q := Nat.mul_le_mul_right q hdleq
        omega
      refine ⟨i / q, hltq, ?_⟩
      exact Nat.div_mul_cancel hqi
    · rintro ⟨t, ht, rfl⟩
      constructor
      · exact Nat.mul_lt_mul_of_pos_right ht hq
      · exact ⟨t, by ring⟩
  rw [himg, Finset.card_image_of_injective _ (by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hq hab), Finset.card_range]

/-- **Theorem `thm:kneser`** (stabilizer form).  Conditional only on the
classical Kneser stabilizer inequality `KneserStabilizerLower`; all
semigroup-level and divisor conclusions are proved here. -/
theorem thm_kneser (S : NS) [NeZero S.mult] (hq4 : 4 ≤ S.q)
    (hK : KneserStabilizerLower S.mult)
    (k : ℕ) (hk : 1 ≤ k) (a : Fin k → ℕ) (ha : ∀ t, 1 ≤ a t)
    (hr : (∑ t : Fin k, a t) + k - 1 ≤ S.q - 1) :
    let r := (∑ t : Fin k, a t) + k - 1
    let Afun : Fin k → Finset (ZMod S.mult) :=
      fun t => castResidues S.mult (Lcum S (a t))
    let A := sumFin S.mult k Afun
    let H := stabSet A
    let d := Nat.card H
    d ∣ S.mult ∧ d < S.mult ∧
      ¬ (S.mult / d) ∣ rstar S ∧
      (H : Set (ZMod S.mult)) ⊆ ↑(castResidues S.mult (Lcum S r)) ∧
      A.card ≤ (Lcum S r).card ∧
      (∑ t : Fin k, (Afun t + subgroupFinset H).card) ≤ A.card + (k - 1) * d ∧
      d * ((∑ t : Fin k, ((Lcum S (a t)).card + d - 1) / d) - (k - 1)) ≤
        (Lcum S r).card := by
  classical
  intro r Afun A H d
  -- Notation and basic positivity
  have hm2 : 2 ≤ S.mult := S.mult_ge_two
  have hqpos : 0 < S.q := S.q_pos
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.card_pos
  -- Each `Afun t` contains `0` and is nonempty
  have h0Afun : ∀ t : Fin k, (0 : ZMod S.mult) ∈ Afun t := by
    intro t
    exact zero_mem_castResidues_Lcum S (a t)
  have hneAfun : ∀ t : Fin k, (Afun t).Nonempty := by
    intro t
    exact ⟨0, h0Afun t⟩
  have h0A : (0 : ZMod S.mult) ∈ A := by
    dsimp [A]
    exact zero_mem_sumFin S.mult h0Afun
  -- The iterated sumset lies in `L_r`
  have hAsub : A ⊆ castResidues S.mult (Lcum S r) := by
    dsimp [A, Afun]
    exact sumFin_level_subset S k a hk ha hr
  have hHsubA : (H : Set (ZMod S.mult)) ⊆ (A : Set (ZMod S.mult)) := by
    intro h hh
    have hmem : (0 : ZMod S.mult) + h ∈ A :=
      (mem_stabSet.mp hh) 0 h0A
    simpa using hmem
  have hHsubC : (H : Set (ZMod S.mult)) ⊆ ↑(castResidues S.mult (Lcum S r)) := by
    intro h hh
    exact hAsub (hHsubA hh)
  -- Residue representatives
  have hResSub : subgroupResidues S.mult H ⊆ Lcum S r := by
    intro i hi
    rw [mem_subgroupResidues] at hi
    have hmemH : (i : ZMod S.mult) ∈ H := hi.2
    have hmemC : (i : ZMod S.mult) ∈ castResidues S.mult (Lcum S r) := hHsubC hmemH
    rw [castResidues] at hmemC
    rcases Finset.mem_image.mp hmemC with ⟨u, hu, heq⟩
    have hum : u < S.mult := ((mem_Lcum S r u).mp hu).1
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hum, ZMod.val_natCast_of_lt hi.1] at hv
    rw [← hv]
    exact hu
  have hcardRes : (subgroupResidues S.mult H).card = d := by
    dsimp [d]
    exact card_subgroupResidues S.mult H
  have hd_le : d ≤ (Lcum S r).card := by
    rw [← hcardRes]
    exact Finset.card_le_card hResSub
  have hr_lt_q : r < S.q := by omega
  have hd_lt_m : d < S.mult :=
    lt_of_le_of_lt hd_le (Lcum_card_lt_mult S hr_lt_q)
  -- Lagrange: `d ∣ m`
  have hdvd : d ∣ S.mult := by
    have h := AddSubgroup.card_addSubgroup_dvd_card H
    simpa [d, Nat.card_zmod] using h
  -- `(m/d)` does not divide `r*`
  have hnotdiv : ¬ (S.mult / d) ∣ rstar S := by
    intro hqdiv
    set qidx := S.mult / d with hqidxdef
    have hqm : S.mult = d * qidx := by
      dsimp [qidx]
      exact (Nat.mul_div_cancel' hdvd).symm
    have hqpos' : 0 < qidx := by
      rw [hqidxdef]
      exact Nat.div_pos (by omega) hdpos
    -- Every residue of `H` is divisible by `qidx`.
    have hvaldiv : ∀ x : ZMod S.mult, x ∈ H → qidx ∣ x.val :=
      subgroup_val_dvd_of_card S.mult H (d := d) rfl hqm
    have hResSubMult : subgroupResidues S.mult H ⊆
        (Finset.range S.mult).filter (fun i => qidx ∣ i) := by
      intro i hi
      rw [mem_subgroupResidues] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hi.1, ?_⟩
      have h := hvaldiv (i : ZMod S.mult) hi.2
      rwa [ZMod.val_natCast_of_lt hi.1] at h
    have hMultiCard : ((Finset.range S.mult).filter (fun i => qidx ∣ i)).card = d := by
      rw [hqm]
      exact card_multiples_range_mul hdpos hqpos'
    have hResEq : subgroupResidues S.mult H =
        (Finset.range S.mult).filter (fun i => qidx ∣ i) := by
      apply Finset.eq_of_subset_of_card_le hResSubMult
      omega
    have hrstar_mem_mult : rstar S ∈
        (Finset.range S.mult).filter (fun i => qidx ∣ i) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨rstar_lt_mult S, hqdiv⟩
    have hrstar_Hres : rstar S ∈ subgroupResidues S.mult H := by
      rw [hResEq]
      exact hrstar_mem_mult
    have hrstar_Lcum : rstar S ∈ Lcum S r := hResSub hrstar_Hres
    have hℓ := ell_rstar S
    have hlt := ((mem_Lcum S r (rstar S)).mp hrstar_Lcum).2
    omega
  -- Kneser's inequality and the ceiling estimate
  have hKineq := hK k Afun hk hneAfun
  change (∑ t : Fin k, (Afun t + subgroupFinset (stabSet A)).card) ≤
      Nat.card (stabSet A) * (k - 1) + A.card at hKineq
  -- `|Afun t| = |L_{a_t}|`
  have hAfunCard : ∀ t : Fin k, (Afun t).card = (Lcum S (a t)).card := by
    intro t
    dsimp [Afun]
    apply card_castResidues
    intro x hx
    exact ((mem_Lcum S (a t) x).mp hx).1
  -- Each saturation is at least `d` times the ceiling
  have hceil (t : Fin k) :
      d * (((Lcum S (a t)).card + d - 1) / d) ≤
        (Afun t + subgroupFinset H).card := by
    have h := card_add_subgroup_ge_mul_ceil (Afun t) H
    dsimp [d, H] at h ⊢
    rw [hAfunCard t] at h
    exact h
  have hsumceil :
      d * (∑ t : Fin k, (((Lcum S (a t)).card + d - 1) / d)) ≤
        ∑ t : Fin k, (Afun t + subgroupFinset H).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => hceil t)
  -- Each ceiling is at least one, so the subtraction by `k-1` is safe.
  have hceilOne : ∀ t : Fin k,
      1 ≤ (((Lcum S (a t)).card + d - 1) / d) := by
    intro t
    rw [Nat.le_div_iff_mul_le hdpos]
    have hpos : 0 < (Lcum S (a t)).card :=
      Finset.card_pos.mpr ⟨0, by
        rw [mem_Lcum]
        exact ⟨S.mult_pos, by rw [ell_zero]; omega⟩⟩
    omega
  have hsumge : k ≤ ∑ t : Fin k, (((Lcum S (a t)).card + d - 1) / d) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun t _ => hceilOne t)
    simpa using h
  let ceilSum := ∑ t : Fin k, (((Lcum S (a t)).card + d - 1) / d)
  have hkminus_le : k - 1 ≤ ceilSum := by omega
  have hKineq' : (∑ t : Fin k, (Afun t + subgroupFinset H).card) ≤
      A.card + (k - 1) * d := by
    calc (∑ t : Fin k, (Afun t + subgroupFinset H).card)
        ≤ Nat.card (stabSet A) * (k - 1) + A.card := hKineq
      _ = (k - 1) * d + A.card := by
          rw [Nat.mul_comm (Nat.card (stabSet A)) (k - 1)]
      _ = A.card + (k - 1) * d := by rw [Nat.add_comm]
  have hdSum_le : d * ceilSum ≤ A.card + d * (k - 1) := by
    calc d * ceilSum
        ≤ ∑ t : Fin k, (Afun t + subgroupFinset H).card := hsumceil
      _ ≤ A.card + (k - 1) * d := hKineq'
      _ = A.card + d * (k - 1) := by rw [Nat.mul_comm (k - 1) d]
  have hfinal : d * (ceilSum - (k - 1)) ≤ A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_le_iff_le_add]
    exact hdSum_le
  have hfinalL : d * (ceilSum - (k - 1)) ≤ (Lcum S r).card :=
    le_trans hfinal (by
      have hAcard : A.card ≤ (Lcum S r).card := by
        have h := Finset.card_le_card hAsub
        rw [card_castResidues (by
          intro x hx
          exact ((mem_Lcum S r x).mp hx).1)] at h
        exact h
      exact hAcard)
  refine ⟨hdvd, hd_lt_m, hnotdiv, hHsubC, ?_, ?_, ?_⟩
  · have hAcard : A.card ≤ (Lcum S r).card := by
      have h := Finset.card_le_card hAsub
      rwa [card_castResidues (by
        intro x hx
        exact ((mem_Lcum S r x).mp hx).1)] at h
    exact hAcard
  · exact hKineq'
  · exact hfinalL

end

end Paper18
end NumericalSemigroup
