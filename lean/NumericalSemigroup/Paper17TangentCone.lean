import NumericalSemigroup.Paper16TwoGen
import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.BoundedWilf
import NumericalSemigroup.Paper30KunzBridge

/-!
# Paper 17: tangent cones (`thm:cmcriterion`--`prop:typeboundrefuted`)

This module uses a basis-level model of the associated graded ring. In degree
`r`, basis indices are semigroup elements of maximal factorization length `r`.
Multiplication by the initial form of the multiplicity is the truncated basis
shift. Regularity is injectivity of this linear map, not the order identity.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper17Tangent

noncomputable section

/-- Bounded, kernel-computable form of the primitive-element test. -/
def m4PrimitiveTable (S : NS) (w : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ w (x % S.mult) ≤ x ∧
    ∀ y ∈ Finset.Ico 1 x, ¬ (w (y % S.mult) ≤ y ∧ w ((x - y) % S.mult) ≤ x - y)

/-- A fully computational Boolean version of the bounded primitive test. -/
def m4PrimitiveBool (S : NS) (w : ℕ → ℕ) (x : ℕ) : Bool :=
  decide (0 < x) && decide (w (x % S.mult) ≤ x) &&
    (List.range x).all (fun y =>
      if 0 < y then
        !(decide (w (y % S.mult) ≤ y) && decide (w ((x - y) % S.mult) ≤ x - y))
      else true)

/-- The Boolean primitive checker agrees with its mathematical predicate. -/
lemma m4PrimitiveTable_iff_bool (S : NS) (w : ℕ → ℕ) (x : ℕ) :
    m4PrimitiveTable S w x ↔ m4PrimitiveBool S w x = true := by
  constructor
  · rintro ⟨hxpos, hxmem, hno⟩
    simp only [m4PrimitiveBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hxpos, hxmem⟩, ?_⟩
    intro y hy
    have hyx : y < x := List.mem_range.mp hy
    by_cases hy0 : 0 < y
    · rw [if_pos hy0]
      have hn := hno y (Finset.mem_Ico.mpr ⟨hy0, hyx⟩)
      have hn' : ¬ (w (y % S.mult) ≤ y ∧ w ((x - y) % S.mult) ≤ x - y) := hn
      have hfalse : decide (w (y % S.mult) ≤ y) = false ∨
          decide (w ((x - y) % S.mult) ≤ x - y) = false := by
        by_cases hA : decide (w (y % S.mult) ≤ y) = true
        · right
          apply Bool.eq_false_iff.mpr
          intro hB
          exact hn' ⟨of_decide_eq_true hA, of_decide_eq_true hB⟩
        · left
          simpa using hA
      rcases hfalse with hA | hB
      · simp [hA]
      · simp [hB]
    · rw [if_neg hy0]
  · intro hb
    simp only [m4PrimitiveBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    rcases hb with ⟨⟨hxpos, hxmem⟩, hall⟩
    refine ⟨hxpos, hxmem, ?_⟩
    intro y hy
    have hy' := Finset.mem_Ico.mp hy
    have hb' := hall y (List.mem_range.mpr hy'.2)
    have hypos : 0 < y := by omega
    rw [if_pos hypos] at hb'
    intro hAB
    have hA : decide (w (y % S.mult) ≤ y) = true := by simpa using hAB.1
    have hB : decide (w ((x - y) % S.mult) ≤ x - y) = true := by simpa using hAB.2
    rw [hA, hB] at hb'
    simp at hb'

/-- The bounded primitive test is decidable without classical choice. -/
instance m4PrimitiveTableDecidable (S : NS) (w : ℕ → ℕ) :
    DecidablePred (m4PrimitiveTable S w) := by
  intro x
  unfold m4PrimitiveTable
  infer_instance

/-- `m4Factorizes S s l` says that `l` is a primitive factorization of `s`. -/
def m4Factorizes (S : NS) (s : ℕ) (l : List ℕ) : Prop :=
  (∀ a ∈ l, S.IsPrimitive a) ∧ l.sum = s

/-- Positive summands bound a list's length by its sum. -/
lemma m4length_le_sum_pos (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : 0 < a := hl a (by simp)
      have ht : ∀ b ∈ t, 0 < b := fun b hb => hl b (by simp [hb])
      have ih' := ih ht
      simp only [List.length_cons, List.sum_cons]
      omega

/-- A sum of primitive elements belongs to the semigroup. -/
lemma m4sum_mem (S : NS) {l : List ℕ}
    (h : ∀ a ∈ l, S.IsPrimitive a) : l.sum ∈ S := by
  induction l with
  | nil => simpa using S.zero_mem
  | cons a t ih =>
      rw [List.sum_cons]
      exact S.add_mem (h a (by simp)).1 (ih (fun b hb => h b (by simp [hb])))

/-- Primitive factorizations have length at most their sum. -/
lemma m4length_le_of_factorizes (S : NS) {s : ℕ} {l : List ℕ}
    (hl : m4Factorizes S s l) : l.length ≤ s := by
  rw [← hl.2]
  exact m4length_le_sum_pos l (fun a ha => (hl.1 a ha).2.1)

/-- The bounded finite set of possible factorization lengths. -/
noncomputable def m4factorLengths (S : NS) (s : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (s + 1)).filter (fun r =>
    ∃ l : List ℕ, l.length = r ∧ m4Factorizes S s l)

/-- Membership in `m4factorLengths` is the existential factorization predicate. -/
lemma m4mem_factorLengths {S : NS} {s r : ℕ} :
    r ∈ m4factorLengths S s ↔
      ∃ l : List ℕ, l.length = r ∧ m4Factorizes S s l := by
  classical
  unfold m4factorLengths
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact h.2
  · rintro ⟨l, hl, hf⟩
    have hle := m4length_le_of_factorizes S hf
    exact ⟨by omega, ⟨l, hl, hf⟩⟩

/-- Maximal primitive factorization length; outside `S` this is zero. -/
noncomputable def m4ord (S : NS) (s : ℕ) : ℕ :=
  if h : (m4factorLengths S s).Nonempty then (m4factorLengths S s).max' h else 0

/-- Every factorization length is bounded by the order. -/
lemma m4length_le_ord (S : NS) {s : ℕ} {l : List ℕ}
    (hl : m4Factorizes S s l) : l.length ≤ m4ord S s := by
  have hmem : l.length ∈ m4factorLengths S s :=
    m4mem_factorLengths.mpr ⟨l, rfl, hl⟩
  have hne : (m4factorLengths S s).Nonempty := ⟨l.length, hmem⟩
  have hval : m4ord S s = (m4factorLengths S s).max' hne := by
    unfold m4ord
    simp [hne]
  rw [hval]
  exact Finset.le_max' _ _ hmem

/-- Every semigroup element has a primitive factorization. -/
lemma m4exists_factorization (S : NS) {s : ℕ} (hs : s ∈ S) :
    ∃ l : List ℕ, m4Factorizes S s l := by
  rcases Paper16.exists_primitive_sum S hs with ⟨l, hl, hsum⟩
  exact ⟨l, fun a ha => (S.mem_primitives).mp (hl a ha), hsum⟩

/-- A positive order is attained by a factorization. -/
lemma m4ord_pos_exists (S : NS) {s : ℕ} (hpos : 0 < m4ord S s) :
    ∃ l : List ℕ, l.length = m4ord S s ∧ m4Factorizes S s l := by
  by_cases hne : (m4factorLengths S s).Nonempty
  · have hval : m4ord S s = (m4factorLengths S s).max' hne := by
      unfold m4ord
      simp [hne]
    rw [hval] at hpos ⊢
    have hmem := Finset.max'_mem (m4factorLengths S s) hne
    exact m4mem_factorLengths.mp hmem
  · have hval : m4ord S s = 0 := by unfold m4ord; simp [hne]
    omega

/-- A maximal factorization exists for every semigroup element. -/
lemma m4ord_spec (S : NS) {s : ℕ} (hs : s ∈ S) :
    ∃ l : List ℕ, l.length = m4ord S s ∧ m4Factorizes S s l := by
  by_cases hs0 : s = 0
  · subst s
    have hf : m4Factorizes S 0 [] := ⟨by simp, by simp⟩
    have hz : m4ord S 0 = 0 := by
      by_contra hne
      rcases m4ord_pos_exists S (Nat.pos_of_ne_zero hne) with ⟨l, hl, hf'⟩
      have hlen := m4length_le_of_factorizes S hf'
      omega
    exact ⟨[], by simp [hz], hf⟩
  · rcases m4exists_factorization S hs with ⟨l, hf⟩
    have hlpos : 0 < l.length := by
      cases l with
      | nil => simp [m4Factorizes] at hf; omega
      | cons a t => simp
    have hordpos : 0 < m4ord S s := lt_of_lt_of_le hlpos (m4length_le_ord S hf)
    exact m4ord_pos_exists S hordpos

/-- The order of zero is zero. -/
lemma m4ord_zero (S : NS) : m4ord S 0 = 0 := by
  have hf : m4Factorizes S 0 [] := ⟨by simp, by simp⟩
  have hle := m4length_le_ord S hf
  by_contra hne
  have hpos : 0 < m4ord S 0 := Nat.pos_of_ne_zero hne
  rcases m4ord_pos_exists S hpos with ⟨l, hl, hf'⟩
  have hlen := m4length_le_of_factorizes S hf'
  omega

/-- An element outside the semigroup has no positive-length factorization. -/
lemma m4ord_eq_zero_of_not_mem (S : NS) {s : ℕ} (hs : s ∉ S) :
    m4ord S s = 0 := by
  by_contra hne
  rcases m4ord_pos_exists S (Nat.pos_of_ne_zero hne) with ⟨l, -, hf⟩
  exact hs (hf.2 ▸ m4sum_mem S hf.1)

/-- A positive semigroup element has positive order. -/
lemma m4ord_pos (S : NS) {s : ℕ} (hs : s ∈ S) (hpos : 0 < s) :
    0 < m4ord S s := by
  rcases m4ord_spec S hs with ⟨l, hl, hf⟩
  by_contra hnot
  have hz : m4ord S s = 0 := by omega
  rw [hz] at hl
  have hnil : l = [] := List.length_eq_zero_iff.mp hl
  subst l
  simp [m4Factorizes] at hf
  omega

/-- The multiplicity is primitive. -/
lemma m4mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hyp hzp hsum
  have hyge := S.mult_le hy hyp
  have hzge := S.mult_le hz hzp
  omega

/-- Appending the multiplicity raises the maximal factorization length by at least one. -/
lemma m4ord_add_mult_ge (S : NS) {s : ℕ} (hs : s ∈ S) :
    m4ord S s + 1 ≤ m4ord S (s + S.mult) := by
  rcases m4ord_spec S hs with ⟨l, hl, hf⟩
  have hf' : m4Factorizes S (s + S.mult) (l ++ [S.mult]) := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hf.1 a ha
      · exact m4mult_isPrimitive S
    · simp [List.sum_append, hf.2]
  have h := m4length_le_ord S hf'
  simpa [hl] using h

/-- Orders are superadditive under addition of semigroup elements. -/
lemma m4ord_add_ge (S : NS) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    m4ord S a + m4ord S b ≤ m4ord S (a + b) := by
  rcases m4ord_spec S ha with ⟨la, hla, hfa⟩
  rcases m4ord_spec S hb with ⟨lb, hlb, hfb⟩
  have hf : m4Factorizes S (a + b) (la ++ lb) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hfa.1 x hx
      · exact hfb.1 x hx
    · simp [List.sum_append, hfa.2, hfb.2]
  have h := m4length_le_ord S hf
  simpa [hla, hlb] using h

/-- A primitive element has order exactly one. -/
lemma m4ord_primitive (S : NS) {p : ℕ} (hp : S.IsPrimitive p) :
    m4ord S p = 1 := by
  have hge : 1 ≤ m4ord S p := by
    have hf : m4Factorizes S p [p] := ⟨by simpa using hp, by simp⟩
    simpa using m4length_le_ord S hf
  have hle : m4ord S p ≤ 1 := by
    rcases m4ord_spec S hp.1 with ⟨l, hl, hf⟩
    rw [← hl]
    cases l with
    | nil => simp
    | cons a t =>
        cases t with
        | nil => simp
        | cons b u =>
            have haS : a ∈ S := (hf.1 a (by simp)).1
            have hapos : 0 < a := (hf.1 a (by simp)).2.1
            have hbS : b ∈ S := (hf.1 b (by simp)).1
            have hbpos : 0 < b := (hf.1 b (by simp)).2.1
            have huS : u.sum ∈ S := m4sum_mem S (fun x hx => hf.1 x (by simp [hx]))
            have hbuS : b + u.sum ∈ S := S.add_mem hbS huS
            have hsum : p = a + (b + u.sum) := by
              have h := hf.2
              simp only [List.sum_cons] at h
              omega
            exact (hp.2.2 a (b + u.sum) haS hbuS hapos (by omega) hsum).elim
  omega

/-- The order-one elements are exactly the primitive elements. -/
lemma m4ord_eq_one_iff (S : NS) {s : ℕ} (hs : s ∈ S) :
    m4ord S s = 1 ↔ S.IsPrimitive s := by
  constructor
  · intro hord
    rcases m4ord_spec S hs with ⟨l, hl, hf⟩
    rw [hord] at hl
    have hl' : l.length = 1 := hl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl'
    have ha := hf.1 a (by simp)
    have hsum := hf.2
    simp only [List.sum_singleton] at hsum
    simpa [hsum] using ha
  · exact m4ord_primitive S

/-- Every semigroup element has its unique Apéry representative decomposition. -/
lemma m4exists_apery_decomp (S : NS) {s : ℕ} (hs : s ∈ S) :
    ∃ w ∈ S.apery, ∃ k : ℕ, s = w + k * S.mult := by
  let r : Fin S.mult := ⟨s % S.mult, Nat.mod_lt s S.mult_pos⟩
  let w := S.aperyRep r
  have hwle : w ≤ s := S.aperyRep_le r hs rfl
  have hmod : w % S.mult = s % S.mult := S.aperyRep_mod r
  have hdvd : S.mult ∣ s - w :=
    (Nat.modEq_iff_dvd' hwle).mp (show w ≡ s [MOD S.mult] from hmod)
  rcases hdvd with ⟨k, hk⟩
  refine ⟨w, (S.mem_apery).mpr (S.aperyRep_apery r), k, ?_⟩
  have hsub : s - w = k * S.mult := hk.trans (Nat.mul_comm _ _)
  omega

/-- The exact regularity criterion, before the bounded-`k` reduction. -/
def m4RegularityCriterion (S : NS) : Prop :=
  ∀ s ∈ S, m4ord S (s + S.mult) = m4ord S s + 1

/-- The Apéry form of the exact regularity criterion. -/
def m4AperyCriterion (S : NS) : Prop :=
  ∀ w ∈ S.apery, ∀ k : ℕ, m4ord S (w + k * S.mult) = m4ord S w + k

/-- Ordinary regularity implies every Apéry-row order formula. -/
lemma m4regularity_to_apery (S : NS) (h : m4RegularityCriterion S) :
    m4AperyCriterion S := by
  intro w hw k
  have hwS : w ∈ S := ((S.mem_apery).mp hw).1
  induction k with
  | zero => simp
  | succ k ih =>
      have hmem : w + k * S.mult ∈ S := S.add_mem hwS (S.mul_mult_mem k)
      have hstep := h (w + k * S.mult) hmem
      rw [Nat.succ_mul]
      have hadd : w + (k * S.mult + S.mult) = (w + k * S.mult) + S.mult := by omega
      rw [hadd, hstep, ih]
      omega

/-- The Apéry-row formulas imply regularity on every semigroup element. -/
lemma m4apery_to_regularity (S : NS) (h : m4AperyCriterion S) :
    m4RegularityCriterion S := by
  intro s hs
  rcases m4exists_apery_decomp S hs with ⟨w, hw, k, rfl⟩
  have h0 := h w hw k
  have h1 := h w hw (k + 1)
  have hadd : w + k * S.mult + S.mult = w + (k + 1) * S.mult := by
    rw [Nat.succ_mul]
    omega
  rw [hadd, h1, h0]
  omega

/-- The two unbounded formulations of the criterion are equivalent. -/
theorem m4regularity_iff_apery (S : NS) :
    m4RegularityCriterion S ↔ m4AperyCriterion S :=
  ⟨m4regularity_to_apery S, m4apery_to_regularity S⟩

/-! ## Graded basis pieces and multiplication by the multiplicity class -/

/-- Basis indices in degree `r`: elements `s` with `ord(s)=r`. -/
abbrev m4Graded (S : NS) (r : ℕ) := {s : ℕ // s ∈ S ∧ m4ord S s = r}

/-- The coordinate model of the degree-`r` tangent-cone vector space. -/
abbrev m4Piece (K : Type*) [Field K] (S : NS) (r : ℕ) := m4Graded S r →₀ K

/-- The target basis vector for multiplication of `[t^s]` by `x_m`.
It is zero exactly when the order jumps by more than one. -/
noncomputable def m4multBasisImage (K : Type*) [Field K] (S : NS) (r : ℕ)
    (s : m4Graded S r) : m4Piece K S (r + 1) := by
  classical
  exact if h : m4ord S (s.1 + S.mult) = r + 1 then
    Finsupp.single ⟨s.1 + S.mult, S.add_mem s.2.1 S.mult_mem, h⟩ (1 : K)
  else 0

/-- Multiplication by `x_m`, defined on the homogeneous basis and extended linearly. -/
noncomputable def m4multiplicityMap (K : Type*) [Field K] (S : NS) (r : ℕ) :
    m4Piece K S r →ₗ[K] m4Piece K S (r + 1) :=
  Finsupp.linearCombination K (m4multBasisImage K S r)

/-- On a basis vector, the map is the displayed truncated multiplication. -/
lemma m4multiplicityMap_single (K : Type*) [Field K] (S : NS) (r : ℕ)
    (s : m4Graded S r) :
    m4multiplicityMap K S r (Finsupp.single s (1 : K)) = m4multBasisImage K S r s := by
  classical
  simp [m4multiplicityMap]

/-- The basis vector vanishes under `x_m` when its order does not increase by exactly one. -/
lemma m4multiplicityMap_single_eq_zero_of_ne (K : Type*) [Field K] (S : NS)
    (s : ℕ) (hs : s ∈ S) (hne : m4ord S (s + S.mult) ≠ m4ord S s + 1) :
    m4multiplicityMap K S (m4ord S s)
      (Finsupp.single ⟨s, hs, rfl⟩ (1 : K)) = 0 := by
  classical
  rw [m4multiplicityMap_single]
  unfold m4multBasisImage
  simp [hne]

/-- Cohen--Macaulay interface for this one-dimensional tangent cone:
multiplication by the distinguished degree-one parameter is injective in each degree.
The paper proves that this regular-element condition is equivalent to CM; it is not
defined here by the order identity proved below. -/
def m4TangentCM (K : Type*) [Field K] (S : NS) : Prop :=
  ∀ r : ℕ, Function.Injective (m4multiplicityMap K S r)

/-- Under the order condition, shift a graded basis index by the multiplicity. -/
noncomputable def m4shift (S : NS) (r : ℕ) (h : m4RegularityCriterion S)
    (s : m4Graded S r) : m4Graded S (r + 1) :=
  ⟨s.1 + S.mult, S.add_mem s.2.1 S.mult_mem, by rw [h s.1 s.2.1, s.2.2]⟩

/-- The basis shift is injective because addition of a fixed natural is injective. -/
lemma m4shift_injective (S : NS) (r : ℕ) (h : m4RegularityCriterion S) :
    Function.Injective (m4shift S r h) := by
  intro a b hab
  apply Subtype.ext
  have hv := congrArg Subtype.val hab
  exact Nat.add_right_cancel hv

/-- With the order condition, `m4multiplicityMap` is precisely `mapDomain` of the shift. -/
lemma m4multiplicityMap_eq_lmapDomain (K : Type*) [Field K] (S : NS) (r : ℕ)
    (h : m4RegularityCriterion S) :
    m4multiplicityMap K S r = Finsupp.lmapDomain K K (m4shift S r h) := by
  classical
  apply Finsupp.lhom_ext
  intro s c
  rw [show c = c • (1 : K) by simp, ← Finsupp.smul_single]
  simp only [map_smul, m4multiplicityMap_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  congr 1
  unfold m4multBasisImage
  have hs : m4ord S (s.1 + S.mult) = r + 1 := by rw [h s.1 s.2.1, s.2.2]
  simp [hs, m4shift]

/-- **Paper 17, `thm:cmcriterion` (regularity and unbounded Apéry forms).**
The tangent-cone regularity interface is equivalent to both exact order criteria. -/
theorem thm_cmcriterion (K : Type*) [Field K] (S : NS) :
    m4TangentCM K S ↔ m4RegularityCriterion S ∧ m4AperyCriterion S := by
  constructor
  · intro hcm
    have hreg : m4RegularityCriterion S := by
      intro s hs
      by_contra hne
      have hz := m4multiplicityMap_single_eq_zero_of_ne K S s hs hne
      have hinj := hcm (m4ord S s)
      have hzero : Finsupp.single (⟨s, hs, rfl⟩ : m4Graded S (m4ord S s)) (1 : K) = 0 := by
        apply hinj
        simpa using hz
      have hone : (1 : K) = 0 := by
        have := congrArg (fun f : m4Piece K S (m4ord S s) =>
          f ⟨s, hs, rfl⟩) hzero
        simpa using this
      exact one_ne_zero hone
    exact ⟨hreg, m4regularity_to_apery S hreg⟩
  · rintro ⟨hreg, hap⟩
    intro r
    rw [m4multiplicityMap_eq_lmapDomain K S r hreg]
    exact Finsupp.mapDomain_injective (m4shift_injective S r hreg)

/-! ## Two-generated semigroups -/

/-- The elementary paired-quotient identity behind the two-generator genus formula. -/
lemma m4div_pair {a b i : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) (hi0 : 0 < i) (hia : i < a) :
    i * b / a + (a - i) * b / a = b - 1 := by
  let q := i * b / a
  let r := i * b % a
  have hrlt : r < a := Nat.mod_lt _ (by omega)
  have hrpos : 0 < r := by
    by_contra hnot
    have hr0 : r = 0 := by omega
    have hdvd : a ∣ i * b := Nat.dvd_of_mod_eq_zero hr0
    have hdvd_i : a ∣ i := hcop.dvd_of_dvd_mul_right hdvd
    have hai : a ≤ i := Nat.le_of_dvd hi0 hdvd_i
    omega
  have hdivmod : q * a + r = i * b := by
    dsimp [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (i * b) a
  have hqlt : q < b := by
    by_contra hnot
    have hbq : b ≤ q := by omega
    have hmul : b * a ≤ q * a := Nat.mul_le_mul_right a hbq
    have hiab : i * b < a * b := (Nat.mul_lt_mul_right (by omega)).mpr hia
    nlinarith [hdivmod]
  let q' := b - 1 - q
  have hq1 : q + 1 ≤ b := by omega
  have hbrep : b = q' + (q + 1) := by dsimp [q']; omega
  have hiab : a = (a - i) + i := by omega
  have harep : a = (a - r) + r := by omega
  have hrepr : (a - i) * b = q' * a + (a - r) := by
    nlinarith [hdivmod]
  have hdiv : (a - i) * b / a = q' := by
    apply Nat.div_eq_of_lt_le (k := q')
    · nlinarith [hrepr]
    · nlinarith [hrepr]
  rw [hdiv]
  dsimp [q'] 
  change q + (b - 1 - q) = b - 1
  omega

/-- The larger generator belongs to the explicit two-generated semigroup. -/
lemma m4twoGen_b_mem (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) : b ∈ Paper16.twoGenNS a b ha hab hcop := by
  apply (Paper16.mem_twoGenNS a b ha hab hcop).mpr
  left
  apply Paper16.inMonoid_pair_iff.mpr
  exact ⟨0, 1, by simp⟩

/-- The larger generator is primitive: a decomposition would force `a ∣ b`. -/
lemma m4twoGen_b_primitive (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (Paper16.twoGenNS a b ha hab hcop).IsPrimitive b := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have hbS : b ∈ S := m4twoGen_b_mem a b ha hab hcop
  refine ⟨hbS, by omega, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyb : y < b := by omega
  have hzb : z < b := by omega
  have hba : b < a * b := by nlinarith
  have hyab : y < a * b := by omega
  have hzab : z < a * b := by omega
  rcases (Paper16.mem_twoGenNS a b ha hab hcop).mp hy with hyrep | hytail
  · rcases (Paper16.mem_twoGenNS a b ha hab hcop).mp hz with hzrep | hztail
    · rcases Paper16.inMonoid_pair_iff.mp hyrep with ⟨x, u, hxy⟩
      rcases Paper16.inMonoid_pair_iff.mp hzrep with ⟨x', u', hxz⟩
      have hu : u = 0 := by
        by_contra hu0
        have hu1 : 1 ≤ u := by omega
        have hb0 : 0 < b := by omega
        have hle : b ≤ u * b := by simpa using Nat.mul_le_mul_right b hu1
        omega
      have hu' : u' = 0 := by
        by_contra hu0
        have hu1 : 1 ≤ u' := by omega
        have hb0 : 0 < b := by omega
        have hle : b ≤ u' * b := by simpa using Nat.mul_le_mul_right b hu1
        omega
      subst u
      subst u'
      simp only [Nat.zero_mul, Nat.add_zero] at hxy hxz
      have hdvd : a ∣ b := by
        refine ⟨x + x', ?_⟩
        calc
          b = y + z := heq
          _ = x * a + x' * a := by rw [hxy, hxz]
          _ = a * (x + x') := by ring
      have ha1 := Nat.eq_one_of_dvd_coprimes hcop (Nat.dvd_refl a) hdvd
      omega
    · omega
  · omega

/-- The primitive set of the explicit two-generated semigroup is exactly `{a,b}`. -/
lemma m4twoGen_primitives (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (Paper16.twoGenNS a b ha hab hcop).primitives = {a, b} := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have haS : S.mult = a := Paper16.twoGenNS_mult a b ha hab hcop
  have haprim : a ∈ S.primitives := by
    apply (S.mem_primitives).mpr
    rw [← haS]
    exact m4mult_isPrimitive S
  have hbprim : b ∈ S.primitives :=
    (S.mem_primitives).mpr (m4twoGen_b_primitive a b ha hab hcop)
  have hsub : ({a, b} : Finset ℕ) ⊆ S.primitives := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haprim
    · exact hbprim
  change S.primitives = {a, b}
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  change S.embeddingDim ≤ ({a, b} : Finset ℕ).card
  rw [Paper16.twoGenNS_embeddingDim a b ha hab hcop]
  rw [Finset.card_pair (by omega)]

/-- A list with entries in `{a,b}` has a pair representation and matching length. -/
lemma m4pair_list_decomp {a b : ℕ} (l : List ℕ)
    (hl : ∀ g ∈ l, g = a ∨ g = b) :
    ∃ x y : ℕ, l.sum = x * a + y * b ∧ l.length = x + y := by
  induction l with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons g t ih =>
      have hg : g = a ∨ g = b := hl g (by simp)
      have ht : ∀ u ∈ t, u = a ∨ u = b := fun u hu => hl u (by simp [hu])
      rcases ih ht with ⟨x, y, hsum, hlen⟩
      rcases hg with rfl | rfl
      · refine ⟨x + 1, y, ?_, ?_⟩
        · simp only [List.sum_cons, hsum, Nat.add_mul]
          omega
        · simp only [List.length_cons, hlen]
          omega
      · refine ⟨x, y + 1, ?_, ?_⟩
        · simp only [List.sum_cons, hsum, Nat.add_mul]
          omega
        · simp only [List.length_cons, hlen]
          omega

/-- Coprimality compares the length of any pair representation with one whose
`b`-coefficient is below `a`. -/
lemma m4twoGen_repr_length_le {a b x y x' y' : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) (hy : y < a)
    (hrepr : x * a + y * b = x' * a + y' * b) :
    x' + y' ≤ x + y := by
  letI : NeZero a := ⟨by omega⟩
  have hz := congrArg (fun t : ℕ => (t : ZMod a)) hrepr
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
    add_zero, zero_add] at hz
  have hcancel := congrArg (fun z : ZMod a => z * (b : ZMod a)⁻¹) hz
  have hyz : (y : ZMod a) = (y' : ZMod a) := by
    simpa only [mul_assoc, ZMod.coe_mul_inv_eq_one b hcop.symm, mul_one] using hcancel
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ a).mp hyz
  change y % a = y' % a at hmod
  rw [Nat.mod_eq_of_lt hy] at hmod
  let t := y' / a
  have hy' : y' = t * a + y := by
    calc
      y' = y' % a + a * (y' / a) := (Nat.mod_add_div y' a).symm
      _ = t * a + y := by dsimp [t]; rw [← hmod, Nat.mul_comm]; omega
  have hx : x = x' + t * b := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < a)
    rw [hy'] at hrepr
    nlinarith [hrepr]
  rw [hy', hx]
  have hmul := Nat.mul_le_mul_left t (Nat.le_of_lt hab)
  nlinarith

/-- The order of `x*a+y*b` is `x+y` when `y<a`. -/
lemma m4twoGen_ord_of_repr (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) {n x y : ℕ} (hy : y < a)
    (hn : x * a + y * b = n) :
    m4ord (Paper16.twoGenNS a b ha hab hcop) n = x + y := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have hprims := m4twoGen_primitives a b ha hab hcop
  have haprim : S.IsPrimitive a := by
    have ha' : a ∈ S.primitives := by rw [hprims]; simp
    exact (S.mem_primitives).mp ha'
  have hbprim : S.IsPrimitive b := m4twoGen_b_primitive a b ha hab hcop
  have hnS : n ∈ S := by
    apply (Paper16.mem_twoGenNS a b ha hab hcop).mpr
    left
    exact Paper16.inMonoid_pair_iff.mpr ⟨x, y, hn⟩
  have hlower : x + y ≤ m4ord S n := by
    have hf : m4Factorizes S n (List.replicate x a ++ List.replicate y b) := by
      refine ⟨?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · rw [List.eq_of_mem_replicate hg]
          exact haprim
        · rw [List.eq_of_mem_replicate hg]
          exact hbprim
      · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
        exact hn
    have h := m4length_le_ord S hf
    simpa using h
  have hupper : m4ord S n ≤ x + y := by
    rcases m4ord_spec S hnS with ⟨l, hlen, hf⟩
    have hlab : ∀ g ∈ l, g = a ∨ g = b := by
      intro g hg
      have hgprim : g ∈ S.primitives := (S.mem_primitives).mpr (hf.1 g hg)
      rw [hprims] at hgprim
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hgprim
    rcases m4pair_list_decomp l hlab with ⟨x', y', hsum, hlen'⟩
    have hrepr : x * a + y * b = x' * a + y' * b := by
      calc
        x * a + y * b = n := hn
        _ = l.sum := hf.2.symm
        _ = x' * a + y' * b := hsum
    have hle := m4twoGen_repr_length_le ha hab hcop hy hrepr
    omega
  exact Nat.le_antisymm hupper hlower

/-- Every Apéry row of a two-generated semigroup has the exact order formula. -/
lemma m4twoGen_aperyCriterion (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    m4AperyCriterion (Paper16.twoGenNS a b ha hab hcop) := by
  let S := Paper16.twoGenNS a b ha hab hcop
  intro w hw k
  rw [Paper16.mem_twoGenNS_apery_iff a b ha hab hcop] at hw
  rcases hw with ⟨j, hj, rfl⟩
  have hmult : S.mult = a := Paper16.twoGenNS_mult a b ha hab hcop
  rw [hmult]
  have hbase := m4twoGen_ord_of_repr a b ha hab hcop (n := j * b) (x := 0) (y := j) hj (by simp)
  have hrow := m4twoGen_ord_of_repr a b ha hab hcop
    (n := j * b + k * a) (x := k) (y := j) hj (by ring)
  rw [hrow, hbase]
  omega

/-- **Paper 17, `thm:twogen`, tangent-cone part.**
The explicit two-generated semigroup satisfies the regular-element CM interface. -/
theorem thm_twogen_cm (K : Type*) [Field K] (a b : ℕ)
    (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    m4TangentCM K (Paper16.twoGenNS a b ha hab hcop) := by
  apply (thm_cmcriterion K _).mpr
  have hap := m4twoGen_aperyCriterion a b ha hab hcop
  exact ⟨m4apery_to_regularity _ hap, hap⟩

/-- Twice the full quotient sum is the rectangle area `(a-1)(b-1)`. -/
lemma m4two_mul_sum_div {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    2 * (∑ i ∈ Finset.range a, i * b / a) = (a - 1) * (b - 1) := by
  let g : ℕ → ℕ := fun i => (i + 1) * b / a
  have hshift : (∑ i ∈ Finset.range a, i * b / a) =
      ∑ i ∈ Finset.range (a - 1), g i := by
    nth_rewrite 1 [show a = (a - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    simp [g]
  have hpair : ∀ j ∈ Finset.range (a - 1),
      g j + g (a - 1 - 1 - j) = b - 1 := by
    intro j hj
    have hjlt : j < a - 1 := Finset.mem_range.mp hj
    have heq : a - 1 - 1 - j + 1 = a - (j + 1) := by omega
    dsimp [g]
    rw [heq]
    exact m4div_pair ha hab hcop (i := j + 1) (by omega) (by omega)
  have hreflect := Finset.sum_range_reflect g (a - 1)
  calc
    2 * (∑ i ∈ Finset.range a, i * b / a) =
        2 * (∑ i ∈ Finset.range (a - 1), g i) := by rw [hshift]
    _ = (∑ i ∈ Finset.range (a - 1), g i) +
        ∑ j ∈ Finset.range (a - 1), g (a - 1 - 1 - j) := by
          rw [hreflect]
          ring
    _ = ∑ j ∈ Finset.range (a - 1), (g j + g (a - 1 - 1 - j)) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ _j ∈ Finset.range (a - 1), (b - 1) := by
          apply Finset.sum_congr rfl hpair
    _ = (a - 1) * (b - 1) := by simp

/-- The conductor of `<a,b>` is `(a-1)(b-1)`. -/
lemma m4twoGen_conductor (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (Paper16.twoGenNS a b ha hab hcop).conductor = (a - 1) * (b - 1) := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have hmaxmem : (a - 1) * b ∈ S.apery := by
    apply (Paper16.mem_twoGenNS_apery_iff a b ha hab hcop).mpr
    exact ⟨a - 1, by omega, rfl⟩
  have hmaxle : S.apery.max' S.apery_nonempty ≤ (a - 1) * b := by
    apply Finset.max'_le
    intro x hx
    rcases (Paper16.mem_twoGenNS_apery_iff a b ha hab hcop).mp hx with ⟨i, hi, rfl⟩
    have hile : i ≤ a - 1 := by omega
    exact Nat.mul_le_mul_right b hile
  have hge : (a - 1) * b ≤ S.apery.max' S.apery_nonempty :=
    Finset.le_max' _ _ hmaxmem
  have hmax : S.apery.max' S.apery_nonempty = (a - 1) * b :=
    Nat.le_antisymm hmaxle hge
  have hm := S.apery_max
  rw [hmax, Paper16.twoGenNS_mult a b ha hab hcop] at hm
  change S.conductor = (a - 1) * (b - 1)
  unfold NS.conductor
  have ha' : a = (a - 1) + 1 := by omega
  have hb' : b = (b - 1) + 1 := by omega
  nlinarith [hm]

/-- The Kunz coordinate attached to `i*b` is the quotient `i*b/a`. -/
lemma m4twoGen_kunzOf (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) {i : ℕ} (hi : i < a) :
    Paper30.CensusData.kunzOf (Paper16.twoGenNS a b ha hab hcop) ((i * b) % a) =
      i * b / a := by
  let S := Paper16.twoGenNS a b ha hab hcop
  let r := (i * b) % a
  have hr : r < S.mult := by
    dsimp [r]
    rw [Paper16.twoGenNS_mult a b ha hab hcop]
    exact Nat.mod_lt _ (by omega)
  have ht := Paper16.twoGen_isAperyTable a b ha hab hcop
  have hrep0 := AperyCertificate.aperyTable_eq_aperyRep ht hr
  have hval : Paper16.twoGenAperyValue a b r = i * b := by
    dsimp [r, Paper16.twoGenAperyValue]
    rw [Paper16.twoGenIndex_mul_mod (by omega) hcop hi]
  have hrep : S.aperyRep ⟨r, hr⟩ = i * b := by
    rw [← hrep0, hval]
  have hk := Paper30.CensusData.aperyRep_eq_residue_add_mul_kunzOf S hr
  rw [hrep, Paper16.twoGenNS_mult a b ha hab hcop] at hk
  have hdivmod : r + a * (i * b / a) = i * b := by
    dsimp [r]
    exact Nat.mod_add_div (i * b) a
  have heq : a * Paper30.CensusData.kunzOf S r = a * (i * b / a) := by
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) heq

/-- Twice the genus is the conductor, proved by reindexing the Kunz sum. -/
lemma m4twoGen_two_genus (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    2 * (Paper16.twoGenNS a b ha hab hcop).genus = (a - 1) * (b - 1) := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have hbij : (∑ i ∈ Finset.range a, i * b / a) =
      ∑ r ∈ Finset.range a, Paper30.CensusData.kunzOf S r := by
    apply Finset.sum_bij (fun i _ => (i * b) % a)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro i hi j hj hij
      have hi' := Paper16.twoGenIndex_mul_mod (a := a) (b := b) (i := i)
        (by omega) hcop (Finset.mem_range.mp hi)
      have hj' := Paper16.twoGenIndex_mul_mod (a := a) (b := b) (i := j)
        (by omega) hcop (Finset.mem_range.mp hj)
      calc
        i = Paper16.twoGenIndex a b ((i * b) % a) := hi'.symm
        _ = Paper16.twoGenIndex a b ((j * b) % a) := by rw [hij]
        _ = j := hj'
    · intro r hr
      let i := Paper16.twoGenIndex a b r
      have hi : i < a := Paper16.twoGenIndex_lt (b := b) (by omega)
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      have ht := Paper16.twoGen_isAperyTable a b ha hab hcop
      have hmod := ht.2.1 r (by
        rw [Paper16.twoGenNS_mult a b ha hab hcop]
        exact Finset.mem_range.mp hr)
      rw [Paper16.twoGenNS_mult a b ha hab hcop] at hmod
      simpa [i, Paper16.twoGenAperyValue] using hmod
    · intro i hi
      exact (m4twoGen_kunzOf a b ha hab hcop (Finset.mem_range.mp hi)).symm
  rw [Paper30.CensusData.genus_eq_sum_kunz_range,
    Paper16.twoGenNS_mult a b ha hab hcop, ← hbij]
  exact m4two_mul_sum_div ha hab hcop

/-- The left part has exactly half the conductor's cardinality. -/
lemma m4twoGen_two_L (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    2 * (Paper16.twoGenNS a b ha hab hcop).L.card =
      (Paper16.twoGenNS a b ha hab hcop).conductor := by
  let S := Paper16.twoGenNS a b ha hab hcop
  change 2 * S.L.card = S.conductor
  have hsum := BoundedWilf.L_card_add_genus_eq_conductor S
  have hg := m4twoGen_two_genus a b ha hab hcop
  have hc := m4twoGen_conductor a b ha hab hcop
  change 2 * S.genus = (a - 1) * (b - 1) at hg
  change S.conductor = (a - 1) * (b - 1) at hc
  omega

/-- For `a≥3`, both generators are below the conductor, so `p_q=0`. -/
lemma m4twoGen_pq_zero_of_three_le (a b : ℕ) (ha : 2 ≤ a) (ha3 : 3 ≤ a)
    (hab : a < b) (hcop : Nat.Coprime a b) :
    (Paper16.twoGenNS a b ha hab hcop).p
      (Paper16.twoGenNS a b ha hab hcop).q = 0 := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have hc := m4twoGen_conductor a b ha hab hcop
  change S.conductor = (a - 1) * (b - 1) at hc
  have hac : a < S.conductor := by
    rw [hc]
    have hmul : 2 * a ≤ (a - 1) * (b - 1) :=
      Nat.mul_le_mul (by omega : 2 ≤ a - 1) (by omega : a ≤ b - 1)
    omega
  have hbc : b < S.conductor := by
    rw [hc]
    have hmul : 2 * (b - 1) ≤ (a - 1) * (b - 1) :=
      Nat.mul_le_mul_right (b - 1) (by omega : 2 ≤ a - 1)
    omega
  have hempty : S.Plevel S.q = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hx' := (S.mem_Plevel).mp hx
    have hxc : S.conductor ≤ x := ((S.inLevel_q_iff).mp hx'.2.1).1
    have hxprim := hx'.2.2
    rw [m4twoGen_primitives a b ha hab hcop] at hxprim
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxprim
    rcases hxprim with rfl | rfl
    · omega
    · omega
  unfold NS.p
  rw [hempty]
  rfl

/-- **Paper 17, `thm:twogen`, Wilf-number part.** -/
theorem thm_twogen_wilf (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (Paper16.twoGenNS a b ha hab hcop).W0 = 0 ∧
      (Paper16.twoGenNS a b ha hab hcop).W = 0 := by
  let S := Paper16.twoGenNS a b ha hab hcop
  have hL := m4twoGen_two_L a b ha hab hcop
  have he := Paper16.twoGenNS_embeddingDim a b ha hab hcop
  have hW : S.W = 0 := by
    change (S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ) = 0
    rw [he]
    have hLZ : (2 : ℤ) * (S.L.card : ℤ) = (S.conductor : ℤ) := by
      exact_mod_cast hL
    exact sub_eq_zero.mpr hLZ
  refine ⟨?_, hW⟩
  by_cases ha3 : 3 ≤ a
  · have hpq := m4twoGen_pq_zero_of_three_le a b ha ha3 hab hcop
    have hrel := Paper16.prop_22 S
    rw [hW, hpq] at hrel
    simpa using hrel.symm
  · have ha2 : a = 2 := by omega
    subst a
    have hbmod : b % 2 = 1 := by
      have hlt : b % 2 < 2 := Nat.mod_lt _ (by omega)
      by_contra hnot
      have hz : b % 2 = 0 := by omega
      have hdvd : 2 ∣ b := Nat.dvd_of_mod_eq_zero hz
      have hdone := Nat.eq_one_of_dvd_coprimes hcop (Nat.dvd_refl 2) hdvd
      omega
    have hc := m4twoGen_conductor 2 b (by omega) hab hcop
    have hq : S.q = b / 2 := by
      unfold NS.q
      rw [hc, Paper16.twoGenNS_mult 2 b (by omega) hab hcop]
      congr 1
      omega
    have hLq : S.L.card = S.q := by
      rw [hq]
      have hdiv := Nat.mod_add_div b 2
      change 2 * S.L.card = S.conductor at hL
      have hc' : S.conductor = b - 1 := by simpa using hc
      omega
    have hrel := Paper16.prop_22 S
    rw [hW, hLq] at hrel
    simpa using hrel.symm

/-! ## Finite Apéry-table computations -/

/-- The mathematical primitive predicate is equivalent to its bounded table test. -/
lemma m4isPrimitive_iff_table {S : NS} {w : ℕ → ℕ}
    (ht : AperyCertificate.IsAperyTable S w) (x : ℕ) :
    S.IsPrimitive x ↔ m4PrimitiveTable S w x := by
  rw [AperyCertificate.isPrimitive_iff_table ht x]
  unfold m4PrimitiveTable
  constructor
  · rintro ⟨hxpos, hxmem, hno⟩
    refine ⟨hxpos, hxmem, ?_⟩
    intro y hy
    have hy' := Finset.mem_Ico.mp hy
    exact hno y hy'.1 hy'.2
  · rintro ⟨hxpos, hxmem, hno⟩
    refine ⟨hxpos, hxmem, ?_⟩
    intro y hypos hyx
    exact hno y (Finset.mem_Ico.mpr ⟨hypos, hyx⟩)

/-- A table-based formula for the full primitive finset. -/
lemma m4primitives_eq_table {S : NS} {w : ℕ → ℕ}
    (ht : AperyCertificate.IsAperyTable S w) :
    S.primitives = (Finset.range (S.conductor + S.mult)).filter
      (m4PrimitiveTable S w) := by
  classical
  unfold NS.primitives
  congr 1
  ext x
  exact m4isPrimitive_iff_table ht x

/-- The left-primitive finset with a bounded computable predicate. -/
lemma m4Pleft_eq_table {S : NS} {w : ℕ → ℕ}
    (ht : AperyCertificate.IsAperyTable S w) :
    S.Pleft = (Finset.range S.conductor).filter
      (fun x => m4PrimitiveBool S w x = true) := by
  classical
  ext x
  rw [NS.mem_Pleft, NS.mem_primitives, m4isPrimitive_iff_table ht,
    m4PrimitiveTable_iff_bool]
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2, h.1⟩
  · intro h
    have h' := Finset.mem_filter.mp h
    exact ⟨h'.2, Finset.mem_range.mp h'.1⟩

/-- Primitive elements in any level with a bounded computable predicate. -/
lemma m4Plevel_eq_table {S : NS} {w : ℕ → ℕ}
    (ht : AperyCertificate.IsAperyTable S w) (j : ℕ) :
    S.Plevel j = (Finset.Ico (j * S.mult - S.rho) ((j + 1) * S.mult - S.rho)).filter
      (fun x => m4PrimitiveBool S w x = true) := by
  classical
  ext x
  rw [NS.mem_Plevel, NS.mem_primitives, m4isPrimitive_iff_table ht,
    m4PrimitiveTable_iff_bool]
  constructor
  · rintro ⟨hxS, hxlev, hxprim⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hxlev, hxprim⟩
  · intro h
    have h' := Finset.mem_filter.mp h
    have hxlev := Finset.mem_Ico.mp h'.1
    have hxprim := h'.2
    have hxprop : m4PrimitiveTable S w x := (m4PrimitiveTable_iff_bool S w x).mpr hxprim
    exact ⟨(AperyCertificate.mem_iff_table ht x).mpr hxprop.2.1, hxlev, hxprim⟩

/-- A decidable maximality predicate on the residues of an Apéry table. -/
def m4MaximalResidue (S : NS) (w : ℕ → ℕ) (r : ℕ) : Prop :=
  w r ≠ 0 ∧ ∀ s ∈ Finset.range S.mult, w r < w s →
    w ((w s - w r) % S.mult) > w s - w r

/-- A fully computational Boolean version of residue maximality. -/
def m4MaximalBool (S : NS) (w : ℕ → ℕ) (r : ℕ) : Bool :=
  decide (w r ≠ 0) &&
    (List.range S.mult).all (fun s =>
      if w r < w s then
        decide (w ((w s - w r) % S.mult) > w s - w r)
      else true)

/-- The Boolean maximality checker agrees with the mathematical predicate. -/
lemma m4MaximalResidue_iff_bool (S : NS) (w : ℕ → ℕ) (r : ℕ) :
    m4MaximalResidue S w r ↔ m4MaximalBool S w r = true := by
  constructor
  · rintro ⟨hr0, hmax⟩
    simp only [m4MaximalBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hr0, ?_⟩
    intro s hs
    by_cases hlt : w r < w s
    · rw [if_pos hlt]
      simpa using hmax s (Finset.mem_range.mpr (List.mem_range.mp hs)) hlt
    · rw [if_neg hlt]
  · intro hb
    simp only [m4MaximalBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
    rcases hb with ⟨hr0, hall⟩
    refine ⟨hr0, ?_⟩
    intro s hs hlt
    have hb' := hall s (List.mem_range.mpr (Finset.mem_range.mp hs))
    rw [if_pos hlt] at hb'
    simpa using hb'

/-- The bounded maximality test is decidable without classical choice. -/
instance m4MaximalResidueDecidable (S : NS) (w : ℕ → ℕ) :
    DecidablePred (m4MaximalResidue S w) := by
  intro r
  unfold m4MaximalResidue
  infer_instance

/-- Maximal Apéry elements are the images of exactly the maximal residues. -/
lemma m4maximalQ_eq_image {S : NS} {w : ℕ → ℕ}
    (ht : AperyCertificate.IsAperyTable S w) :
    S.maximalQ = ((Finset.range S.mult).filter
      (fun r => m4MaximalBool S w r = true)).image w := by
  classical
  ext x
  constructor
  · intro hx
    rw [NS.maximalQ] at hx
    have hxQ := (Finset.mem_filter.mp hx).1
    have hxnon := (Finset.mem_filter.mp hx).2
    have hxAp := (NS.mem_Q.mp hxQ).1
    rw [AperyCertificate.apery_eq_image ht] at hxAp
    rcases Finset.mem_image.mp hxAp with ⟨r, hr, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
    refine (m4MaximalResidue_iff_bool S w r).mp ⟨?_, ?_⟩
    · exact (NS.mem_Q.mp hxQ).2
    · intro s hs hlt
      have hsm : s < S.mult := Finset.mem_range.mp hs
      have hwsAp : w s ∈ S.apery := by
        rw [AperyCertificate.apery_eq_image ht]
        exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
      have hwsQ : w s ∈ S.Q := NS.mem_Q.mpr ⟨hwsAp, by omega⟩
      by_contra hnot
      have hle : w ((w s - w r) % S.mult) ≤ w s - w r := by omega
      have hdiff : w s - w r ∈ S := (AperyCertificate.mem_iff_table ht _).mpr hle
      exact hxnon ⟨w s, hwsQ, hlt, hdiff⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hr' := Finset.mem_filter.mp hr
    have hrg := (m4MaximalResidue_iff_bool S w r).mpr hr'.2
    rw [NS.maximalQ]
    apply Finset.mem_filter.mpr
    have hrAp : w r ∈ S.apery := by
      rw [AperyCertificate.apery_eq_image ht]
      exact Finset.mem_image.mpr ⟨r, hr'.1, rfl⟩
    refine ⟨NS.mem_Q.mpr ⟨hrAp, hrg.1⟩, ?_⟩
    rintro ⟨z, hzQ, hlt, hdiff⟩
    have hzAp := (NS.mem_Q.mp hzQ).1
    rw [AperyCertificate.apery_eq_image ht] at hzAp
    rcases Finset.mem_image.mp hzAp with ⟨s, hs, rfl⟩
    have hgt := hrg.2 s hs hlt
    have hle := (AperyCertificate.mem_iff_table ht (w s - w r)).mp hdiff
    omega

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Generators of the `prop:typeboundrefuted` witness. -/
def m4TypeGens : List ℕ := [37, 63, 64, 79]

/-- Exact Apéry table generated by `verify_witnesses.py`. -/
def m4TypeW : List ℕ :=
  [0, 149, 150, 151, 152, 79, 154, 155, 156, 157, 158, 159, 160, 161, 162,
    126, 127, 128, 166, 167, 168, 169, 170, 171, 172, 173, 63, 64, 176, 177,
    178, 142, 143, 181, 182, 183, 147]

/-- Generator representations for the table entries below the tail. -/
def m4TypeReps : List (List ℕ) :=
  [[], [], [], [], [], [79], [], [], [], [], [], [], [], [], [], [63, 63],
    [63, 64], [64, 64], [], [], [], [], [], [], [], [], [63], [64], [], [], [],
    [79, 63], [79, 64], [], [], [], []]

/-- The numerical semigroup `<37,63,64,79> ∪ [147,∞)`. -/
def m4TypeNS : NS :=
  AperyCertificate.ofGenerators 37 (by decide) (by decide) m4TypeGens
    (by decide) (by decide) 147 (by decide) (by decide)

/-- The reflection checker certifies the displayed Apéry table. -/
lemma m4Type_ht : AperyCertificate.IsAperyTable m4TypeNS
    (fun r => m4TypeW.getD r 0) := by
  have hc : AperyCertificate.checkApery 37 m4TypeGens 147 m4TypeW m4TypeReps = true := by
    decide
  exact AperyCertificate.checkApery_sound 37 (by decide) (by decide) m4TypeGens
    (by decide) (by decide) 147 (by decide) (by decide) m4TypeW m4TypeReps hc

/-- Multiplicity of the type-bound witness. -/
lemma m4Type_mult : m4TypeNS.mult = 37 :=
  AperyCertificate.mult_ofGenerators 37 (by decide) (by decide) m4TypeGens
    (by decide) (by decide) 147 (by decide) (by decide)

/-- Conductor computed as the largest table entry minus `m`, plus one. -/
lemma m4Type_conductor : m4TypeNS.conductor = 147 := by
  rw [AperyCertificate.conductor_eq_table_sup m4Type_ht, m4Type_mult]
  decide

/-- Depth of the type-bound witness. -/
lemma m4Type_q : m4TypeNS.q = 4 := by
  unfold NS.q
  rw [m4Type_conductor, m4Type_mult]

/-- Depth defect `qm-c=1`. -/
lemma m4Type_rho : m4TypeNS.rho = 1 := by
  unfold NS.rho
  rw [m4Type_q, m4Type_mult, m4Type_conductor]

/-- Cardinality of the left part. -/
lemma m4Type_Lcard : m4TypeNS.L.card = 17 := by
  rw [AperyCertificate.L_card_eq_table' m4Type_ht, m4Type_mult, m4Type_conductor]
  decide

/-- Four primitive elements lie below the conductor. -/
lemma m4Type_Pleft : m4TypeNS.Pleft.card = 4 := by
  rw [m4Pleft_eq_table m4Type_ht]
  simp only [m4PrimitiveBool, m4Type_mult, m4Type_conductor]
  decide

/-- Twenty-seven primitive elements lie in the top level. -/
lemma m4Type_pq : m4TypeNS.p m4TypeNS.q = 27 := by
  unfold NS.p
  rw [m4Plevel_eq_table m4Type_ht]
  simp only [m4PrimitiveBool, m4Type_q, m4Type_mult, m4Type_rho]
  decide

/-- The top decomposable count is ten. -/
lemma m4Type_dq : m4TypeNS.dq = 10 := by
  have h := m4TypeNS.p_q_add_dq
  rw [m4Type_pq, m4Type_mult] at h
  omega

/-- Embedding dimension computed from the left and top primitive counts. -/
lemma m4Type_embeddingDim : m4TypeNS.embeddingDim = 31 := by
  rw [m4TypeNS.embeddingDim_eq_Pleft_add_pq, m4Type_Pleft, m4Type_pq]

/-- The maximal-Apéry computation gives type `33`. -/
lemma m4Type_type : Paper16.type m4TypeNS = 33 := by
  rw [← Paper16.card_maximalQ_eq_type, m4maximalQ_eq_image m4Type_ht]
  simp only [m4MaximalBool, m4MaximalResidue, m4Type_mult]
  decide

/-- The top Apéry level has twenty-eight elements. -/
lemma m4Type_Xq : (m4TypeNS.Xlevel m4TypeNS.q).card = 28 := by
  rw [AperyCertificate.Xlevel_card_eq_table m4Type_ht]
  simp only [NS.inLevel, m4Type_q, m4Type_mult, m4Type_rho]
  decide

/-- The two Wilf numbers in the printed counterexample. -/
lemma m4Type_W0_W : m4TypeNS.W0 = 29 ∧ m4TypeNS.W = 380 := by
  constructor
  · unfold NS.W0
    rw [m4Type_Pleft, m4Type_Lcard, m4Type_q, m4Type_dq, m4Type_rho]
    norm_num
  · unfold NS.W
    rw [m4Type_embeddingDim, m4Type_Lcard, m4Type_conductor]
    norm_num

/-- Signed version of `type - |X_q|`; the computed value is nonnegative. -/
def m4extra (S : NS) : ℤ :=
  (Paper16.type S : ℤ) - ((S.Xlevel S.q).card : ℤ)

/-- **Paper 17, `prop:typeboundrefuted`.** -/
theorem prop_typeboundrefuted :
    m4extra m4TypeNS = 5 ∧ m4TypeNS.W0 = 29 ∧
      ¬ m4TypeNS.W0 ≥ m4extra m4TypeNS * (m4extra m4TypeNS + 1) := by
  have he : m4extra m4TypeNS = 5 := by
    unfold m4extra
    rw [m4Type_type, m4Type_Xq]
    norm_num
  refine ⟨he, m4Type_W0_W.1, ?_⟩
  rw [he, m4Type_W0_W.1]
  norm_num

end
end Paper17Tangent
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper17Tangent.thm_cmcriterion
#print axioms NumericalSemigroup.Paper17Tangent.thm_twogen_cm
#print axioms NumericalSemigroup.Paper17Tangent.thm_twogen_wilf
#print axioms NumericalSemigroup.Paper17Tangent.m4maximalQ_eq_image
#print axioms NumericalSemigroup.Paper17Tangent.prop_typeboundrefuted
