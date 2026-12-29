import Mathlib
import NumericalSemigroup.Paper16M3EliahouGraph

/-!
# The sharp Schur-pair bound

This file proves the finite counting lemma used for the Eliahou edge bound.
-/

namespace NumericalSemigroup.NS

open Finset

/-- Ordered representations of `s` by two nonzero elements of `A \ {s}`. -/
def representations (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (((A.erase 0).erase s) ×ˢ ((A.erase 0).erase s)).filter fun p =>
    p.1 ≤ p.2 ∧ p.1 + p.2 = s

@[simp] theorem mem_representations {A : Finset ℕ} {s x y : ℕ} :
    (x, y) ∈ representations A s ↔
      x ∈ A ∧ x ≠ 0 ∧ x ≠ s ∧ y ∈ A ∧ y ≠ 0 ∧ y ≠ s ∧ x ≤ y ∧ x + y = s := by
  simp [representations]
  tauto

/-- A representation fiber has at most `(|A|-1)/2` elements. -/
theorem card_representations_le {A : Finset ℕ} {s : ℕ}
    (h0 : 0 ∈ A) (hs : s ∈ A) (hs0 : s ≠ 0) :
    (representations A s).card ≤ (A.card - 1) / 2 := by
  classical
  let B := (A.erase 0).erase s
  let R := representations A s
  let L := R.image Prod.fst
  let T := R.image Prod.snd
  have hLcard : L.card = R.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    have hp' := mem_representations.mp hp
    have hq' := mem_representations.mp hq
    apply Prod.ext
    · exact heq
    · omega
  have hTcard : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    have hp' := mem_representations.mp hp
    have hq' := mem_representations.mp hq
    apply Prod.ext
    · omega
    · exact heq
  have hinter : (L ∩ T).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have key : ∀ x : ℕ, x ∈ L ∩ T → 2 * x = s := by
      intro x hx
      have hx' := Finset.mem_inter.mp hx
      rcases Finset.mem_image.mp hx'.1 with ⟨p, hp, hpx⟩
      rcases Finset.mem_image.mp hx'.2 with ⟨q, hq, hqx⟩
      have hp' := mem_representations.mp hp
      have hq' := mem_representations.mp hq
      omega
    have ha2 := key a ha
    have hb2 := key b hb
    omega
  have hsubset : L ∪ T ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxT
    · rcases Finset.mem_image.mp hxL with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · rcases Finset.mem_image.mp hxT with ⟨p, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hBcard : B.card = A.card - 2 := by
    dsimp [B]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs0, hs⟩),
      Finset.card_erase_of_mem h0]
    omega
  have hunion := Finset.card_union_add_card_inter L T
  rw [hLcard, hTcard] at hunion
  have hcardU := Finset.card_le_card hsubset
  rw [hBcard] at hcardU
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
  change R.card * 2 ≤ A.card - 1
  have hunion' : (L ∪ T).card + (L ∩ T).card = 2 * R.card := by omega
  omega

/-- Removing a maximum splits Schur pairs into the pairs in the smaller set and
the representations of that maximum. -/
theorem schurPairs_erase_max_union {A : Finset ℕ} {s : ℕ}
    (h0 : 0 ∈ A) (hs : s ∈ A) (hmax : ∀ x ∈ A, x ≤ s) :
    schurPairs A = schurPairs (A.erase s) ∪ representations A s := by
  ext p
  rcases p with ⟨x, y⟩
  constructor
  · intro hp
    have hp' := mem_schurPairs.mp hp
    by_cases hxy : x + y = s
    · apply Finset.mem_union.mpr (Or.inr (mem_representations.mpr ?_))
      refine ⟨hp'.1, hp'.2.1, ?_, hp'.2.2.1, hp'.2.2.2.1, ?_,
        hp'.2.2.2.2.1, hxy⟩
      · intro hx
        have hypos : 0 < y := Nat.pos_of_ne_zero hp'.2.2.2.1
        omega
      · intro hy
        have hxpos : 0 < x := Nat.pos_of_ne_zero hp'.2.1
        omega
    · apply Finset.mem_union.mpr (Or.inl (mem_schurPairs.mpr ?_))
      have hxs : x ≠ s := by
        intro hx
        have hypos : 0 < y := Nat.pos_of_ne_zero hp'.2.2.2.1
        have hle := hmax (x + y) hp'.2.2.2.2.2
        omega
      have hys : y ≠ s := by
        intro hy
        have hxpos : 0 < x := Nat.pos_of_ne_zero hp'.2.1
        have hle := hmax (x + y) hp'.2.2.2.2.2
        omega
      exact ⟨Finset.mem_erase.mpr ⟨hxs, hp'.1⟩, hp'.2.1,
        Finset.mem_erase.mpr ⟨hys, hp'.2.2.1⟩, hp'.2.2.2.1,
        hp'.2.2.2.2.1, Finset.mem_erase.mpr ⟨hxy, hp'.2.2.2.2.2⟩⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have hp' := mem_schurPairs.mp hp
      exact mem_schurPairs.mpr
        ⟨(Finset.mem_of_mem_erase hp'.1), hp'.2.1,
          (Finset.mem_of_mem_erase hp'.2.2.1), hp'.2.2.2.1,
          hp'.2.2.2.2.1, Finset.mem_of_mem_erase hp'.2.2.2.2.2⟩
    · rcases mem_representations.mp hp with
        ⟨hxA, hx0, hxs, hyA, hy0, hys, hxy, hsum⟩
      exact mem_schurPairs.mpr
        ⟨hxA, hx0, hyA, hy0, hxy, by rw [hsum]; exact hs⟩

/-- The two parts in `schurPairs_erase_max_union` are disjoint. -/
theorem disjoint_schurPairs_erase_max_representations {A : Finset ℕ} {s : ℕ} :
    Disjoint (schurPairs (A.erase s)) (representations A s) := by
  apply Finset.disjoint_left.mpr
  intro p hp hrep
  have hp' := mem_schurPairs.mp hp
  have hrep' := mem_representations.mp hrep
  have hsum := hp'.2.2.2.2.2
  rw [hrep'.2.2.2.2.2.2.2] at hsum
  exact (Finset.ne_of_mem_erase hsum) rfl

/-- Arithmetic step `T(n+1)=T(n)+(n+1)/2` for `T(n)=floor(n²/4)`. -/
theorem quarter_sq_succ (n : ℕ) :
    (n + 1) ^ 2 / 4 = n ^ 2 / 4 + (n + 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst n
    have hleft : (k + k + 1) ^ 2 / 4 = k * (k + 1) := by
      rw [show (k + k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) by ring]
      rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 (k * (k + 1)))]
      simp
    have hright : (k + k) ^ 2 / 4 = k ^ 2 := by
      rw [show (k + k) ^ 2 = 0 + 4 * k ^ 2 by ring]
      rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 (k ^ 2))]
      simp
    rw [hleft, hright]
    have hdiv : (k + k + 1) / 2 = k := by omega
    rw [hdiv]
    ring
  · subst n
    have hleft : (2 * k + 1 + 1) ^ 2 / 4 = (k + 1) ^ 2 := by
      rw [show (2 * k + 1 + 1) ^ 2 = 0 + 4 * (k + 1) ^ 2 by ring]
      rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 ((k + 1) ^ 2))]
      simp
    have hright : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
      rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) by ring]
      rw [Nat.add_div_of_dvd_left (dvd_mul_right 4 (k * (k + 1)))]
      simp
    rw [hleft, hright]
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv]
    ring

/-- `lem:schurpair`, for an arbitrary finite set of naturals containing zero. -/
theorem card_schurPairs_le (A : Finset ℕ) (h0 : 0 ∈ A) :
    (schurPairs A).card ≤ (A.card - 1) ^ 2 / 4 := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hA : A.card ≤ 1
    · have hempty : schurPairs A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hp' := mem_schurPairs.mp hp
        have hz : 0 = p.1 := Finset.card_le_one.mp hA 0 h0 p.1 hp'.1
        exact hp'.2.1 hz.symm
      rw [hempty]
      simp
    · have hApos : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hsne : A.Nonempty := ⟨0, h0⟩
      let s := A.max' hsne
      have hs : s ∈ A := Finset.max'_mem A hsne
      have hmax : ∀ x ∈ A, x ≤ s := fun x hx => Finset.le_max' A x hx
      have hs0 : s ≠ 0 := by
        intro hs0
        have hAle : A.card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          have ha' := hmax a ha
          have hb' := hmax b hb
          rw [hs0] at ha' hb'
          omega
        omega
      have h0' : 0 ∈ A.erase s := Finset.mem_erase.mpr ⟨Ne.symm hs0, h0⟩
      have hss : A.erase s ⊂ A := Finset.erase_ssubset hs
      have ih' := ih (A.erase s) hss h0'
      have hA'card : (A.erase s).card = A.card - 1 := Finset.card_erase_of_mem hs
      have hsub : (A.erase s).card - 1 = A.card - 2 := by omega
      rw [hsub] at ih'
      have hrep := card_representations_le h0 hs hs0
      have hdis := disjoint_schurPairs_erase_max_representations (A := A) (s := s)
      rw [schurPairs_erase_max_union h0 hs hmax, Finset.card_union_of_disjoint hdis]
      have hrec := quarter_sq_succ (A.card - 2)
      have hk : A.card - 2 + 1 = A.card - 1 := by omega
      rw [hk] at hrec
      omega

/-- The sharp Eliahou edge bound, without any additional hypotheses on `S`. -/
theorem card_eliahouEdges_le (S : NS) :
    S.eliahouEdges.card ≤ (S.mult - 1) ^ 2 / 4 := by
  have h := card_schurPairs_le S.apery ((S.mem_apery).2 S.isApery_zero)
  rw [S.apery_card] at h
  exact h

end NumericalSemigroup.NS
