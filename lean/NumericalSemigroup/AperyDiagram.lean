import NumericalSemigroup.Basic

/-!
# The Apéry diagram and Svoray's identity (2.2)

This file defines finite down-sets in `ℕ^d`, their boundary weights `b(x)`, and
proves the telescoping identity (2.1) and the Apéry-diagram identity (2.2) of
Svoray.
-/

namespace NumericalSemigroup

open scoped BigOperators

abbrev Vec (d : ℕ) := Fin d → ℕ

/-- The `i`-th standard basis vector in `ℕ^d`. -/
def unit {d : ℕ} (i : Fin d) : Vec d := Pi.single i 1

def shiftUp {d : ℕ} (i : Fin d) (x : Vec d) : Vec d := x + unit i
def shiftDown {d : ℕ} (i : Fin d) (x : Vec d) : Vec d := x - unit i

lemma shiftUp_apply_same {d : ℕ} (i : Fin d) (x : Vec d) :
    shiftUp i x i = x i + 1 := by
  unfold shiftUp unit
  rw [Pi.add_apply, Pi.single_eq_same]

lemma shiftUp_apply_of_ne {d : ℕ} (i j : Fin d) (x : Vec d) (h : j ≠ i) :
    shiftUp i x j = x j := by
  unfold shiftUp unit
  rw [Pi.add_apply, Pi.single_eq_of_ne h, Nat.add_zero]

lemma shiftDown_apply_same {d : ℕ} (i : Fin d) (x : Vec d) :
    shiftDown i x i = x i - 1 := by
  unfold shiftDown unit
  rw [Pi.sub_apply, Pi.single_eq_same]

lemma shiftDown_apply_of_ne {d : ℕ} (i j : Fin d) (x : Vec d) (h : j ≠ i) :
    shiftDown i x j = x j := by
  unfold shiftDown unit
  rw [Pi.sub_apply, Pi.single_eq_of_ne h, Nat.sub_zero]

lemma shiftDown_shiftUp {d : ℕ} (i : Fin d) (x : Vec d) :
    shiftDown i (shiftUp i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    rw [shiftDown_apply_same, shiftUp_apply_same, Nat.add_sub_cancel]
  · rw [shiftDown_apply_of_ne i j (shiftUp i x) h, shiftUp_apply_of_ne i j x h]

lemma shiftUp_shiftDown_of_pos {d : ℕ} (i : Fin d) (x : Vec d) (hx : 0 < x i) :
    shiftUp i (shiftDown i x) = x := by
  funext j
  by_cases h : j = i
  · subst h
    rw [shiftUp_apply_same, shiftDown_apply_same]
    exact Nat.sub_add_cancel hx
  · rw [shiftUp_apply_of_ne i j (shiftDown i x) h, shiftDown_apply_of_ne i j x h]

lemma shiftDown_le {d : ℕ} (i : Fin d) (x : Vec d) :
    ∀ j, shiftDown i x j ≤ x j := by
  intro j
  by_cases h : j = i
  · rw [h, shiftDown_apply_same]
    exact Nat.sub_le (x i) 1
  · rw [shiftDown_apply_of_ne i j x h]

/-- Boundary weight `b(x)` of a finite set `I ⊆ ℕ^d`. -/
noncomputable def boundaryWeight {d : ℕ} (I : Finset (Vec d)) (x : Vec d) : ℕ := by
  classical
  exact ∑ i : Fin d, if shiftUp i x ∉ I then (1 + x i) else 0

lemma boundaryWeight_eq_sum {d : ℕ} (I : Finset (Vec d)) (x : Vec d) :
    boundaryWeight I x =
      ∑ i : Fin d, if shiftUp i x ∉ I then (1 + x i) else 0 := by
  rfl

/-- One-coordinate telescoping identity for a finite down-set. -/
lemma telescoping_coord {d : ℕ} (I : Finset (Vec d))
    (hdown : ∀ x ∈ I, ∀ y : Vec d, (∀ j, y j ≤ x j) → y ∈ I)
    (i : Fin d) (f : Vec d → ℤ) :
    (∑ x ∈ I, ((if shiftUp i x ∉ I then (1 + x i) else 0 : ℕ) : ℤ) * f x)
      = (∑ x ∈ I, f x) +
        (∑ x ∈ I, (x i : ℤ) * (f x - f (shiftDown i x))) := by
  classical
  let S1 : Finset (Vec d) := I.filter (fun x => 0 < x i)
  let S2 : Finset (Vec d) := I.filter (fun y => shiftUp i y ∈ I)
  have hS1sub : S1 ⊆ I := fun x hx => (Finset.mem_filter.mp hx).1
  have hS2sub : S2 ⊆ I := fun y hy => (Finset.mem_filter.mp hy).1
  -- Step 1: change of variables on the second sum, restricted to positive coordinates.
  have hchange :
      (∑ x ∈ S1, (x i : ℤ) * f (shiftDown i x))
        = ∑ y ∈ S2, ((y i : ℤ) + 1) * f y := by
    refine Finset.sum_bij (fun x _ => shiftDown i x) ?_ ?_ ?_ ?_
    · intro x hx
      have hxI : x ∈ I := (Finset.mem_filter.mp hx).1
      have hxpos : 0 < x i := (Finset.mem_filter.mp hx).2
      have hyI : shiftDown i x ∈ I := by
        apply hdown x hxI (shiftDown i x)
        exact shiftDown_le i x
      apply Finset.mem_filter.mpr
      refine ⟨hyI, ?_⟩
      rw [shiftUp_shiftDown_of_pos i x hxpos]
      exact hxI
    · intro x1 hx1 x2 hx2 hEq
      have h1 : x1 i = (shiftDown i x1 i) + 1 := by
        rw [shiftDown_apply_same]
        exact (Nat.sub_add_cancel (Finset.mem_filter.mp hx1).2).symm
      have h2 : x2 i = (shiftDown i x2 i) + 1 := by
        rw [shiftDown_apply_same]
        exact (Nat.sub_add_cancel (Finset.mem_filter.mp hx2).2).symm
      funext j
      by_cases hj : j = i
      · subst hj
        rw [h1, h2, hEq]
      · rw [← shiftDown_apply_of_ne i j x1 hj, ← shiftDown_apply_of_ne i j x2 hj, hEq]
    · intro y hy
      have hyI : y ∈ I := (Finset.mem_filter.mp hy).1
      have hup : shiftUp i y ∈ I := (Finset.mem_filter.mp hy).2
      refine ⟨shiftUp i y, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨hup, ?_⟩
        rw [shiftUp_apply_same]
        exact Nat.succ_pos (y i)
      · exact shiftDown_shiftUp i y
    · intro x hx
      have hxpos : 0 < x i := (Finset.mem_filter.mp hx).2
      have hcoord : shiftDown i x i = x i - 1 := shiftDown_apply_same i x
      have hcast : ((shiftDown i x i : ℕ) : ℤ) + 1 = (x i : ℤ) := by
        rw [hcoord]
        have h : (x i - 1 : ℕ) + 1 = x i := Nat.sub_add_cancel hxpos
        rw [← Int.natCast_one, ← Int.natCast_add, h]
      rw [hcast]
  -- Step 2: the term with f(shiftDown) over I equals its restriction to S1.
  have hrestrict :
      (∑ x ∈ I, (x i : ℤ) * f (shiftDown i x))
        = ∑ x ∈ S1, (x i : ℤ) * f (shiftDown i x) := by
    apply (Finset.sum_subset hS1sub ?_).symm
    intro x hxI hxnot
    have hx0 : x i = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      exact hxnot (Finset.mem_filter.mpr ⟨hxI, hpos⟩)
    rw [hx0]
    exact Int.zero_mul _
  -- Step 3: split the main sum by the condition `shiftUp i x ∈ I`.
  have hsplit :
      (∑ x ∈ I, ((1 : ℤ) + (x i : ℤ)) * f x)
        = (∑ x ∈ S2, ((1 : ℤ) + (x i : ℤ)) * f x)
          + ∑ x ∈ I.filter (fun x => shiftUp i x ∉ I),
              ((1 : ℤ) + (x i : ℤ)) * f x := by
    have h := Finset.sum_filter_add_sum_filter_not (s := I)
      (p := fun x => shiftUp i x ∈ I)
      (f := fun x => ((1 : ℤ) + (x i : ℤ)) * f x)
    -- h : sum over filter p + sum over filter not p = sum over I
    exact h.symm
  -- Step 4: rewrite the left-hand side.
  have hlhs :
      (∑ x ∈ I, ((if shiftUp i x ∉ I then (1 + x i) else 0 : ℕ) : ℤ) * f x)
        = ∑ x ∈ I.filter (fun x => shiftUp i x ∉ I),
            ((1 : ℤ) + (x i : ℤ)) * f x := by
    have hterm :
        (∑ x ∈ I, ((if shiftUp i x ∉ I then (1 + x i) else 0 : ℕ) : ℤ) * f x)
          = ∑ x ∈ I, if shiftUp i x ∉ I then ((1 : ℤ) + (x i : ℤ)) * f x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxnot : shiftUp i x ∉ I
      · rw [if_pos hxnot, if_pos hxnot, Int.natCast_add, Int.natCast_one]
      · rw [if_neg hxnot, if_neg hxnot, Int.natCast_zero, Int.zero_mul]
    rw [hterm, ← Finset.sum_filter]
  -- Step 5: assemble.
  rw [hlhs]
  have hmul :
      (∑ x ∈ I, (x i : ℤ) * (f x - f (shiftDown i x)))
        = (∑ x ∈ I, (x i : ℤ) * f x)
          - ∑ x ∈ I, (x i : ℤ) * f (shiftDown i x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact Int.mul_sub (x i : ℤ) (f x) (f (shiftDown i x))
  rw [hmul, hrestrict, hchange]
  -- remaining arithmetic identity in ℤ
  have hsum1 :
      (∑ x ∈ I, f x) + (∑ x ∈ I, (x i : ℤ) * f x)
        = ∑ x ∈ I, ((1 : ℤ) + (x i : ℤ)) * f x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hS2rewrite :
      (∑ x ∈ S2, ((1 : ℤ) + (x i : ℤ)) * f x)
        = ∑ y ∈ S2, ((y i : ℤ) + 1) * f y := by
    apply Finset.sum_congr rfl
    intro y hy
    ring
  have hgoal :
      (∑ x ∈ I, f x) + ((∑ x ∈ I, (x i : ℤ) * f x)
          - ∑ y ∈ S2, ((y i : ℤ) + 1) * f y)
        = (∑ x ∈ I, ((1 : ℤ) + (x i : ℤ)) * f x)
          - ∑ y ∈ S2, ((y i : ℤ) + 1) * f y := by
    rw [← add_sub_assoc, hsum1]
  rw [hgoal, hsplit, hS2rewrite]
  ring

/-- Telescoping identity (2.1) of Svoray for every finite down-set `I ⊆ ℕ^d`. -/
theorem downset_telescoping {d : ℕ} (I : Finset (Vec d))
    (hdown : ∀ x ∈ I, ∀ y : Vec d, (∀ j, y j ≤ x j) → y ∈ I)
    (f : Vec d → ℤ) :
    (∑ x ∈ I, (boundaryWeight I x : ℤ) * f x)
      = (d : ℤ) * (∑ x ∈ I, f x)
        + ∑ x ∈ I, ∑ i : Fin d, (x i : ℤ) * (f x - f (shiftDown i x)) := by
  classical
  -- Apply the one-coordinate identity for each coordinate and sum.
  have hcoord := fun i : Fin d => telescoping_coord I hdown i f
  have hleft :
      (∑ x ∈ I, (boundaryWeight I x : ℤ) * f x)
        = ∑ i : Fin d,
            ∑ x ∈ I, ((if shiftUp i x ∉ I then (1 + x i) else 0 : ℕ) : ℤ) * f x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    unfold boundaryWeight
    rw [Nat.cast_sum, Finset.sum_mul]
  rw [hleft]
  -- sum each coordinate identity
  have hsum_coords :
      (∑ i : Fin d,
          ∑ x ∈ I, ((if shiftUp i x ∉ I then (1 + x i) else 0 : ℕ) : ℤ) * f x)
        = ∑ i : Fin d,
          ((∑ x ∈ I, f x)
            + ∑ x ∈ I, (x i : ℤ) * (f x - f (shiftDown i x))) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hcoord i
  rw [hsum_coords]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
  · rw [Finset.sum_comm]

/-! ## Weights and Apéry diagrams -/

/-- The weight of a vector `x ∈ ℕ^d` with respect to generators `p`. -/
noncomputable def weight {d : ℕ} (p : Fin d → ℕ) (x : Vec d) : ℕ :=
  ∑ i : Fin d, x i * p i

lemma weight_shiftDown {d : ℕ} (p : Fin d → ℕ) (i : Fin d) (x : Vec d)
    (hx : 0 < x i) :
    (weight p x : ℤ) - (weight p (shiftDown i x) : ℤ) = (p i : ℤ) := by
  unfold weight
  rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin d,
      (x j * p j : ℤ) - ((shiftDown i x j) * p j : ℤ) =
        if j = i then (p i : ℤ) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [shiftDown_apply_same, if_pos rfl]
      have hxne : x j ≠ 0 := Nat.ne_of_gt hx
      have hnat : (x j - 1) * p j + p j = x j * p j := by
        rcases Nat.exists_eq_succ_of_ne_zero hxne with ⟨k, hk⟩
        rw [hk, Nat.succ_sub_one, Nat.succ_mul]
      have hInt : (((x j - 1) * p j : ℕ) : ℤ) + (p j : ℤ) = ((x j * p j : ℕ) : ℤ) := by
        exact_mod_cast hnat
      exact sub_eq_of_eq_add' hInt.symm
    · rw [shiftDown_apply_of_ne i j x hj, if_neg hj]
      exact sub_self _
  calc
    (∑ j : Fin d, ((x j * p j : ℤ) - ((shiftDown i x j) * p j : ℤ)))
        = ∑ j : Fin d, if j = i then (p i : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm j
    _ = (p i : ℤ) := by
          rw [Finset.sum_ite_eq' Finset.univ i (fun _ => (p i : ℤ))]
          rw [if_pos (Finset.mem_univ i)]

lemma weight_cast_sum {d : ℕ} (p : Fin d → ℕ) (x : Vec d) :
    (weight p x : ℤ) = ∑ i : Fin d, (x i : ℤ) * (p i : ℤ) := by
  unfold weight
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_mul]

/-- An Apéry diagram for `S`: a finite down-set `I ⊆ ℕ^d` whose weights
biject onto `Ap(S,m)`. -/
structure AperyDiagram (S : NS) where
  d : ℕ
  gen : Fin d → ℕ
  gen_injective : Function.Injective gen
  gen_image : Finset.univ.image gen = S.primitives.erase S.mult
  I : Finset (Vec d)
  down : ∀ x ∈ I, ∀ y : Vec d, (∀ i, y i ≤ x i) → y ∈ I
  weight_mem : ∀ x ∈ I, weight gen x ∈ S.apery
  weight_surj : ∀ a ∈ S.apery, ∃ x ∈ I, weight gen x = a
  weight_injective : ∀ x ∈ I, ∀ y ∈ I, weight gen x = weight gen y → x = y

namespace AperyDiagram

variable {S : NS} (D : AperyDiagram S)

lemma mem_weight_apery {x : Vec D.d} (hx : x ∈ D.I) :
    weight D.gen x ∈ S.apery :=
  D.weight_mem x hx

lemma exists_weight_eq {a : ℕ} (ha : a ∈ S.apery) :
    ∃ x ∈ D.I, weight D.gen x = a :=
  D.weight_surj a ha

lemma weight_inj {x y : Vec D.d} (hx : x ∈ D.I) (hy : y ∈ D.I)
    (h : weight D.gen x = weight D.gen y) : x = y :=
  D.weight_injective x hx y hy h

/-- Reindex a sum over `I` by the weight map onto the Apéry set. -/
lemma sum_I_weight (g : ℕ → ℤ) :
    (∑ x ∈ D.I, g (weight D.gen x)) = ∑ a ∈ S.apery, g a := by
  refine Finset.sum_bij (fun x _ => weight D.gen x) ?_ ?_ ?_ ?_
  · intro x hx
    exact D.weight_mem x hx
  · intro x hx y hy hxy
    exact D.weight_injective x hx y hy hxy
  · intro a ha
    rcases D.weight_surj a ha with ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro x hx
    rfl

lemma I_card_eq_mult : D.I.card = S.mult := by
  calc
    D.I.card = S.apery.card := by
      refine Finset.card_bij (fun x _ => weight D.gen x) ?_ ?_ ?_
      · intro x hx
        exact D.weight_mem x hx
      · intro x hx y hy hxy
        exact D.weight_injective x hx y hy hxy
      · intro a ha
        rcases D.weight_surj a ha with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    _ = S.mult := S.apery_card

lemma mult_mem_primitives_aux (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  have hsum : S.mult + S.mult ≤ y + z := Nat.add_le_add hyge hzge
  rw [← heq] at hsum
  have hlt : S.mult < S.mult + S.mult := Nat.lt_add_of_pos_right S.mult_pos
  exact (Nat.not_lt_of_ge hsum) hlt

lemma d_add_one_eq_embeddingDim : D.d + 1 = S.embeddingDim := by
  have hmprim : S.mult ∈ S.primitives :=
    (S.mem_primitives).2 (AperyDiagram.mult_mem_primitives_aux S)
  have himg := D.gen_image
  have hcard : D.d = (S.primitives.erase S.mult).card := by
    rw [← himg, Finset.card_image_of_injective Finset.univ D.gen_injective]
    rw [Finset.card_univ, Fintype.card_fin]
  have herase := Finset.card_erase_add_one (s := S.primitives) (a := S.mult) hmprim
  change D.d + 1 = S.primitives.card
  rw [hcard]
  exact herase

end AperyDiagram

/-! ## Counting the left part via Apéry depths -/

lemma aperyRep_dvd_sub {S : NS} {x : ℕ} (hx : x ∈ S) :
    S.mult ∣ x - S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ := by
  let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  have hle : S.aperyRep r ≤ x := S.aperyRep_le r hx rfl
  have hmod_eq : x % S.mult = (S.aperyRep r) % S.mult := by
    rw [S.aperyRep_mod r]
  exact (Nat.modEq_iff_dvd' hle).1
    (show S.aperyRep r ≡ x [MOD S.mult] from hmod_eq.symm)

lemma eq_aperyRep_add_mul {S : NS} {x : ℕ} (hx : x ∈ S) :
    x = S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
        + ((x - S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩) / S.mult) * S.mult := by
  let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  have hle : S.aperyRep r ≤ x := S.aperyRep_le r hx rfl
  have hdvd := aperyRep_dvd_sub hx
  rw [Nat.div_mul_cancel hdvd]
  exact (Nat.add_sub_cancel' hle).symm

lemma aperyRep_eq_of_mem_apery {S : NS} {a : ℕ} (ha : a ∈ S.apery) :
    S.aperyRep ⟨a % S.mult, Nat.mod_lt a S.mult_pos⟩ = a := by
  have h := S.eq_aperyRep_of_mem_apery ha
  exact h.symm

/-- `|L| = Σ_{a ∈ Ap(S,m)} ⌊(M-a)/m⌋`, with `M = F + m`. -/
theorem L_card_eq_sum_depth (S : NS) :
    S.L.card = ∑ a ∈ S.apery, (S.frob + S.mult - a) / S.mult := by
  classical
  let M := S.frob + S.mult
  let T : Finset (Sigma fun _ : ℕ => ℕ) :=
    S.apery.sigma (fun a => Finset.range ((M - a) / S.mult))
  have hcard : S.L.card = T.card := by
    refine Finset.card_bij
      (fun x _ =>
        let a := S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
        ⟨a, (x - a) / S.mult⟩) ?_ ?_ ?_
    · -- membership
      intro x hx
      have hxL := (S.mem_L).1 hx
      have hxS : x ∈ S := hxL.1
      have hxlt : x < S.conductor := hxL.2
      let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
      let a := S.aperyRep r
      have ha : a ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
      have hxeq : x = a + ((x - a) / S.mult) * S.mult :=
        eq_aperyRep_add_mul hxS
      have hxF : x ≤ S.frob := Nat.le_of_lt_succ hxlt
      have hxM : x ≤ M - S.mult := by
        change x ≤ (S.frob + S.mult) - S.mult
        rw [Nat.add_sub_cancel]
        exact hxF
      have hsum_m : x + S.mult ≤ M := by
        have h := Nat.add_le_add_right hxM S.mult
        have h' : M - S.mult + S.mult = M :=
          Nat.sub_add_cancel (Nat.le_add_left S.mult S.frob)
        rw [h'] at h
        exact h
      have hsum : a + (((x - a) / S.mult) + 1) * S.mult ≤ M := by
        rw [Nat.succ_mul, ← Nat.add_assoc, ← hxeq]
        exact hsum_m
      have hle_div : ((x - a) / S.mult) + 1 ≤ (M - a) / S.mult := by
        apply (Nat.le_div_iff_mul_le S.mult_pos).2
        exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hsum)
      have hlt_div : (x - a) / S.mult < (M - a) / S.mult :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle_div
      exact Finset.mem_sigma.mpr ⟨ha, Finset.mem_range.mpr hlt_div⟩
    · -- injectivity
      intro x1 hx1 x2 hx2 hEq
      let r1 : Fin S.mult := ⟨x1 % S.mult, Nat.mod_lt x1 S.mult_pos⟩
      let r2 : Fin S.mult := ⟨x2 % S.mult, Nat.mod_lt x2 S.mult_pos⟩
      let a1 := S.aperyRep r1
      let a2 := S.aperyRep r2
      have haeq : a1 = a2 := congrArg Sigma.fst hEq
      have hkeq : (x1 - a1) / S.mult = (x2 - a2) / S.mult :=
        congrArg Sigma.snd hEq
      have hx1S : x1 ∈ S := ((S.mem_L).1 hx1).1
      have hx2S : x2 ∈ S := ((S.mem_L).1 hx2).1
      have he1 : x1 = a1 + ((x1 - a1) / S.mult) * S.mult :=
        eq_aperyRep_add_mul hx1S
      have he2 : x2 = a2 + ((x2 - a2) / S.mult) * S.mult :=
        eq_aperyRep_add_mul hx2S
      have hkeq' : (x1 - a2) / S.mult = (x2 - a2) / S.mult := by
        rw [haeq] at hkeq
        exact hkeq
      rw [he1, he2, haeq, hkeq']
    · -- surjectivity
      intro b hb
      rcases b with ⟨a, k⟩
      have hb' := Finset.mem_sigma.mp hb
      have ha : a ∈ S.apery := hb'.1
      have hk : k < (M - a) / S.mult := Finset.mem_range.mp hb'.2
      let x := a + k * S.mult
      have haS : a ∈ S := ((S.mem_apery).1 ha).1
      have hxS : x ∈ S := S.add_mem haS (S.mul_mult_mem k)
      have hle_div : k + 1 ≤ (M - a) / S.mult := Nat.succ_le_of_lt hk
      have hmul_le : (k + 1) * S.mult ≤ M - a :=
        (Nat.le_div_iff_mul_le S.mult_pos).1 hle_div
      have hsum_le : a + (k + 1) * S.mult ≤ M := by
        have h := Nat.add_le_add_left hmul_le a
        have h' : a + (M - a) = M :=
          Nat.add_sub_cancel' (S.apery_le_frob_add_mult ha)
        rw [h'] at h
        exact h
      have hxF : x ≤ S.frob := by
        have h1 : (a + k * S.mult) + S.mult ≤ S.frob + S.mult := by
          have h2 : a + (k + 1) * S.mult = (a + k * S.mult) + S.mult := by
            rw [Nat.succ_mul, Nat.add_assoc]
          rw [← h2]
          exact hsum_le
        exact Nat.le_of_add_le_add_right h1
      have hxlt : x < S.conductor := by
        change x < S.frob + 1
        exact Nat.lt_succ_of_le hxF
      have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxS, hxlt⟩
      refine ⟨x, hxL, ?_⟩
      -- the pair maps back to (a,k)
      have hxmod : x % S.mult = a % S.mult := by
        change (a + k * S.mult) % S.mult = a % S.mult
        rw [Nat.mul_comm k S.mult, Nat.add_mul_mod_self_left]
      have hr : S.aperyRep ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩ = a := by
        let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
        have hre : r = ⟨a % S.mult, Nat.mod_lt a S.mult_pos⟩ := Fin.ext hxmod
        change S.aperyRep r = a
        rw [hre]
        exact aperyRep_eq_of_mem_apery ha
      refine Sigma.ext ?_ ?_
      · -- first component
        dsimp only
        exact hr
      · -- second component
        apply heq_of_eq
        dsimp only
        have hxsub : x - a = k * S.mult := by
          change a + k * S.mult - a = k * S.mult
          exact Nat.add_sub_cancel_left a (k * S.mult)
        rw [hr, hxsub, Nat.mul_comm k S.mult]
        exact Nat.mul_div_right k S.mult_pos
  · rw [hcard]
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.card_range]

/-- The map `r ↦ (M - aperyRep r) mod m` is a permutation of the residues mod `m`. -/
lemma residue_map_injective (S : NS) :
    Function.Injective
      (fun r : Fin S.mult =>
        (⟨(S.frob + S.mult - S.aperyRep r) % S.mult,
          Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult)) := by
  intro r s hrs
  let M := S.frob + S.mult
  let ar := S.aperyRep r
  let as_ := S.aperyRep s
  have hmod : (M - ar) % S.mult = (M - as_) % S.mult := by
    exact congrArg Fin.val hrs
  have har_le : ar ≤ M := S.apery_le_frob_add_mult ((S.mem_apery).2 (S.aperyRep_apery r))
  have has_le : as_ ≤ M := S.apery_le_frob_add_mult ((S.mem_apery).2 (S.aperyRep_apery s))
  have hMr : (M - ar) + ar = M := Nat.sub_add_cancel har_le
  have hMs : (M - as_) + as_ = M := Nat.sub_add_cancel has_le
  have hmodEq : (M - ar) ≡ (M - as_) [MOD S.mult] := hmod
  have h1 : M ≡ (M - as_) + ar [MOD S.mult] := by
    calc
      M = (M - ar) + ar := hMr.symm
      _ ≡ (M - as_) + ar [MOD S.mult] := Nat.ModEq.add_right ar hmodEq
  have h2 : (M - as_) + as_ ≡ M [MOD S.mult] := by
    rw [hMs]
  have h3 : (M - as_) + ar ≡ (M - as_) + as_ [MOD S.mult] :=
    Nat.ModEq.symm (Nat.ModEq.trans h2 h1)
  have h4 : ar ≡ as_ [MOD S.mult] :=
    Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := S.mult) (M - as_)) h3
  have hmods : ar % S.mult = as_ % S.mult := h4
  have hr : ar % S.mult = r.1 := S.aperyRep_mod r
  have hs : as_ % S.mult = s.1 := S.aperyRep_mod s
  apply Fin.ext
  rw [← hr, ← hs]
  exact hmods

/-- Sum of the residues `(M - a) mod m` over the Apéry set is `m(m-1)/2`. -/
theorem sum_apery_complement_residues (S : NS) :
    (∑ a ∈ S.apery, (S.frob + S.mult - a) % S.mult)
      = S.mult * (S.mult - 1) / 2 := by
  classical
  let g : ℕ → ℕ := fun a => (S.frob + S.mult - a) % S.mult
  -- reindex the Apéry sum over Fin m
  have hreindex : (∑ r : Fin S.mult, g (S.aperyRep r))
      = ∑ a ∈ S.apery, g a := by
    refine Finset.sum_bij (fun r _ => S.aperyRep r) ?_ ?_ ?_ ?_
    · intro r hr
      exact (S.mem_apery).2 (S.aperyRep_apery r)
    · intro r1 _ r2 _ h
      apply Fin.ext
      rw [← S.aperyRep_mod r1, h, S.aperyRep_mod r2]
    · intro a ha
      let r : Fin S.mult := ⟨a % S.mult, Nat.mod_lt a S.mult_pos⟩
      exact ⟨r, Finset.mem_univ r, aperyRep_eq_of_mem_apery ha⟩
    · intro r hr
      rfl
  let φ : Fin S.mult → Fin S.mult := fun r =>
    ⟨(S.frob + S.mult - S.aperyRep r) % S.mult,
      Nat.mod_lt _ S.mult_pos⟩
  have hφinj : Function.Injective φ := residue_map_injective S
  let e : Fin S.mult ≃ Fin S.mult := Equiv.ofBijective φ
    ((Finite.injective_iff_bijective).mp hφinj)
  have hperm : (∑ r : Fin S.mult, g (S.aperyRep r))
      = ∑ r : Fin S.mult, (φ r).1 := by
    apply Finset.sum_congr rfl
    intro r hr
    rfl
  have hsum_perm : (∑ r : Fin S.mult, (φ r).1) = ∑ r : Fin S.mult, (r : ℕ) := by
    have h := Equiv.sum_comp e (fun r : Fin S.mult => (r : ℕ))
    -- h : sum over r of e r = sum over r of r
    exact h
  have hsum_fin : (∑ r : Fin S.mult, (r : ℕ))
      = ∑ i ∈ Finset.range S.mult, i := by
    exact (Finset.sum_range (fun i : ℕ => i)).symm
  calc
    (∑ a ∈ S.apery, g a) = ∑ r : Fin S.mult, g (S.aperyRep r) := hreindex.symm
    _ = ∑ r : Fin S.mult, (φ r).1 := hperm
    _ = ∑ r : Fin S.mult, (r : ℕ) := hsum_perm
    _ = ∑ i ∈ Finset.range S.mult, i := hsum_fin
    _ = S.mult * (S.mult - 1) / 2 := Finset.sum_range_id S.mult

/-! ## Consequences of telescoping -/

lemma sum_boundaryWeight (D : AperyDiagram S) :
    (∑ x ∈ D.I, (boundaryWeight D.I x : ℤ)) =
      (D.d : ℤ) * (S.mult : ℤ) := by
  have h := downset_telescoping D.I D.down (fun _ : Vec D.d => (1 : ℤ))
  have hzero : ∀ x ∈ D.I,
      (∑ i : Fin D.d, (x i : ℤ) * ((1 : ℤ) - (1 : ℤ))) = 0 := by
    intro x hx
    apply Finset.sum_eq_zero
    intro i hi
    rw [sub_self, mul_zero]
  have hleft : (∑ x ∈ D.I, (boundaryWeight D.I x : ℤ)) =
      ∑ x ∈ D.I, (boundaryWeight D.I x : ℤ) * (1 : ℤ) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_one]
  rw [hleft, h]
  have hsumzero : (∑ x ∈ D.I,
      ∑ i : Fin D.d, (x i : ℤ) * ((1 : ℤ) - (1 : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact hzero x hx
  rw [hsumzero, add_zero]
  have hones : (∑ x ∈ D.I, (1 : ℤ)) = (D.I.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hones, D.I_card_eq_mult]

lemma sum_boundaryWeight_weight (D : AperyDiagram S) :
    (∑ x ∈ D.I, (boundaryWeight D.I x : ℤ) * (weight D.gen x : ℤ)) =
      ((D.d : ℤ) + 1) * (∑ x ∈ D.I, (weight D.gen x : ℤ)) := by
  have h := downset_telescoping D.I D.down
    (fun x : Vec D.d => (weight D.gen x : ℤ))
  have hinner : ∀ x ∈ D.I,
      (∑ i : Fin D.d,
        (x i : ℤ) * ((weight D.gen x : ℤ) - (weight D.gen (shiftDown i x) : ℤ)))
      = (weight D.gen x : ℤ) := by
    intro x hx
    have hterm : ∀ i : Fin D.d,
        (x i : ℤ) * ((weight D.gen x : ℤ) - (weight D.gen (shiftDown i x) : ℤ))
          = (x i : ℤ) * (D.gen i : ℤ) := by
      intro i
      by_cases hpos : 0 < x i
      · rw [weight_shiftDown D.gen i x hpos]
      · have hxi0 : x i = 0 := Nat.eq_zero_of_not_pos hpos
        have hshift : shiftDown i x = x := by
          funext j
          by_cases hj : j = i
          · rw [hj, shiftDown_apply_same, hxi0]
          · rw [shiftDown_apply_of_ne i j x hj]
        rw [hshift, hxi0, Int.natCast_zero, Int.zero_mul, Int.zero_mul]
    calc
      (∑ i : Fin D.d,
        (x i : ℤ) * ((weight D.gen x : ℤ) - (weight D.gen (shiftDown i x) : ℤ)))
          = ∑ i : Fin D.d, (x i : ℤ) * (D.gen i : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hterm i
      _ = (weight D.gen x : ℤ) := (weight_cast_sum D.gen x).symm
  rw [h]
  rw [Finset.sum_congr rfl (fun x hx => hinner x hx)]
  ring

lemma sum_depth_I (D : AperyDiagram S) :
    (∑ x ∈ D.I,
      (((S.frob + S.mult - weight D.gen x) / S.mult : ℕ) : ℤ))
      = (S.L.card : ℤ) := by
  calc
    (∑ x ∈ D.I,
      (((S.frob + S.mult - weight D.gen x) / S.mult : ℕ) : ℤ))
        = ∑ a ∈ S.apery,
            (((S.frob + S.mult - a) / S.mult : ℕ) : ℤ) :=
          D.sum_I_weight (fun a => (((S.frob + S.mult - a) / S.mult : ℕ) : ℤ))
    _ = (((∑ a ∈ S.apery, (S.frob + S.mult - a) / S.mult : ℕ)) : ℤ) :=
          (Nat.cast_sum _ _).symm
    _ = (S.L.card : ℤ) := by
          rw [← L_card_eq_sum_depth S]

lemma sum_residue_I (D : AperyDiagram S) :
    (∑ x ∈ D.I,
      (((S.frob + S.mult - weight D.gen x) % S.mult : ℕ) : ℤ))
      = (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ) := by
  calc
    (∑ x ∈ D.I,
      (((S.frob + S.mult - weight D.gen x) % S.mult : ℕ) : ℤ))
        = ∑ a ∈ S.apery,
            (((S.frob + S.mult - a) % S.mult : ℕ) : ℤ) :=
          D.sum_I_weight (fun a => (((S.frob + S.mult - a) % S.mult : ℕ) : ℤ))
    _ = (((∑ a ∈ S.apery, (S.frob + S.mult - a) % S.mult : ℕ)) : ℤ) :=
          (Nat.cast_sum _ _).symm
    _ = (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ) := by
          rw [sum_apery_complement_residues S]

lemma two_mul_half_pred (m : ℕ) (hm : 0 < m) :
    (2 : ℤ) * (((m * (m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have heven : 2 ∣ m * (m - 1) :=
    (even_iff_two_dvd).mp (Nat.even_mul_pred_self m)
  have hnat : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven
  have hInt := congrArg (fun n : ℕ => (n : ℤ)) hnat
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pred hm] at hInt
  exact hInt

/-- Integer form of the depth count:
`2 m |L| + 2 Σ w(x) + m(m-1) = 2 m M`. -/
theorem depth_relation_int (D : AperyDiagram S) :
    (2 : ℤ) * (S.mult : ℤ) * (S.L.card : ℤ)
      + 2 * (∑ x ∈ D.I, (weight D.gen x : ℤ))
      + (S.mult : ℤ) * ((S.mult : ℤ) - 1)
      = 2 * (S.mult : ℤ) * ((S.frob + S.mult : ℕ) : ℤ) := by
  let M : ℕ := S.frob + S.mult
  have hLeft :
      (∑ a ∈ S.apery, ((M - a : ℕ) : ℤ))
        = (S.mult : ℤ) * (M : ℤ)
            - ∑ x ∈ D.I, (weight D.gen x : ℤ) := by
    have hsub : ∀ a ∈ S.apery, ((M - a : ℕ) : ℤ) = (M : ℤ) - (a : ℤ) := by
      intro a ha
      exact Nat.cast_sub (S.apery_le_frob_add_mult ha)
    calc
      (∑ a ∈ S.apery, ((M - a : ℕ) : ℤ))
          = ∑ a ∈ S.apery, ((M : ℤ) - (a : ℤ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            exact hsub a ha
      _ = (∑ a ∈ S.apery, (M : ℤ)) - ∑ a ∈ S.apery, (a : ℤ) :=
            Finset.sum_sub_distrib _ _
      _ = (S.mult : ℤ) * (M : ℤ) - ∑ a ∈ S.apery, (a : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, S.apery_card]
      _ = (S.mult : ℤ) * (M : ℤ)
            - ∑ x ∈ D.I, (weight D.gen x : ℤ) := by
            rw [← D.sum_I_weight (fun a : ℕ => (a : ℤ))]
  have hRight :
      (∑ a ∈ S.apery, ((M - a : ℕ) : ℤ))
        = (S.mult : ℤ) * (S.L.card : ℤ)
            + (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ) := by
    have hdiv : ∀ a ∈ S.apery,
        ((M - a : ℕ) : ℤ)
          = (S.mult : ℤ) * (((M - a) / S.mult : ℕ) : ℤ)
              + (((M - a) % S.mult : ℕ) : ℤ) := by
      intro a ha
      have hn := Nat.div_add_mod (M - a) S.mult
      have hz := congrArg (fun n : ℕ => (n : ℤ)) hn
      rw [Nat.cast_add, Nat.cast_mul] at hz
      exact hz.symm
    calc
      (∑ a ∈ S.apery, ((M - a : ℕ) : ℤ))
          = ∑ a ∈ S.apery,
              ((S.mult : ℤ) * (((M - a) / S.mult : ℕ) : ℤ)
                + (((M - a) % S.mult : ℕ) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            exact hdiv a ha
      _ = (S.mult : ℤ) * (∑ a ∈ S.apery, (((M - a) / S.mult : ℕ) : ℤ))
            + ∑ a ∈ S.apery, (((M - a) % S.mult : ℕ) : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (S.mult : ℤ) * (∑ x ∈ D.I,
              (((M - weight D.gen x) / S.mult : ℕ) : ℤ))
            + ∑ x ∈ D.I,
              (((M - weight D.gen x) % S.mult : ℕ) : ℤ) := by
            rw [D.sum_I_weight (fun a => (((M - a) / S.mult : ℕ) : ℤ)),
                D.sum_I_weight (fun a => (((M - a) % S.mult : ℕ) : ℤ))]
      _ = (S.mult : ℤ) * (S.L.card : ℤ)
            + (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ) := by
            rw [sum_depth_I D, sum_residue_I D]
  have hEq : (S.mult : ℤ) * (M : ℤ) - ∑ x ∈ D.I, (weight D.gen x : ℤ)
      = (S.mult : ℤ) * (S.L.card : ℤ)
        + (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ) := by
    rw [← hLeft, hRight]
  have h2 : (2 : ℤ) * (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ)
      = (S.mult : ℤ) * ((S.mult : ℤ) - 1) :=
    two_mul_half_pred S.mult S.mult_pos
  calc
    (2 : ℤ) * (S.mult : ℤ) * (S.L.card : ℤ)
        + 2 * (∑ x ∈ D.I, (weight D.gen x : ℤ))
        + (S.mult : ℤ) * ((S.mult : ℤ) - 1)
        = 2 * ((S.mult : ℤ) * (S.L.card : ℤ))
            + 2 * (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ)
            + 2 * (∑ x ∈ D.I, (weight D.gen x : ℤ)) := by
          rw [h2]
          ring
    _ = 2 * ((S.mult : ℤ) * (S.L.card : ℤ)
              + (((S.mult * (S.mult - 1) / 2 : ℕ)) : ℤ))
            + 2 * (∑ x ∈ D.I, (weight D.gen x : ℤ)) := by
          ring
    _ = 2 * ((S.mult : ℤ) * (M : ℤ)) := by
          rw [← hEq]
          ring
    _ = 2 * (S.mult : ℤ) * (M : ℤ) := by ring

/-- Svoray's Apéry-diagram identity (2.2):
`W = (1/m) Σ_x b(x)(M - w(x)) - (d-1)(m-1)/2`, where `d = e - 1` and
`M = c + m - 1 = F + m`. -/
theorem svoray_identity (D : AperyDiagram S) :
    (S.W : ℚ) =
      (1 / (S.mult : ℚ)) *
          (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) *
            (((S.conductor + S.mult - 1 : ℕ) : ℚ) - (weight D.gen x : ℚ)))
        - ((D.d : ℚ) - 1) * ((S.mult : ℚ) - 1) / 2 := by
  classical
  let m : ℚ := (S.mult : ℚ)
  let M : ℕ := S.frob + S.mult
  have hmQ : m ≠ 0 := by
    change (S.mult : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt S.mult_pos)
  have hM : S.conductor + S.mult - 1 = M := by
    unfold M
    exact S.conductor_add_mult_sub_one
  have hdepthQ :
      (2 : ℚ) * m * (S.L.card : ℚ)
        + 2 * (∑ x ∈ D.I, (weight D.gen x : ℚ))
        + m * (m - 1)
        = 2 * m * (M : ℚ) := by
    have h := depth_relation_int D
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    -- cast the integer identity to ℚ
    have hcast :
        (((2 : ℤ) * (S.mult : ℤ) * (S.L.card : ℤ)
          + 2 * (∑ x ∈ D.I, (weight D.gen x : ℤ))
          + (S.mult : ℤ) * ((S.mult : ℤ) - 1) : ℤ) : ℚ)
        = ((2 * (S.mult : ℤ) * ((M : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [h]
    -- rewrite casts
    have hleftcast :
        (((2 : ℤ) * (S.mult : ℤ) * (S.L.card : ℤ)
          + 2 * (∑ x ∈ D.I, (weight D.gen x : ℤ))
          + (S.mult : ℤ) * ((S.mult : ℤ) - 1) : ℤ) : ℚ)
        = (2 : ℚ) * m * (S.L.card : ℚ)
          + 2 * (∑ x ∈ D.I, (weight D.gen x : ℚ))
          + m * (m - 1) := by
      push_cast
      ring
    have hrightcast :
        (((2 * (S.mult : ℤ) * ((M : ℕ) : ℤ) : ℤ) : ℚ))
          = 2 * m * (M : ℚ) := by
      push_cast
      ring
    rw [hleftcast, hrightcast] at hcast
    exact hcast
  let Bsum : ℚ := ∑ x ∈ D.I, (boundaryWeight D.I x : ℚ)
  let Wsum : ℚ := ∑ x ∈ D.I, (weight D.gen x : ℚ)
  have hBsum : Bsum = (D.d : ℚ) * m := by
    have h := sum_boundaryWeight D
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at h'
    exact h'
  have hBWsum :
      (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) * (weight D.gen x : ℚ))
        = ((D.d : ℚ) + 1) * Wsum := by
    have h := sum_boundaryWeight_weight D
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at h'
    exact h'
  have hExpand :
      (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) *
        (((S.conductor + S.mult - 1 : ℕ) : ℚ) - (weight D.gen x : ℚ)))
        = (M : ℚ) * ((D.d : ℚ) * m) - ((D.d : ℚ) + 1) * Wsum := by
    rw [hM]
    calc
      (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) *
          ((M : ℚ) - (weight D.gen x : ℚ)))
          = ∑ x ∈ D.I, ((boundaryWeight D.I x : ℚ) * (M : ℚ)
              - (boundaryWeight D.I x : ℚ) * (weight D.gen x : ℚ)) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) * (M : ℚ))
            - ∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) * (weight D.gen x : ℚ) :=
            Finset.sum_sub_distrib _ _
      _ = (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ)) * (M : ℚ)
            - ∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) * (weight D.gen x : ℚ) := by
            rw [Finset.sum_mul]
      _ = ((D.d : ℚ) * m) * (M : ℚ) - ((D.d : ℚ) + 1) * Wsum := by
            change Bsum * (M : ℚ)
              - (∑ x ∈ D.I, (boundaryWeight D.I x : ℚ) * (weight D.gen x : ℚ)) = _
            rw [hBsum, hBWsum]
      _ = (M : ℚ) * ((D.d : ℚ) * m) - ((D.d : ℚ) + 1) * Wsum := by
            ring
  have hLrel : (S.L.card : ℚ) = (M : ℚ) - Wsum / m - (m - 1) / 2 := by
    have h2m : (2 : ℚ) * m ≠ 0 := mul_ne_zero (by norm_num) hmQ
    apply mul_left_cancel₀ h2m
    calc
      ((2 : ℚ) * m) * (S.L.card : ℚ)
          = 2 * m * (M : ℚ) - 2 * Wsum - m * (m - 1) := by
            rw [← hdepthQ]
            ring
      _ = ((2 : ℚ) * m) * ((M : ℚ) - Wsum / m - (m - 1) / 2) := by
            field_simp [hmQ]
  have he : S.embeddingDim = D.d + 1 := D.d_add_one_eq_embeddingDim.symm
  have hcQ : (S.conductor : ℚ) = (M : ℚ) - m + 1 := by
    have hc : S.conductor = M - S.mult + 1 := by
      unfold M
      rw [Nat.add_sub_cancel]
      rfl
    have hle : S.mult ≤ M := by
      unfold M
      exact Nat.le_add_left S.mult S.frob
    have hcCast := congrArg (fun n : ℕ => (n : ℚ)) hc
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle] at hcCast
    exact hcCast
  unfold NS.W
  rw [he]
  push_cast
  rw [hcQ, hExpand]
  -- final algebra
  rw [hLrel]
  dsimp only [m] at hmQ ⊢
  field_simp [hmQ]
  ring

end NumericalSemigroup
