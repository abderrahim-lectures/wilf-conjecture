import NumericalSemigroup.Paper11Core

/-!
# Paper 11, Section 5: finite layer cake and breakpoint refinement

This module formalizes the finite weighted-threshold sum used by
`thm:fullmac`. The arguments are entirely algebraic: no measure theory is
used. The list of breakpoints contains only the positive thresholds; the
initial endpoint `θ₀ = 0` is the explicit accumulator of `weightedSumFrom`.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup.Paper11.FullMac

open GeneralProfileBands
open Paper6Corrected

noncomputable section

/-- The sum of interval lengths in a list, starting at `a`. -/
def weightsFrom (a : ℚ) : List ℚ → ℚ
  | [] => 0
  | x :: xs => (x - a) + weightsFrom x xs

/-- The weighted sum `Σ (θᵢ-θᵢ₋₁) f θᵢ`, with `θ₋₁ = a`. -/
def weightedSumFrom (a : ℚ) (xs : List ℚ) (f : ℚ → ℚ) : ℚ :=
  match xs with
  | [] => 0
  | x :: ys => (x - a) * f x + weightedSumFrom x ys f

/-- The paper's finite threshold sum, whose implicit first endpoint is zero. -/
def weightedSum (xs : List ℚ) (f : ℚ → ℚ) : ℚ :=
  weightedSumFrom 0 xs f

/-- The identically zero band table. -/
def zeroTable : ℕ → ℕ → ℚ := fun _ _ => 0

/-- A refinement relation which records the value assigned to every inserted
point. In `skip`, `b` is the next retained breakpoint. -/
inductive RefineOK (f : ℚ → ℚ) : List ℚ → List ℚ → Prop where
  | nil : RefineOK f [] []
  | cons {a : ℚ} {xs ys : List ℚ} :
      RefineOK f xs ys → RefineOK f (a :: xs) (a :: ys)
  | skip {x b : ℚ} {xs ys : List ℚ} :
      f x = f b → RefineOK f (b :: xs) ys →
        RefineOK f (b :: xs) (x :: ys)

/-- A weighted sum vanishes when its summand vanishes at every breakpoint. -/
lemma weightedSumFrom_eq_zero (a : ℚ) (xs : List ℚ) (f : ℚ → ℚ)
    (hf : ∀ x ∈ xs, f x = 0) : weightedSumFrom a xs f = 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = 0 := hf x (by simp)
      have htail : ∀ y ∈ xs, f y = 0 := by
        intro y hy
        exact hf y (by simp [hy])
      simp [weightedSumFrom, hx, ih x htail]

/-- A constant summand gives the constant times the total interval length. -/
lemma weightedSumFrom_const (a : ℚ) (xs : List ℚ) (c : ℚ) :
    weightedSumFrom a xs (fun _ => c) = c * weightsFrom a xs := by
  induction xs generalizing a with
  | nil => simp [weightedSumFrom, weightsFrom]
  | cons x xs ih =>
      simp only [weightedSumFrom, weightsFrom]
      rw [ih]
      ring

/-- Retaining a point or deleting an inserted point does not change the
weighted sum, because the inserted value equals the next retained value. -/
lemma weightedSumFrom_eq_of_refineOK {f : ℚ → ℚ} {xs ys : List ℚ}
    (h : RefineOK f xs ys) (a : ℚ) :
    weightedSumFrom a xs f = weightedSumFrom a ys f := by
  induction h generalizing a with
  | nil => rfl
  | cons h ih =>
      simp only [weightedSumFrom]
      rw [ih]
  | @skip x b xs ys hxb h ih =>
      have hfromx := ih x
      simp only [weightedSumFrom]
      rw [← hfromx, hxb]
      simp only [weightedSumFrom]
      ring

/-- The zero-initialized form of refinement invariance. -/
lemma weightedSum_eq_of_refineOK {f : ℚ → ℚ} {xs ys : List ℚ}
    (h : RefineOK f xs ys) : weightedSum xs f = weightedSum ys f := by
  exact weightedSumFrom_eq_of_refineOK h 0

/-- Build a value-aware refinement from two strictly sorted lists. The
hypothesis `hconst` says that an inserted point has no retained breakpoint in
the half-open interval from that point to the next retained breakpoint. -/
lemma refineOK_of_sorted_subset {f : ℚ → ℚ} :
    ∀ (xs ys : List ℚ), xs.SortedLT → ys.SortedLT →
      (∀ x ∈ xs, x ∈ ys) →
      (∀ y ∈ ys, ∃ x ∈ xs, y ≤ x) →
      (∀ y b, y ∈ ys → b ∈ xs → y < b →
        (∀ x ∈ xs, ¬(y ≤ x ∧ x < b)) → f y = f b) →
      RefineOK f xs ys := by
  intro xs ys
  induction ys generalizing xs with
  | nil =>
      intro hxs hys hsub hbound hconst
      cases xs with
      | nil => exact RefineOK.nil
      | cons x xs =>
          have hx := hsub x (by simp)
          simp at hx
  | cons y ys ih =>
      intro hxs hys hsub hbound hconst
      cases xs with
      | nil =>
          obtain ⟨x, hx, _⟩ := hbound y (by simp)
          simp at hx
      | cons x xs =>
          have hxmem : x ∈ y :: ys := hsub x (by simp)
          have hys' := List.sortedLT_cons.mp hys
          have hxs' := List.sortedLT_cons.mp hxs
          have hyx : y ≤ x := by
            rcases List.mem_cons.mp hxmem with hxy | hxys
            · rw [hxy]
            · exact le_of_lt (hys'.1 x hxys)
          rcases eq_or_lt_of_le hyx with hyx | hyx
          · subst y
            apply RefineOK.cons
            apply ih xs hxs'.2 hys'.2
            · intro z hz
              have hzmem := hsub z (by simp [hz])
              rcases List.mem_cons.mp hzmem with hzx | hzs
              · exact (ne_of_gt (hxs'.1 z hz) hzx).elim
              · exact hzs
            · intro z hz
              obtain ⟨b, hb, hzb⟩ := hbound z (by simp [hz])
              have hbne : b ≠ x := by
                intro hbx
                subst b
                have hzx : x < z := hys'.1 z hz
                linarith
              exact ⟨b, by simpa [hbne] using hb, hzb⟩
            · intro z b hz hb hzb hno
              apply hconst z b (by simp [hz]) (by simp [hb]) hzb
              intro u hu hbad
              rcases List.mem_cons.mp hu with rfl | hu
              · exact (not_le_of_gt (hys'.1 z hz)) hbad.1
              · exact hno u hu hbad
          · apply RefineOK.skip
            · apply hconst y x (by simp) (by simp) hyx
              intro z hz hbetween
              rcases List.mem_cons.mp hz with hzx | hzs
              · subst z
                exact (lt_irrefl _ hbetween.2)
              · have hxz := hxs'.1 z hzs
                exact (lt_irrefl _ (lt_trans hxz hbetween.2))
            · apply ih (x :: xs) hxs hys'.2
              · intro z hz
                have hzmem := hsub z hz
                rcases List.mem_cons.mp hzmem with hzy | hzs
                · have hyz : y < z := by
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact hyx
                    · exact lt_trans hyx (hxs'.1 z hz')
                  exact (ne_of_gt hyz hzy).elim
                · exact hzs
              · intro z hz
                exact hbound z (by simp [hz])
              · intro z b hz hb hzb hno
                apply hconst z b (by simp [hz]) hb hzb
                intro u hu
                exact hno u hu

/-- Construct a refinement while retaining the previous refined point `a`.
The suffix invariant lets `hconst` exclude retained values throughout the
whole open gap `(a,b)`, which is the exact hypothesis of the threshold-gap
theorem. -/
lemma refineOK_of_sorted_gaps {f : ℚ → ℚ} (xs ys : List ℚ)
    (hxs : xs.SortedLT) (hys : ys.SortedLT)
    (hxpos : ∀ x ∈ xs, 0 < x) (hypos : ∀ y ∈ ys, 0 < y)
    (hsub : ∀ x ∈ xs, x ∈ ys)
    (hbound : ∀ y ∈ ys, ∃ x ∈ xs, y ≤ x)
    (hconst : ∀ a y b, 0 ≤ a → a < y → y ≤ b →
      (∀ x ∈ xs, ¬(a < x ∧ x < b)) → f y = f b) :
    RefineOK f xs ys := by
  suffices aux : ∀ (a : ℚ) (u v : List ℚ), 0 ≤ a →
      u.SortedLT → v.SortedLT →
      (∀ x ∈ u, a < x) → (∀ y ∈ v, a < y) →
      (∀ x ∈ u, x ∈ v) → (∀ y ∈ v, ∃ x ∈ u, y ≤ x) →
      (∀ x ∈ xs, x ≤ a ∨ x ∈ u) → RefineOK f u v by
    apply aux 0 xs ys le_rfl hxs hys hxpos hypos hsub hbound
    intro x hx
    exact Or.inr hx
  intro a u v
  induction v generalizing a u with
  | nil =>
      intro ha hus hvs hua hva hsub' hbound' hsuffix
      cases u with
      | nil => exact RefineOK.nil
      | cons x u =>
          have hx := hsub' x (by simp)
          simp at hx
  | cons y ys ih =>
      intro ha hus hvs hua hva hsub' hbound' hsuffix
      cases u with
      | nil =>
          obtain ⟨x, hx, _⟩ := hbound' y (by simp)
          simp at hx
      | cons x xs' =>
          have hxmem : x ∈ y :: ys := hsub' x (by simp)
          have hys' := List.sortedLT_cons.mp hvs
          have hxs' := List.sortedLT_cons.mp hus
          have hay : a < y := hva y (by simp)
          have hax : a < x := hua x (by simp)
          have hyx : y ≤ x := by
            rcases List.mem_cons.mp hxmem with hxy | hxys
            · rw [hxy]
            · exact le_of_lt (hys'.1 x hxys)
          rcases eq_or_lt_of_le hyx with hyx | hyx
          · subst y
            apply RefineOK.cons
            apply ih x xs' (le_trans ha (le_of_lt hax)) hxs'.2 hys'.2
              hxs'.1 hys'.1
            · intro z hz
              have hzmem := hsub' z (by simp [hz])
              rcases List.mem_cons.mp hzmem with hzx | hzs
              · exact (ne_of_gt (hxs'.1 z hz) hzx).elim
              · exact hzs
            · intro z hz
              obtain ⟨b, hb, hzb⟩ := hbound' z (by simp [hz])
              have hbne : b ≠ x := by
                intro hbx
                subst b
                have hzx : x < z := hys'.1 z hz
                linarith
              exact ⟨b, by simpa [hbne] using hb, hzb⟩
            · intro z hz
              rcases hsuffix z hz with hza | hzu
              · exact Or.inl (le_trans hza (le_of_lt hax))
              · rcases List.mem_cons.mp hzu with hzx | hzs
                · exact Or.inl (le_of_eq hzx)
                · exact Or.inr hzs
          · apply RefineOK.skip
            · apply hconst a y x ha hay (le_of_lt hyx)
              intro z hz hzb
              rcases hsuffix z hz with hza | hzu
              · exact (not_lt_of_ge hza) hzb.1
              · have hxz : x ≤ z := by
                  rcases List.mem_cons.mp hzu with hzx | hzs
                  · exact le_of_eq hzx.symm
                  · exact le_of_lt (hxs'.1 z hzs)
                exact (not_lt_of_ge hxz) hzb.2
            · apply ih y (x :: xs') (le_trans ha (le_of_lt hay)) hus hys'.2
              · intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hyx
                · exact lt_trans hyx (hxs'.1 z hz')
              · exact hys'.1
              · intro z hz
                have hzmem := hsub' z hz
                rcases List.mem_cons.mp hzmem with hzy | hzs
                · have hyz : y < z := by
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact hyx
                    · exact lt_trans hyx (hxs'.1 z hz')
                  exact (ne_of_gt hyz hzy).elim
                · exact hzs
              · intro z hz
                exact hbound' z (by simp [hz])
              · intro z hz
                rcases hsuffix z hz with hza | hzu
                · exact Or.inl (le_trans hza (le_of_lt hay))
                · exact Or.inr hzu

/-- Scalar layer-cake telescoping from an arbitrary left endpoint. -/
lemma indicator_layerFrom {a x : ℚ} :
    ∀ (xs : List ℚ), xs.SortedLT → (∀ y ∈ xs, a < y) → a ≤ x →
      (x = a ∨ x ∈ xs) →
      x - a = weightedSumFrom a xs (fun y => if y ≤ x then 1 else 0) := by
  intro xs
  induction xs generalizing a with
  | nil =>
      intro hs ha hax hx
      have hxa : x = a := by simpa using hx
      subst x
      simp [weightedSumFrom]
  | cons y ys ih =>
      intro hs ha hax hx
      have hs' := List.sortedLT_cons.mp hs
      have hay : a < y := ha y (by simp)
      by_cases hxa : x = a
      · subst x
        simp only [sub_self]
        symm
        apply weightedSumFrom_eq_zero
        intro z hz
        have haz : a < z := ha z hz
        simp [not_le.mpr haz]
      by_cases hxy : x = y
      · subst x
        have hzero : weightedSumFrom y ys (fun z => if z ≤ y then 1 else 0) = 0 := by
          apply weightedSumFrom_eq_zero
          intro z hz
          have hyz : y < z := hs'.1 z hz
          simp [not_le.mpr hyz]
        simp [weightedSumFrom, hzero]
      · have hxys : x ∈ ys := by
          rcases hx with hxa' | hx'
          · exact (hxa hxa').elim
          · rcases List.mem_cons.mp hx' with hxy' | hxys
            · exact (hxy hxy').elim
            · exact hxys
        have hyx : y < x := hs'.1 x hxys
        have hrec := ih hs'.2 (fun z hz => hs'.1 z hz) (le_of_lt hyx)
          (Or.inr hxys)
        simp only [weightedSumFrom, if_pos (le_of_lt hyx)]
        rw [← hrec]
        ring

/-- If a strictly sorted positive list contains `1` and has no entry above
`1`, its interval lengths sum to `1-a`. -/
lemma weightsFrom_eq_one_sub {a : ℚ} :
    ∀ (xs : List ℚ), xs.SortedLT → (∀ y ∈ xs, a < y) →
      (∀ y ∈ xs, y ≤ 1) → 1 ∈ xs → weightsFrom a xs = 1 - a := by
  intro xs
  induction xs generalizing a with
  | nil => intro hs ha hle hone; simp at hone
  | cons y ys ih =>
      intro hs ha hle hone
      have hs' := List.sortedLT_cons.mp hs
      by_cases hy : y = 1
      · subst y
        cases ys with
        | nil => simp [weightsFrom]
        | cons z zs =>
            have hzgt : (1 : ℚ) < z := hs'.1 z (by simp)
            have hzle : z ≤ 1 := hle z (by simp)
            linarith
      · have honeys : 1 ∈ ys := by
          rcases List.mem_cons.mp hone with hy' | honeys
          · exact (hy hy'.symm).elim
          · exact honeys
        have hrec := ih hs'.2 (fun z hz => hs'.1 z hz)
          (fun z hz => hle z (by simp [hz])) honeys
        simp only [weightsFrom]
        rw [hrec]
        ring

/-- Nonnegativity of interval weights gives monotonicity of weighted sums. -/
lemma weightedSumFrom_le {f g : ℚ → ℚ} {a : ℚ} :
    ∀ (xs : List ℚ), xs.SortedLT → (∀ y ∈ xs, a ≤ y) →
      (∀ y ∈ xs, f y ≤ g y) →
      weightedSumFrom a xs f ≤ weightedSumFrom a xs g := by
  intro xs
  induction xs generalizing a with
  | nil => intro hs ha hfg; rfl
  | cons y ys ih =>
      intro hs ha hfg
      have hs' := List.sortedLT_cons.mp hs
      have hay : a ≤ y := ha y (by simp)
      have hhead : (y - a) * f y ≤ (y - a) * g y := by
        exact mul_le_mul_of_nonneg_left (hfg y (by simp)) (sub_nonneg.mpr hay)
      have htail := ih hs'.2 (fun z hz => le_of_lt (hs'.1 z hz))
        (fun z hz => hfg z (by simp [hz]))
      simp only [weightedSumFrom]
      exact add_le_add hhead htail

/-- General affine combination, with the exact correction by `Fval 0`.
Unlike `Fval_affine`, the two coefficients need not sum to one. -/
lemma Fval_affine_general {q n : ℕ} (a c : ℚ)
    (b d lam : ℕ → ℕ → ℚ)
    (hlam : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = a * b r w + c * d r w) :
    Fval q n lam = a * Fval q n b + c * Fval q n d +
      (1 - a - c) * Fval q n zeroTable := by
  let C : ℚ := (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1)
  have hconst : C = a * C + c * C + (1 - a - c) * C := by ring
  have hsum_eq :
      (∑ r ∈ Finset.Icc 2 q,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * lam r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), lam r w)) =
      a * (∑ r ∈ Finset.Icc 2 q,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * b r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w)) +
      c * (∑ r ∈ Finset.Icc 2 q,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * d r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), d r w)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrow1 : 1 ≤ Paper6Corrected.rowW q r := by
      unfold Paper6Corrected.rowW
      omega
    have htop := hlam r (rowW q r) hr.1 hr.2 hrow1 le_rfl
    have hsumlam : (∑ w ∈ Finset.Icc 1 (q - r), lam r w) =
        a * (∑ w ∈ Finset.Icc 1 (q - r), b r w) +
          c * (∑ w ∈ Finset.Icc 1 (q - r), d r w) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_Icc] at hw
      apply hlam r w hr.1 hr.2 hw.1
      have hle : q - r ≤ Paper6Corrected.rowW q r := by
        unfold Paper6Corrected.rowW
        omega
      exact le_trans hw.2 hle
    rw [htop, hsumlam]
    ring
  have hzero : Fval q n zeroTable = C := by
    simp [Fval, zeroTable, C]
  unfold Fval
  change C + _ = a * (C + _) + c * (C + _) + (1 - a - c) * (C + _)
  rw [hzero] at *
  conv_lhs => rw [hconst, hsum_eq]
  simp [zeroTable]
  ring

/-- Evaluate `Fval` on a pointwise weighted sum of threshold tables. -/
lemma Fval_weightedSumFrom {q n : ℕ} (a : ℚ) (xs : List ℚ)
    (tabs : ℚ → ℕ → ℕ → ℚ) :
    Fval q n (fun r w => weightedSumFrom a xs (fun θ => tabs θ r w)) =
      weightedSumFrom a xs (fun θ => Fval q n (tabs θ)) +
        (1 - weightsFrom a xs) * Fval q n zeroTable := by
  induction xs generalizing a with
  | nil =>
      change Fval q n zeroTable = _
      simp [weightedSumFrom, weightsFrom]
  | cons x xs ih =>
      let tail : ℕ → ℕ → ℚ := fun r w =>
        weightedSumFrom x xs (fun θ => tabs θ r w)
      let combined : ℕ → ℕ → ℚ := fun r w =>
        weightedSumFrom a (x :: xs) (fun θ => tabs θ r w)
      have hrel : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          combined r w = (x - a) * tabs x r w + 1 * tail r w := by
        intro r w hr2 hrq hw1 hwW
        simp [combined, tail, weightedSumFrom]
      have hcomb := Fval_affine_general (q := q) (n := n) (x - a) 1
        (tabs x) tail combined hrel
      have htail := ih x
      change Fval q n combined = _
      rw [hcomb]
      change _ = weightedSumFrom a (x :: xs) (fun θ => Fval q n (tabs θ)) + _
      simp only [weightedSumFrom, weightsFrom]
      rw [show Fval q n tail = weightedSumFrom x xs (fun θ => Fval q n (tabs θ)) +
        (1 - weightsFrom x xs) * Fval q n zeroTable from htail]
      ring

/-- Exact finite layer-cake identity for `Fval`. Every staircase entry is
either zero or a breakpoint, and the breakpoint list ends effectively at `1`. -/
theorem Fval_layerCake {q n : ℕ} (xs : List ℚ) (lam : ℕ → ℕ → ℚ)
    (hs : xs.SortedLT) (hpos : ∀ y ∈ xs, 0 < y)
    (hle : ∀ y ∈ xs, y ≤ 1) (hone : 1 ∈ xs)
    (hnonneg : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r → 0 ≤ lam r w)
    (hmem : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = 0 ∨ lam r w ∈ xs) :
    Fval q n lam = weightedSum xs (fun θ => Fval q n (thresh lam θ)) := by
  have hentry : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      lam r w = weightedSumFrom 0 xs (fun θ => thresh lam θ r w) := by
    intro r w hr2 hrq hw1 hwW
    have hscalar := indicator_layerFrom xs hs hpos
      (hnonneg r w hr2 hrq hw1 hwW) (hmem r w hr2 hrq hw1 hwW)
    simpa [thresh] using hscalar
  rw [Fval_congr hentry]
  rw [Fval_weightedSumFrom]
  have hweights : weightsFrom 0 xs = 1 - 0 :=
    weightsFrom_eq_one_sub xs hs hpos hle hone
  rw [hweights]
  simp [weightedSum]

#print axioms weightedSumFrom_eq_of_refineOK
#print axioms refineOK_of_sorted_subset
#print axioms indicator_layerFrom
#print axioms Fval_layerCake

end

end NumericalSemigroup.Paper11.FullMac
