import NumericalSemigroup.Paper16HeightLabel

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16
namespace OrderComplex

noncomputable section

universe u

/-- An `n`-simplex of the order complex is a strictly increasing tuple with
`n + 1` entries. Strictness makes the tuple an enumeration of a chain, not an
oriented simplex with repeated vertices. -/
def Simplex (P : Type u) [PartialOrder P] (n : ℕ) : Type u :=
  {f : Fin (n + 1) → P // StrictMono f}

/-- The integral simplicial chain group, free on the ordered chain tuples. -/
abbrev ChainGroup (P : Type u) [PartialOrder P] (n : ℕ) : Type u :=
  Simplex P n →₀ ℤ

/-- Delete the `i`-th entry of a chain tuple. -/
def face {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 1)) (i : Fin (n + 2)) : Simplex P n :=
  ⟨fun j => s.1 (i.succAbove j), s.2.comp (Fin.strictMono_succAbove i)⟩

/-- The alternating sum of all faces, on one generator. -/
def boundaryGenerator {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 1)) : ChainGroup P n :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (face s i) 1

/-- Extend the alternating face formula linearly to the free chain group. -/
def boundary (P : Type*) [PartialOrder P] (n : ℕ) :
    ChainGroup P (n + 1) →ₗ[ℤ] ChainGroup P n :=
  Finsupp.lsum ℤ (fun s => LinearMap.smulRight LinearMap.id (boundaryGenerator s))

@[simp] lemma boundary_single {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 1)) (z : ℤ) :
    boundary P n (Finsupp.single s z) = z • boundaryGenerator s := by
  simp only [boundary, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply]

@[simp] lemma boundary_single_one {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 1)) :
    boundary P n (Finsupp.single s 1) = boundaryGenerator s := by
  rw [boundary_single, one_smul]

/-- Convert a simplex to the `LTSeries` representation used by the height
bound in `Paper16HeightLabel`. -/
def toLTSeries {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P n) : LTSeries P :=
  LTSeries.mk n s.1 s.2

@[simp] lemma toLTSeries_length {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P n) : (toLTSeries s).length = n := rfl

end

/-- Expanding the boundary twice gives the signed double sum of all ordered
pairs of face deletions. -/
lemma boundary_boundaryGenerator {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 2)) :
    boundary P n (boundaryGenerator s) =
      ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
        (((-1 : ℤ) ^ (i : ℕ)) * ((-1 : ℤ) ^ (j : ℕ))) •
          Finsupp.single (face (face s i) j) 1 := by
  -- Expand both sums and use linearity; `smul_smul` combines the two signs.
  simp only [boundaryGenerator, map_sum, map_smul, boundary_single,
    smul_sum, smul_smul, one_mul]

/-- The simplicial identity for two deletions with `i ≤ j`: deleting `i` and
then `j` is the same as deleting `j + 1` and then `i`. -/
lemma face_face_of_le {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 2)) (i : Fin (n + 3)) (j : Fin (n + 2))
    (hij : i ≤ Fin.castSucc j) :
    face (face s i) j =
      face (face s j.succ)
        (i.castLT (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) j.is_lt)) := by
  -- It suffices to compare the two indices surviving in the original tuple.
  have hij' : i.1 ≤ j.1 := hij
  have hi := i.is_lt
  have hj := j.is_lt
  apply Subtype.ext
  funext k
  have hk := k.is_lt
  apply congrArg s.1
  apply Fin.ext
  -- Unfolding `succAbove` leaves only inequalities and successor arithmetic.
  simp only [Fin.succAbove]
  split_ifs <;>
    simp_all only [Fin.val_castSucc, Fin.val_succ, Fin.val_castLT,
      Fin.lt_def, not_true] <;> omega

/-- The alternating double sum cancels: the involution
`(inner, outer) ↦ (outer, inner + 1)` reverses the sign and preserves the
resulting twice-deleted simplex. -/
lemma boundary_boundaryGenerator_eq_zero {P : Type*} [PartialOrder P] {n : ℕ}
    (s : Simplex P (n + 2)) : boundary P n (boundaryGenerator s) = 0 := by
  -- Write the double sum with the inner deletion index first.
  rw [boundary_boundaryGenerator, Finset.sum_comm]
  -- Regard the two indices as one finite product type.
  rw [← Finset.sum_product']
  let Idx := Fin (n + 2) × Fin (n + 3)
  let T : Finset Idx := {ji : Idx | (ji.2 : ℕ) ≤ (ji.1 : ℕ)}
  -- Split at `outer ≤ inner`; the complementary half will be the negative.
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  -- This is the involution exchanging the two halves of the index set.
  let φ : ∀ ji : Idx, ji ∈ T → Idx := fun ji hji =>
    (Fin.castLT ji.2
      (lt_of_le_of_lt (Finset.mem_filter.mp hji).right (Fin.is_lt ji.1)), ji.1.succ)
  apply Finset.sum_bij φ
  · -- The involution lands in the complement of `T`.
    intro ji hji
    simp_rw [T, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hji ⊢
    omega
  · -- The involution is injective.
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr($(h).snd),
      by simpa [φ, Fin.castSucc_castLT] using! congr(Fin.castSucc $(h).fst)⟩
  · -- Every complementary pair is hit by the involution.
    rintro ⟨i', j'⟩ hij'
    simp_rw [T, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [T] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · -- Corresponding simplices agree by `face_face_of_le`, and signs reverse.
    rintro ⟨i, j⟩ hij
    dsimp only
    simp only [← neg_smul]
    have hji : j ≤ Fin.castSucc i := by simpa [T] using! hij
    rw [face_face_of_le s j i hji]
    congr 1
    simp only [φ, Fin.val_succ, Fin.val_castLT, pow_add, pow_one]
    ring

/-- Two consecutive simplicial boundary maps compose to zero. -/
theorem boundary_comp_boundary (P : Type*) [PartialOrder P] (n : ℕ) :
    (boundary P n).comp (boundary P (n + 1)) = 0 := by
  -- A linear map out of a finsupp is determined by its generators.
  apply Finsupp.lhom_ext
  intro s z
  -- Scalar factors can be pulled out of the second boundary map.
  simp only [LinearMap.comp_apply, boundary_single, map_smul,
    boundary_boundaryGenerator_eq_zero, smul_zero, LinearMap.zero_apply]

noncomputable section

/-- The augmentation sends every vertex generator to `1`. -/
def augmentation (P : Type*) [PartialOrder P] : ChainGroup P 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _s => LinearMap.id)

@[simp] lemma augmentation_single {P : Type*} [PartialOrder P]
    (s : Simplex P 0) (z : ℤ) :
    augmentation P (Finsupp.single s z) = z := by
  simp only [augmentation, Finsupp.lsum_single, LinearMap.id_apply]

/-- The two endpoints of a one-simplex have opposite augmentation signs. -/
lemma augmentation_boundaryGenerator {P : Type*} [PartialOrder P]
    (s : Simplex P 1) : augmentation P (boundaryGenerator s) = 0 := by
  -- There are exactly two faces, with signs `+1` and `-1`.
  simp only [boundaryGenerator, map_sum, map_smul, augmentation_single,
    smul_eq_mul, mul_one]
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ)) = 0
  rw [Fin.sum_univ_two]
  norm_num

/-- Augmentation extends the chain complex by one integral group in degree
`-1`. -/
theorem augmentation_comp_boundary (P : Type*) [PartialOrder P] :
    (augmentation P).comp (boundary P 0) = 0 := by
  apply Finsupp.lhom_ext
  intro s z
  simp only [LinearMap.comp_apply, boundary_single, map_smul,
    augmentation_boundaryGenerator, smul_zero, LinearMap.zero_apply]

/-- Ordinary cycles: all chains in degree zero, and the kernel of the
boundary in every positive degree. -/
def cycles (P : Type*) [PartialOrder P] : (n : ℕ) → Submodule ℤ (ChainGroup P n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (boundary P n)

/-- Ordinary boundaries are the image of the next higher chain group. -/
def boundaries (P : Type*) [PartialOrder P] (n : ℕ) : Submodule ℤ (ChainGroup P n) :=
  LinearMap.range (boundary P n)

/-- Boundaries viewed inside the cycle module. -/
def boundariesInCycles (P : Type*) [PartialOrder P] (n : ℕ) :
    Submodule ℤ (cycles P n) :=
  (boundaries P n).comap (cycles P n).subtype

/-- Integral order-complex homology, as cycles modulo boundaries. -/
def Homology (P : Type u) [PartialOrder P] (n : ℕ) : Type u :=
  cycles P n ⧸ boundariesInCycles P n

/-- The relation `∂² = 0` says precisely that boundaries are cycles. -/
lemma boundaries_le_cycles (P : Type*) [PartialOrder P] (n : ℕ) :
    boundaries P n ≤ cycles P n := by
  cases n with
  | zero => exact le_top
  | succ n =>
      rw [boundaries, cycles, LinearMap.range_le_ker_iff]
      exact boundary_comp_boundary P n

/-- Reduced cycles: augmentation-kernel in degree zero, ordinary cycles in
positive degrees. -/
def reducedCycles (P : Type*) [PartialOrder P] :
    (n : ℕ) → Submodule ℤ (ChainGroup P n)
  | 0 => LinearMap.ker (augmentation P)
  | n + 1 => cycles P (n + 1)

/-- Boundaries viewed inside the reduced cycle module. -/
def boundariesInReducedCycles (P : Type*) [PartialOrder P] (n : ℕ) :
    Submodule ℤ (reducedCycles P n) :=
  (boundaries P n).comap (reducedCycles P n).subtype

/-- Reduced integral order-complex homology. The degree-zero convention is
the usual augmented one; positive degrees are ordinary homology. -/
def ReducedHomology (P : Type u) [PartialOrder P] (n : ℕ) : Type u :=
  reducedCycles P n ⧸ boundariesInReducedCycles P n

/-- Boundaries lie in reduced cycles, using the augmentation identity in
degree zero and `∂² = 0` in positive degrees. -/
lemma boundaries_le_reducedCycles (P : Type*) [PartialOrder P] (n : ℕ) :
    boundaries P n ≤ reducedCycles P n := by
  cases n with
  | zero =>
      rw [boundaries, reducedCycles, LinearMap.range_le_ker_iff]
      exact augmentation_comp_boundary P
  | succ n => exact boundaries_le_cycles P (n + 1)

/-- A quotient homology module is trivial when its chain group is trivial. -/
lemma homology_subsingleton (P : Type*) [PartialOrder P] (n : ℕ)
    [Subsingleton (ChainGroup P n)] : Subsingleton (Homology P n) := by
  constructor
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => rw [Subsingleton.elim x y]

/-- The same triviality criterion for reduced homology. -/
lemma reducedHomology_subsingleton (P : Type*) [PartialOrder P] (n : ℕ)
    [Subsingleton (ChainGroup P n)] : Subsingleton (ReducedHomology P n) := by
  constructor
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => rw [Subsingleton.elim x y]

end

end OrderComplex

/-- An `n`-simplex of `Q(S)` would be a strict chain with `n + 1` elements,
so none exists when `n` is at least the depth `q`. -/
theorem simplex_isEmpty_of_q_le (S : NS) {n : ℕ} (hn : S.q ≤ n) :
    IsEmpty (OrderComplex.Simplex (QType S) n) := by
  refine ⟨fun s => ?_⟩
  have h := ltSeries_length_add_one_le_q S (OrderComplex.toLTSeries s)
  simp only [OrderComplex.toLTSeries_length] at h
  omega

/-- The simplicial chain group vanishes in degrees at least the depth. -/
theorem chainGroup_subsingleton_of_q_le (S : NS) {n : ℕ} (hn : S.q ≤ n) :
    Subsingleton (OrderComplex.ChainGroup (QType S) n) := by
  have : IsEmpty (OrderComplex.Simplex (QType S) n) := simplex_isEmpty_of_q_le S hn
  exact ⟨fun x y => Finsupp.ext (fun s => isEmptyElim s)⟩

/-- Cycles vanish in degrees at least the depth. -/
theorem cycles_eq_bot_of_q_le (S : NS) {n : ℕ} (hn : S.q ≤ n) :
    OrderComplex.cycles (QType S) n = ⊥ := by
  have : Subsingleton (OrderComplex.ChainGroup (QType S) n) :=
    chainGroup_subsingleton_of_q_le S hn
  exact (Submodule.eq_bot_iff _).mpr (fun x _hx => Subsingleton.elim x 0)

/-- Boundaries vanish in degrees at least the depth. -/
theorem boundaries_eq_bot_of_q_le (S : NS) {n : ℕ} (hn : S.q ≤ n) :
    OrderComplex.boundaries (QType S) n = ⊥ := by
  have : Subsingleton (OrderComplex.ChainGroup (QType S) n) :=
    chainGroup_subsingleton_of_q_le S hn
  exact (Submodule.eq_bot_iff _).mpr (fun x _hx => Subsingleton.elim x 0)

/-- **Paper 16, `thm:height`, reduced-homology part.** Reduced integral
homology of the order complex of `Q(S)` vanishes in every degree at least the
depth `q`. -/
theorem thm_height_reduced_homology (S : NS) {n : ℕ} (hn : S.q ≤ n) :
    Subsingleton (OrderComplex.ReducedHomology (QType S) n) := by
  have : Subsingleton (OrderComplex.ChainGroup (QType S) n) :=
    chainGroup_subsingleton_of_q_le S hn
  exact OrderComplex.reducedHomology_subsingleton (QType S) n

/-- The complete height package: the original three combinatorial statements
from `thm_height`, followed by reduced-homology vanishing. -/
theorem thm_height_complete (S : NS) :
    (∀ p : LTSeries (QType S), p.length + 1 ≤ S.q) ∧
    (∀ p : LTSeries (QType S), p.length ≤ S.q - 1) ∧
    Order.krullDim (QType S) ≤ ((S.q - 1 : ℕ) : WithBot ℕ∞) ∧
    ∀ n : ℕ, S.q ≤ n → Subsingleton (OrderComplex.ReducedHomology (QType S) n) := by
  rcases thm_height S with ⟨hchains, hlengths, hdim⟩
  exact ⟨hchains, hlengths, hdim, fun _n hn => thm_height_reduced_homology S hn⟩

end Paper16
end NumericalSemigroup
