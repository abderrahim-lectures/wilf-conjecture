import NumericalSemigroup.Basic

/-!
# Paper 16: elementary realisability constraints

This file uses only the public `NumericalSemigroup.NS` API.  The semigroup
order is written with natural subtraction, with the inequality as an explicit
conjunct so that truncation cannot create spurious comparisons.
-/

namespace NumericalSemigroup.NS.Paper16

variable (S : NS)

/-- The semigroup order on natural numbers. -/
def SemigroupLE (x y : ℕ) : Prop := x ≤ y ∧ y - x ∈ S

/-- Its strict version. -/
def SemigroupLT (x y : ℕ) : Prop := x < y ∧ y - x ∈ S

/-- Membership in `Q(S) = Ap(S,m) \ {0}`. -/
def QMem (x : ℕ) : Prop := x ∈ S.apery ∧ x ≠ 0

/-- A cover in `Q(S)`, unfolded without introducing a competing order instance. -/
structure IsCoverQ (x y : ℕ) : Prop where
  left : QMem S x
  right : QMem S y
  lt : SemigroupLT S x y
  no_between : ∀ z, QMem S z → SemigroupLT S x z → SemigroupLT S z y → False

/-- Minimality in `Q(S)`. -/
def IsMinimalQ (x : ℕ) : Prop :=
  QMem S x ∧ ∀ e, QMem S e → SemigroupLE S e x → e = x

variable {S}

/-- Paper 16, `lem:realbasic`, first claim. -/
theorem isApery_sub_of_semigroupLE {x y : ℕ}
    (hx : x ∈ S.apery) (hy : y ∈ S.apery) (hxy : SemigroupLE S x y) :
    S.IsApery (y - x) := by
  have hx' := (S.mem_apery).1 hx
  have hy' := (S.mem_apery).1 hy
  refine ⟨hxy.2, ?_⟩
  by_cases hd : y - x < S.mult
  · exact Or.inl hd
  · refine Or.inr ?_
    intro hdm
    have hm_le : S.mult ≤ y - x := Nat.le_of_not_gt hd
    have hm_y : S.mult ≤ y := le_trans hm_le (Nat.sub_le y x)
    have hy_not : y - S.mult ∉ S := hy'.2.resolve_left (Nat.not_lt_of_ge hm_y)
    apply hy_not
    have hxyle : x ≤ y := hxy.1
    have heq : (y - x - S.mult) + x = y - S.mult := by
      omega
    rw [← heq]
    exact S.add_mem hdm hx'.1

/-- Paper 16, `lem:realbasic`, second claim. -/
theorem isMinimalQ_sub_of_isCoverQ {x y : ℕ} (hxy : IsCoverQ S x y) :
    IsMinimalQ S (y - x) := by
  have hx' := (S.mem_apery).1 hxy.left.1
  have hy' := (S.mem_apery).1 hxy.right.1
  have hdAp : S.IsApery (y - x) :=
    isApery_sub_of_semigroupLE hxy.left.1 hxy.right.1
      ⟨Nat.le_of_lt hxy.lt.1, hxy.lt.2⟩
  have hdpos : 0 < y - x := Nat.sub_pos_of_lt hxy.lt.1
  have hdQ : QMem S (y - x) := ⟨(S.mem_apery).2 hdAp, Nat.ne_of_gt hdpos⟩
  refine ⟨hdQ, ?_⟩
  intro e he hed
  by_contra hne
  have helt : e < y - x := lt_of_le_of_ne hed.1 hne
  have hxpos : 0 < x := Nat.pos_of_ne_zero hxy.left.2
  have hepos : 0 < e := Nat.pos_of_ne_zero he.2
  have hxm : S.mult ≤ x := S.mult_le hx'.1 hxpos
  have hym : S.mult ≤ y := le_trans hxm (Nat.le_of_lt hxy.lt.1)
  have hy_not : y - S.mult ∉ S := hy'.2.resolve_left (Nat.not_lt_of_ge hym)
  have hxeS : x + e ∈ S := S.add_mem hx'.1 ((S.mem_apery).1 he.1).1
  have hxeAp : S.IsApery (x + e) := by
    refine ⟨hxeS, Or.inr ?_⟩
    intro hxem
    apply hy_not
    have heq : (x + e - S.mult) + ((y - x) - e) = y - S.mult := by
      omega
    rw [← heq]
    exact S.add_mem hxem hed.2
  have hxeQ : QMem S (x + e) := ⟨(S.mem_apery).2 hxeAp, by omega⟩
  apply hxy.no_between (x + e) hxeQ
  · refine ⟨by omega, ?_⟩
    convert ((S.mem_apery).1 he.1).1 using 1 <;> omega
  · refine ⟨by omega, ?_⟩
    convert hed.2 using 1 <;> omega

/-- A packaged form of both assertions in `lem:realbasic`. -/
theorem realbasic {x y : ℕ} (hx : x ∈ S.apery) (hy : y ∈ S.apery)
    (hle : SemigroupLE S x y) :
    S.IsApery (y - x) ∧
      (IsCoverQ S x y → IsMinimalQ S (y - x)) :=
  ⟨isApery_sub_of_semigroupLE hx hy hle, isMinimalQ_sub_of_isCoverQ⟩

end NumericalSemigroup.NS.Paper16
