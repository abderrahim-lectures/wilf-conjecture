import NumericalSemigroup.Paper18Core
import NumericalSemigroup.Paper18Combinatorics
import NumericalSemigroup.Paper18StrongOffsets
import NumericalSemigroup.Paper18FamilyInjectivity

/-!
# Paper 18: wrappers for the support-{1,2} ingredients

Exact printed-statement wrappers for `lem:strongoffset`, `lem:normalform`,
`lem:familyinject`, `lem:truncreal`, and `cor:signature`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace NumericalSemigroup.Paper18Wrappers2

/-! ## `lem:strongoffset` -/

/-- The constant `C = 1 + K(K+1)^h` of the paper. -/
def offsetC (K h : ℕ) : ℕ := 1 + K * (K + 1) ^ h

/-- The printed offsets `ω_i = C + (K+1)^i` for `1 ≤ i ≤ h`. -/
def printedOffset (K h i : ℕ) : ℕ := offsetC K h + (K + 1) ^ i

lemma strongOffset_eq_printedOffset (K h i : ℕ) :
    Paper18StrongOffsets.strongOffset K h i = printedOffset K h i := by
  rfl

/-- **Paper 18 `lem:strongoffset`**: the explicit offsets are `K`-distinct. -/
theorem lem_strongoffset (K h : ℕ) (hK : 1 ≤ K) (hh : 1 ≤ h) :
    Paper18StrongOffsets.ValueSumDistinct
      (fun i : Fin h => printedOffset K h (i.val + 1)) K := by
  have hK0 : 0 < K := by omega
  have hh0 : 0 < h := by omega
  have hp := Paper18StrongOffsets.strongOffset_valueSumDistinct (h := h) (K := K) hK0 hh0
  have hfun : (fun i : Fin h => Paper18StrongOffsets.strongOffset K h (i.val + 1)) =
      (fun i : Fin h => printedOffset K h (i.val + 1)) := by
    funext i
    exact strongOffset_eq_printedOffset K h (i.val + 1)
  rwa [hfun] at hp

/-! ## `lem:normalform` -/

/-- **Paper 18 `lem:normalform`**: every element of `⟨m,y,v⟩`, with
`y=m+d-2` and `v=m+d=y+2`, has the normal form `t y + 2 b + k m` with
`0 ≤ b ≤ t`. -/
theorem lem_normalform (m d x : ℕ) (hm : 2 ≤ m) (hd : 3 ≤ d)
    (hx : x ∈ AddSubmonoid.closure ({m, m + d - 2, m + d} : Set ℕ)) :
    ∃ t b k : ℕ, b ≤ t ∧ x = t * (m + d - 2) + 2 * b + k * m := by
  have hx' := Paper18Combinatorics.mem_closure_generatorNormalForm (m := m) (d := d) hm hx
  rcases hx' with ⟨t, b, k, hb, hxeq⟩
  exact ⟨t, b, k, hb, hxeq⟩

/-! ## `lem:familyinject` -/

def familyS (T : ℕ) : ℕ := 6 * T
def familyM (T : ℕ) : ℕ := (T - 1) * (6 * T) + (T - 2)
def familyRho (T : ℕ) : ℕ := 6 * T + 1
def familyY (T : ℕ) : ℕ := familyM T + (familyM T - familyRho T) - 2
def familyV (T : ℕ) : ℕ := 2 * familyM T - familyRho T
def familyQ (T : ℕ) : ℕ := 2 * T - 2
def familyC (T : ℕ) : ℕ := familyQ T * familyM T - familyRho T

/-- **Paper 18 `lem:familyinject`**: the residues `t y + 2 b mod m` for
`0 ≤ b ≤ t ≤ T` are pairwise distinct. -/
theorem lem_familyinject (T m ρ y : ℕ) (hT : 3 ≤ T)
    (hs : m = (T - 1) * (6 * T) + (T - 2))
    (hρ : ρ = 6 * T + 1) (hy : y = m + (m - ρ) - 2)
    (t b t' b' : ℕ) (ht : t ≤ T) (hb : b ≤ t)
    (ht' : t' ≤ T) (hb' : b' ≤ t')
    (hmod : t * y + 2 * b ≡ t' * y + 2 * b' [MOD m]) :
    t = t' ∧ b = b' := by
  exact Paper18FamilyInjectivity.family_injective_nat T m ρ y t b t' b'
    hT hs hρ hy ht hb ht' hb' hmod

/-! ## `lem:truncreal` -/

/-- Primitive elements of an additive submonoid of `ℕ`, below `c`. -/
def IsPrimitiveIn (T : Set ℕ) (x : ℕ) : Prop :=
  x ∈ T ∧ 0 < x ∧ ∀ y z : ℕ, y ∈ T → z ∈ T → 0 < y → 0 < z → x ≠ y + z

lemma inMonoid_toList_iff_closure (P : Finset ℕ) (n : ℕ) :
    AperyCertificate.InMonoid P.toList n ↔
      n ∈ AddSubmonoid.closure (P : Set ℕ) := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    have aux : ∀ (l : List ℕ),
        (∀ g ∈ l, g ∈ AddSubmonoid.closure (P : Set ℕ)) → l.sum ∈ AddSubmonoid.closure (P : Set ℕ) := by
      intro l
      induction l with
      | nil =>
          intro _
          simpa using (AddSubmonoid.closure (P : Set ℕ)).zero_mem
      | cons g l ih =>
          intro hsub
          have hg : g ∈ AddSubmonoid.closure (P : Set ℕ) := hsub g (by simp)
          have htail : ∀ a ∈ l, a ∈ AddSubmonoid.closure (P : Set ℕ) := by
            intro a ha
            exact hsub a (by simp [ha])
          simpa [List.sum_cons] using
            (AddSubmonoid.closure (P : Set ℕ)).add_mem hg (ih htail)
    apply aux l
    intro g hg
    exact AddSubmonoid.subset_closure (by simpa using hl g hg)
  · intro hx
    rcases AddSubmonoid.exists_list_of_mem_closure hx with ⟨l, hl, hsum⟩
    refine ⟨l, ?_, hsum⟩
    intro g hg
    have hgP : g ∈ (P : Set ℕ) := hl g hg
    exact Finset.mem_toList.mpr (by simpa using hgP)

/-- The truncated semigroup `S = (T ∩ [0,c)) ∪ [c,∞)` from `lem:truncreal`,
identified with the project `NS` construction and carrying all its
invariants. -/
theorem lem_truncreal (m ρ q : ℕ) (P₁ P₂ : Finset ℕ)
    (hm : 2 ≤ m) (hρ : ρ < m) (hq : 2 ≤ q)
    (hP₁ : P₁ ⊆ Finset.Icc m (2 * m - ρ - 1))
    (hmem : m ∈ P₁)
    (hP₂ : P₂ ⊆ Finset.Icc (2 * m - ρ) (3 * m - ρ - 1))
    (hgap : q * m - ρ - 1 ∉ AddSubmonoid.closure ((P₁ ∪ P₂ : Finset ℕ) : Set ℕ)) :
    let T : Set ℕ := AddSubmonoid.closure ((P₁ ∪ P₂ : Finset ℕ) : Set ℕ)
    let c : ℕ := q * m - ρ
    ∃ S : NS, (∀ n : ℕ, n ∈ S ↔ n ∈ T ∧ n < c ∨ c ≤ n) ∧
      S.mult = m ∧ S.conductor = c ∧ S.q = q ∧
      (∀ n : ℕ, n ∈ S.L ↔ n ∈ T ∧ n < c) ∧
      (∀ x : ℕ, x ∈ S.Pleft ↔ x ∈ T ∧ x < c ∧ IsPrimitiveIn T x) := by
  classical
  intro T c
  have hc : c = q * m - ρ := rfl
  have hcpos : 2 ≤ c := by
    have hqmul : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq
    have hρle : ρ + 1 ≤ m := by omega
    omega
  have hmc : m ≤ c := by
    have hqmul : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq
    omega
  let gs : List ℕ := (P₁ ∪ P₂).toList
  have hmem_gs : ∀ g ∈ gs, m ≤ g := by
    intro g hg
    have hg' : g ∈ P₁ ∪ P₂ := Finset.mem_toList.mp hg
    rcases Finset.mem_union.mp hg' with h1 | h2
    · exact (Finset.mem_Icc.mp (hP₁ h1)).1
    · have h2' := (Finset.mem_Icc.mp (hP₂ h2)).1
      omega
  have hm_gen : m ∈ gs := by
    exact Finset.mem_toList.mpr (Finset.mem_union_left P₂ hmem)
  have hgap_monoid : ¬ AperyCertificate.InMonoid gs (c - 1) := by
    intro h
    exact hgap ((inMonoid_toList_iff_closure (P₁ ∪ P₂) (c - 1)).mp (by simpa [gs] using h))
  let D : Paper18Truncation.GeneratorTruncation :=
    { m := m, ρ := ρ, q := q, c := c, gs := gs, hm := hm, hρ := hρ, hq := hq,
      hc := rfl, hgs := hmem_gs, hmgen := hm_gen, hgap := hgap_monoid }
  refine ⟨D.toNS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro hn
      have hn' : n ∈ D.toNS := hn
      rw [Paper18Truncation.GeneratorTruncation.mem_toNS_iff D n] at hn'
      rcases hn' with h | h
      · by_cases hlt : n < c
        · exact Or.inl ⟨(inMonoid_toList_iff_closure (P₁ ∪ P₂) n).mp (by simpa [D, gs] using h), hlt⟩
        · exact Or.inr (Nat.le_of_not_gt hlt)
      · exact Or.inr h
    · rintro (⟨hT, hlt⟩ | hge)
      · rw [Paper18Truncation.GeneratorTruncation.mem_toNS_iff D n]
        left
        exact (inMonoid_toList_iff_closure (P₁ ∪ P₂) n).mpr (by simpa [T] using hT)
      · rw [Paper18Truncation.GeneratorTruncation.mem_toNS_iff D n]
        right
        exact hge
  · exact D.toNS_mult
  · exact D.toNS_conductor
  · exact D.toNS_q
  · intro n
    rw [Paper18Truncation.GeneratorTruncation.mem_toNS_L D]
    exact ⟨fun h => ⟨(inMonoid_toList_iff_closure (P₁ ∪ P₂) n).mp h.1, h.2⟩,
      fun h => ⟨(inMonoid_toList_iff_closure (P₁ ∪ P₂) n).mpr h.1, h.2⟩⟩
  · intro x
    rw [Paper18Truncation.GeneratorTruncation.mem_toNS_Pleft D]
    constructor
    · intro h
      have hxT : x ∈ T := (inMonoid_toList_iff_closure (P₁ ∪ P₂) x).mp h.2.1
      refine ⟨hxT, h.1, ?_⟩
      refine ⟨hxT, h.2.2.1, ?_⟩
      intro y z hy hz hypos hzpos heq
      exact h.2.2.2 y z
        ((inMonoid_toList_iff_closure (P₁ ∪ P₂) y).mpr hy)
        ((inMonoid_toList_iff_closure (P₁ ∪ P₂) z).mpr hz) hypos hzpos heq
    · intro h
      have hxT : x ∈ T := h.1
      refine ⟨h.2.1, (inMonoid_toList_iff_closure (P₁ ∪ P₂) x).mpr hxT, h.2.2.2.1, ?_⟩
      intro y z hy hz hypos hzpos heq
      exact h.2.2.2.2 y z
        ((inMonoid_toList_iff_closure (P₁ ∪ P₂) y).mp hy)
        ((inMonoid_toList_iff_closure (P₁ ∪ P₂) z).mp hz) hypos hzpos heq

end NumericalSemigroup.Paper18Wrappers2
