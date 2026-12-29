import NumericalSemigroup.Paper16Bridge
import NumericalSemigroup.Paper16Minimal

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma mem_Q_S (S : NS) (x : ℕ) : x ∈ S.Q ↔ x ∈ S.apery ∧ x ≠ 0 := NS.mem_Q

/-- The minimal elements of `QType S` are `Min Q(S)`. -/
def minTypeQEquiv (S : NS) : MinType (QType S) ≃ {x : ℕ // x ∈ S.minimalQ} where
  toFun x := by
    have hxQ : x.1.1 ∈ S.Q := (mem_Q_S S _).mpr ⟨x.1.2.1, x.1.2.2⟩
    have hmin : S.IsMinimalQ x.1.1 := by
      intro hnon
      rcases hnon with ⟨z, hzQ, hzx, hdiff⟩
      have hzQ' := (mem_Q_S S z).mp hzQ
      let zq : QType S := ⟨z, hzQ'.1, hzQ'.2⟩
      have hzle : zq ≤ x.1 := by
        change SLe S z x.1.1
        exact (SLe_iff_sub_mem (by omega)).mpr hdiff
      have hzeq : zq = x.1 := x.2 zq hzle
      have hv : z = x.1.1 := congrArg Subtype.val hzeq
      exact (ne_of_lt hzx) hv
    exact ⟨x.1.1, Finset.mem_filter.mpr ⟨hxQ, hmin⟩⟩
  invFun x := by
    have hx := Finset.mem_filter.mp x.2
    have hxQ := (mem_Q_S S x.1).mp hx.1
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero hxQ.2
    refine ⟨⟨x.1, hxQ.1, hxQ.2⟩, ?_⟩
    intro y hy
    apply Subtype.ext
    change y.1 = x.1
    by_contra hne
    have hle : y.1 ≤ x.1 := by
      change SLe S y.1 x.1 at hy
      exact SLe_le hy
    have hlt : y.1 < x.1 := lt_of_le_of_ne hle hne
    have hdiff : x.1 - y.1 ∈ S :=
      (Qle_iff_sub_mem (S := S) (x := y) (y := ⟨x.1, hxQ.1, hxQ.2⟩) hle).mp hy
    exact hx.2 ⟨y.1, (mem_Q_S S _).mpr ⟨y.2.1, y.2.2⟩, hlt, hdiff⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by
    apply Subtype.ext; rfl

lemma card_minType_QType (S : NS) :
    Fintype.card (MinType (QType S)) = S.embeddingDim - 1 := by
  rw [Fintype.card_congr (minTypeQEquiv S)]
  rw [Fintype.card_coe]
  exact S.card_minimalQ

/-- The maximal elements of `QType S` are `Max Q(S)`. -/
def maxTypeQEquiv (S : NS) : MaxType (QType S) ≃ {x : ℕ // x ∈ S.maximalQ} where
  toFun x := by
    have hxQ : x.1.1 ∈ S.Q := (mem_Q_S S _).mpr ⟨x.1.2.1, x.1.2.2⟩
    have hmax : x.1.1 ∈ S.maximalQ := by
      apply Finset.mem_filter.mpr
      refine ⟨hxQ, ?_⟩
      intro hnon
      rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
      have hzQ' := (mem_Q_S S z).mp hzQ
      let zq : QType S := ⟨z, hzQ'.1, hzQ'.2⟩
      have hxzle : x.1 ≤ zq := by
        change SLe S x.1.1 z
        exact (SLe_iff_sub_mem (by omega)).mpr hdiff
      have heq : zq = x.1 := x.2 zq hxzle
      have hv : z = x.1.1 := congrArg Subtype.val heq
      exact (ne_of_lt hxz) hv.symm
    exact ⟨x.1.1, hmax⟩
  invFun x := by
    have hx := Finset.mem_filter.mp x.2
    have hxQ := (mem_Q_S S x.1).mp hx.1
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero hxQ.2
    refine ⟨⟨x.1, hxQ.1, hxQ.2⟩, ?_⟩
    intro y hy
    apply Subtype.ext
    change y.1 = x.1
    by_contra hne
    have hle : x.1 ≤ y.1 := by
      change SLe S x.1 y.1 at hy
      exact SLe_le hy
    have hlt : x.1 < y.1 := lt_of_le_of_ne hle (Ne.symm hne)
    have hdiff : y.1 - x.1 ∈ S :=
      (Qle_iff_sub_mem (S := S) (x := ⟨x.1, hxQ.1, hxQ.2⟩) (y := y) hle).mp hy
    exact hx.2 ⟨y.1, (mem_Q_S S _).mpr ⟨y.2.1, y.2.2⟩, hlt, hdiff⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by
    apply Subtype.ext; rfl

/-- `|Max Q(S)|` is the cardinality of `S.maximalQ`. -/
lemma card_maxType_QType (S : NS) :
    Fintype.card (MaxType (QType S)) = S.maximalQ.card := by
  rw [Fintype.card_congr (maxTypeQEquiv S), Fintype.card_coe]

/-- The custom cover relation agrees with Mathlib's `CovBy`. -/
lemma isCover_iff_covBy {α : Type*} [PartialOrder α] {a b : α} :
    IsCover a b ↔ a ⋖ b := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro c hac hcb
    rcases h.2 c (le_of_lt hac) (le_of_lt hcb) with rfl | rfl
    · exact (lt_irrefl _ hac).elim
    · exact (lt_irrefl _ hcb).elim
  · intro h
    refine ⟨h.1, ?_⟩
    intro c hac hcb
    rcases eq_or_lt_of_le hac with rfl | haclt
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hcb with rfl | hcblt
      · exact Or.inr rfl
      · exact False.elim (h.2 haclt hcblt)

/-- If `p_q = 0`, then `Q(S)` has at least one cover relation. -/
lemma cov_Q_pos_of_pq_zero (S : NS) (hpq : S.p S.q = 0) :
    0 < _root_.Paper16.FinitePoset.cov (QType S) := by
  classical
  let w := S.frob + S.mult
  have hm := S.mult_pos
  have hwA : w ∈ S.apery := S.frob_add_mult_apery
  have hwpos : 0 < w := by unfold w; omega
  have hwQ : w ∈ S.Q := (mem_Q_S S w).mpr ⟨hwA, Nat.ne_of_gt hwpos⟩
  have hwlevel : S.inLevel S.q w := by
    rw [S.inLevel_q_iff]
    unfold w NS.conductor
    constructor <;> omega
  have hwMemLevel : w ∈ S.levelFinset S.q :=
    (S.mem_levelFinset).mpr ⟨((S.mem_apery).mp hwA).1, hwlevel⟩
  have hwNotPrim : w ∉ S.primitives := by
    intro hprim
    have hmemP : w ∈ S.Plevel S.q := Finset.mem_filter.mpr ⟨hwMemLevel, hprim⟩
    have hposP : 0 < S.p S.q := Finset.card_pos.mpr ⟨w, hmemP⟩
    omega
  have hwNotMin : ¬ S.IsMinimalQ w := by
    intro hmin
    have hmemMin : w ∈ S.minimalQ := Finset.mem_filter.mpr ⟨hwQ, hmin⟩
    have hmemErase := (Finset.mem_erase.mp (by
      rw [S.minimalQ_eq_primitives_erase_mult] at hmemMin
      exact hmemMin)) 
    exact hwNotPrim hmemErase.2
  have hnon : ∃ z ∈ S.Q, z < w ∧ w - z ∈ S := by
    by_contra hnone
    exact hwNotMin hnone
  rcases hnon with ⟨z, hzQ, hzw, hdiff⟩
  have hzQ' := (mem_Q_S S z).mp hzQ
  let wq : QType S := ⟨w, hwA, Nat.ne_of_gt hwpos⟩
  let zq : QType S := ⟨z, hzQ'.1, hzQ'.2⟩
  have hzle : zq ≤ wq := by
    change SLe S z w
    exact (SLe_iff_sub_mem (by omega)).mpr hdiff
  have hzne : zq ≠ wq := by
    intro h
    have hv := congrArg Subtype.val h
    change z = w at hv
    omega
  have hnotMinPred : ¬ ∀ y : QType S, y ≤ wq → y = wq := by
    intro hall
    exact hzne (hall zq hzle)
  obtain ⟨y, hycover⟩ := exists_lower_cover_of_not_min (P := QType S) hnotMinPred
  have hycov : y ⋖ wq := isCover_iff_covBy.mp hycover
  have hmemCov : (y, wq) ∈ _root_.Paper16.FinitePoset.coverRelations (QType S) := by
    rw [_root_.Paper16.FinitePoset.mem_coverRelations]
    exact hycov
  have hne : (_root_.Paper16.FinitePoset.coverRelations (QType S)).Nonempty := ⟨(y, wq), hmemCov⟩
  exact Finset.card_pos.mpr hne

/-- **Paper 16, `thm:dbound`**: `d_q ≤ N_μ(Q(S)) ≤ S_μ(Q(S))`. -/
theorem thm_dbound (S : NS) :
    S.dq ≤ _root_.Paper16.FinitePoset.Nμ (QType S) ∧
    _root_.Paper16.FinitePoset.Nμ (QType S) ≤
      _root_.Paper16.FinitePoset.Sμ (QType S) := by
  classical
  have hNleS := _root_.Paper16.FinitePoset.Nμ_le_Sμ (α := QType S)
  refine ⟨?_, by
    simpa [_root_.Paper16.FinitePoset.Nμ, _root_.Paper16.FinitePoset.muSupport] using hNleS⟩
  have hcard := Q_card S
  have hbase := _root_.Paper16.FinitePoset.card_add_cov_le_Nμ (α := QType S)
  by_cases hpq : S.p S.q = 0
  · have hcov := cov_Q_pos_of_pq_zero S hpq
    have hm : 2 ≤ S.mult := S.mult_ge_two
    -- d_q = m when p_q = 0
    have hdq : S.dq = S.mult := by
      have := S.p_q_add_dq
      omega
    rw [hdq]
    have hcard' : Fintype.card (QType S) = S.mult - 1 := Q_card S
    omega
  · have hpqpos : 1 ≤ S.p S.q := Nat.pos_of_ne_zero hpq
    have hdq_le : S.dq ≤ S.mult - 1 := by
      have := S.p_q_add_dq
      omega
    have hNge : Fintype.card (QType S) ≤ _root_.Paper16.FinitePoset.Nμ (QType S) := by
      have hcovnonneg : 0 ≤ _root_.Paper16.FinitePoset.cov (QType S) := Nat.zero_le _
      omega
    rw [hcard] at hNge
    omega

/-- **Paper 16, `prop:equality`**: `N_μ(Q(S)) = |Q(S)|` iff `Q(S)` is an
antichain, iff `e = m`. -/
theorem prop_equality (S : NS) :
    _root_.Paper16.FinitePoset.Nμ (QType S) = Fintype.card (QType S) ↔
      (∀ a b : QType S, ¬ a < b) ∧ S.embeddingDim = S.mult := by
  have hno := _root_.Paper16.FinitePoset.Nμ_eq_card_iff_no_lt (α := QType S)
  have hcardQ := Q_card S
  have hm2 := S.mult_ge_two
  constructor
  · intro hN
    have hno' : ∀ a b : QType S, ¬ a < b := hno.mp hN
    constructor
    · exact hno'
    · have hmin : Fintype.card (MinType (QType S)) = Fintype.card (QType S) := by
        apply le_antisymm
        · exact Fintype.card_le_of_injective (fun x : MinType (QType S) => x.1)
            (fun a b h => Subtype.ext h)
        · -- every element is minimal
          apply Fintype.card_le_of_injective (fun x : QType S =>
            (⟨x, ?_⟩ : MinType (QType S)))
          · intro a b h; exact congrArg Subtype.val h
          · intro y hy
            by_contra hne
            exact hno' y x (lt_of_le_of_ne (by exact hy) hne)
      rw [card_minType_QType] at hmin
      omega
  · rintro ⟨hno', hem⟩
    exact hno.mpr hno'

end

end Paper16
end NumericalSemigroup
