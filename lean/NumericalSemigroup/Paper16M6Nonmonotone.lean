import NumericalSemigroup.Paper16M6N2

namespace NumericalSemigroup
namespace Paper16
namespace Unitary

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The ordinary semigroup `{0} ∪ [m,∞)`, included directly to avoid an
upstream module-name collision between two existing project libraries. -/
def ordNS (m : ℕ) (hm : 2 ≤ m) : NS where
  carrier := {n | n = 0 ∨ m ≤ n}
  zero_mem := Or.inl rfl
  add_mem := by
    intro a b ha hb
    rcases ha with rfl | ha
    · simpa using hb
    · rcases hb with rfl | hb
      · exact Or.inr (by simpa using ha)
      · exact Or.inr (by omega)
  finite_compl := by
    apply Set.Finite.subset (Set.finite_le_nat m)
    intro n hn
    change n ≤ m
    by_contra hnot
    have hmn : m ≤ n := by omega
    exact hn (Or.inr hmn)
  exists_gap := by
    refine ⟨1, ?_⟩
    intro h
    rcases h with h0 | hge
    · omega
    · omega

lemma mem_ordNS {m : ℕ} {hm : 2 ≤ m} {n : ℕ} :
    n ∈ ordNS m hm ↔ n = 0 ∨ m ≤ n := Iff.rfl

lemma ordNS_mult (m : ℕ) (hm : 2 ≤ m) : (ordNS m hm).mult = m := by
  apply le_antisymm
  · exact (ordNS m hm).mult_le ((mem_ordNS).2 (Or.inr le_rfl)) (by omega)
  · have hmem := (ordNS m hm).mult_mem
    have hpos := (ordNS m hm).mult_pos
    rcases (mem_ordNS).1 hmem with h0 | hge
    · omega
    · exact hge

lemma ordNS_conductor (m : ℕ) (hm : 2 ≤ m) : (ordNS m hm).conductor = m := by
  apply le_antisymm
  · by_contra hnot
    have hmc : m < (ordNS m hm).conductor := by omega
    have hfge : m ≤ (ordNS m hm).frob := by
      unfold NS.conductor at hmc
      omega
    have hfmem : (ordNS m hm).frob ∈ ordNS m hm :=
      (mem_ordNS).2 (Or.inr hfge)
    exact (ordNS m hm).frob_not_mem hfmem
  · have hle := (ordNS m hm).mult_le (ordNS m hm).conductor_mem
      (ordNS m hm).conductor_pos
    rw [ordNS_mult m hm] at hle
    exact hle

lemma ordNS_Pleft_card (m : ℕ) (hm : 2 ≤ m) : (ordNS m hm).Pleft.card = 0 := by
  rw [Finset.card_eq_zero]
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hx' := ((ordNS m hm).mem_Pleft).1 hx
  have hxprim := ((ordNS m hm).mem_primitives).1 hx'.1
  have hxc := hx'.2
  rw [ordNS_conductor] at hxc
  have hxpos : 0 < x := hxprim.2.1
  have hxge : m ≤ x := by
    rcases (mem_ordNS).1 hxprim.1 with hx0 | hxge
    · omega
    · exact hxge
  omega

lemma ordNS_W0 (m : ℕ) (hm : 2 ≤ m) : (ordNS m hm).W0 = 0 :=
  N2General.n0_W0_eq_zero _ (ordNS_Pleft_card m hm)

lemma ordNS_reducedMu (m : ℕ) (hm : 2 ≤ m) :
    reducedMu (ordNS m hm) = (m : ℤ) - 2 := by
  have hTop : ∀ z ∈ (ordNS m hm).apery, z ≠ 0 → (ordNS m hm).inLevel (ordNS m hm).q z := by
    intro z hzA hz0
    apply ((ordNS m hm).inLevel_q_iff).2
    have hzS : z ∈ ordNS m hm := (((ordNS m hm).mem_apery).1 hzA).1
    have hzge : m ≤ z := by
      rcases (mem_ordNS).1 hzS with hz | hz
      · contradiction
      · exact hz
    have hzlt := (ordNS m hm).apery_lt_conductor_add_mult (((ordNS m hm).mem_apery).1 hzA)
    rw [ordNS_conductor] at hzlt ⊢
    exact ⟨hzge, hzlt⟩
  have h := reducedMu_eq_mult_sub_two_of_all_top (ordNS m hm) hTop
  rwa [ordNS_mult] at h

/-- **Proposition `prop:nonmonotone`.** -/
theorem prop_nonmonotone :
    ∃ S T : NS, ∃ x : ℕ, IsUnitaryGap S x ∧
      T.carrier = adjoinCarrier S x ∧
      S.W0 + (reducedMu S : ℤ) = 1 ∧
      T.W0 + (reducedMu T : ℤ) = 0 ∧
      T.W0 + (reducedMu T : ℤ) < S.W0 + (reducedMu S : ℤ) := by
  let S : NS := ordNS 3 (by omega)
  let T : NS := ordNS 2 (by omega)
  have hxS : 2 ∉ S := by
    intro h
    have h' := (mem_ordNS).1 h
    omega
  have hx : IsUnitaryGap S 2 := by
    refine ⟨⟨hxS, ?_⟩, ?_⟩
    · intro s hs hspos
      apply (mem_ordNS).2
      have hs' := (mem_ordNS).1 hs
      right
      omega
    · apply (mem_ordNS).2
      right
      norm_num
  have hT : T.carrier = adjoinCarrier S 2 := by
    ext n
    change (n = 0 ∨ 2 ≤ n) ↔ ((n = 0 ∨ 3 ≤ n) ∨ n = 2)
    omega
  have hWS : S.W0 = 0 := ordNS_W0 3 (by omega)
  have hWT : T.W0 = 0 := ordNS_W0 2 (by omega)
  have hmuS : reducedMu S = 1 := by rw [ordNS_reducedMu]; norm_num
  have hmuT : reducedMu T = 0 := by rw [ordNS_reducedMu]; norm_num
  refine ⟨S, T, 2, hx, hT, ?_, ?_, ?_⟩
  · rw [hWS, hmuS]
    norm_num
  · rw [hWT, hmuT]
    norm_num
  · rw [hWS, hWT, hmuS, hmuT]
    norm_num

end
end Unitary
end Paper16
end NumericalSemigroup
