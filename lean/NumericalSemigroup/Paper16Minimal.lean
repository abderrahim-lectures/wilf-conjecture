import NumericalSemigroup.Paper16M3EliahouGraph

/-! Minimal elements of the Apéry poset `Q(S)` (Marashdeh, Lemma 4.1, minimal part). -/

namespace NumericalSemigroup.NS

open Finset

/-- Convexity of the Apéry set with respect to the semigroup order. -/
theorem isApery_of_le {S : NS} {w z : ℕ}
    (hz : S.IsApery z) (hw : w ∈ S) (hwz : w ≤ z) (hzw : z - w ∈ S) : S.IsApery w := by
  refine ⟨hw, ?_⟩
  by_cases hwm : w < S.mult
  · exact Or.inl hwm
  · apply Or.inr
    intro hwsub
    have hm : S.mult ≤ w := by omega
    rcases hz.2 with hlt | hnot
    · omega
    · apply hnot
      have heq : z - S.mult = (w - S.mult) + (z - w) := by omega
      rw [heq]
      exact S.add_mem hwsub hzw

/-- The multiplicity itself is not an Apéry element. -/
theorem mult_not_mem_apery (S : NS) : S.mult ∉ S.apery := by
  intro hm
  rcases ((S.mem_apery).1 hm).2 with hlt | hnot
  · exact (Nat.lt_irrefl S.mult) hlt
  · apply hnot
    change S.mult - S.mult ∈ S.carrier
    rw [Nat.sub_self]
    exact S.zero_mem

/-- The multiplicity is primitive. -/
theorem isPrimitive_mult (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hmy := S.mult_le hy hypos
  have hmz := S.mult_le hz hzpos
  omega

/-- Positivity of embedding dimension. -/
theorem embeddingDim_pos (S : NS) : 0 < S.embeddingDim := by
  apply Finset.card_pos.mpr
  exact ⟨S.mult, S.mem_primitives.mpr S.isPrimitive_mult⟩

/-- Minimality in `Q(S)`. -/
def IsMinimalQ (S : NS) (x : ℕ) : Prop :=
  ¬∃ z ∈ S.Q, z < x ∧ x - z ∈ S

/-- The minimal elements of `Q(S)`. -/
noncomputable def minimalQ (S : NS) : Finset ℕ := by
  classical
  exact S.Q.filter S.IsMinimalQ

/-- Every primitive other than the multiplicity is Apéry. -/
theorem isApery_of_primitive_ne_mult {S : NS} {x : ℕ}
    (hx : S.IsPrimitive x) (hxm : x ≠ S.mult) : S.IsApery x := by
  refine ⟨hx.1, Or.inr ?_⟩
  intro hxsub
  apply hx.2.2 S.mult (x - S.mult) S.mult_mem hxsub S.mult_pos
  · have hle := S.mult_le hx.1 hx.2.1
    omega
  · have hle := S.mult_le hx.1 hx.2.1
    omega

/-- `Min Q(S) = P \ {m}`, proved directly from `IsPrimitive`. -/
theorem minimalQ_eq_primitives_erase_mult (S : NS) :
    S.minimalQ = S.primitives.erase S.mult := by
  classical
  ext x
  constructor
  · intro hx
    have hx' := Finset.mem_filter.mp hx
    have hxQ := mem_Q.mp hx'.1
    apply Finset.mem_erase.mpr
    have hxprim : S.IsPrimitive x := by
      refine ⟨((S.mem_apery).1 hxQ.1).1, Nat.pos_of_ne_zero hxQ.2, ?_⟩
      intro y z hy hz hypos hzpos hxyz
      have hzap : z ∈ S.apery := (S.mem_apery).2
        (isApery_right_of_add ((S.mem_apery).1 hxQ.1) hy hz hypos hzpos hxyz)
      apply hx'.2
      refine ⟨z, mem_Q.mpr ⟨hzap, by omega⟩, ?_, ?_⟩
      · omega
      · have heq : x - z = y := by omega
        rw [heq]
        exact hy
    have hxm : x ≠ S.mult := by
      intro hxm
      subst x
      exact S.mult_not_mem_apery hxQ.1
    exact ⟨hxm, S.mem_primitives.mpr hxprim⟩
  · intro hx
    rcases Finset.mem_erase.mp hx with ⟨hxm, hxp⟩
    have hxprim := S.mem_primitives.mp hxp
    apply Finset.mem_filter.mpr
    have hxap : x ∈ S.apery := (S.mem_apery).2
      (isApery_of_primitive_ne_mult hxprim hxm)
    have hxpos := hxprim.2.1
    refine ⟨mem_Q.mpr ⟨hxap, Nat.ne_of_gt hxpos⟩, ?_⟩
    intro hnon
    rcases hnon with ⟨z, hzQ, hzx, hdiff⟩
    have hzpos : 0 < z := Nat.pos_of_ne_zero (mem_Q.mp hzQ).2
    apply hxprim.2.2 z (x - z) ((S.mem_apery).1 (mem_Q.mp hzQ).1).1 hdiff hzpos
    · omega
    · omega

/-- `|Min Q(S)|=e-1`. -/
theorem card_minimalQ (S : NS) : S.minimalQ.card = S.embeddingDim - 1 := by
  rw [minimalQ_eq_primitives_erase_mult,
    Finset.card_erase_of_mem (S.mem_primitives.mpr S.isPrimitive_mult)]
  rfl

end NumericalSemigroup.NS
