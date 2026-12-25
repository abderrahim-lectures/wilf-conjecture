import NumericalSemigroup.Paper32ValueDefs

/-!
# Paper 32, Proposition `prop:typed-wall`

We formalize the typed refinement for source parts typed `1` (the typings used
in the paper's proof are all-`1` on the source parts) and arbitrary target
type `δ ∈ {0,1}`.  `typedB` is the resulting typed `b`-matching value with zero
target capacities `z0, z1`.  The projection theorem `typedB_le_untyped` bounds
every typed flow by Paper 28's untyped matching; the matching lower witnesses
(13 for F1, 14 for F2) are recorded as the explicit certificate hypothesis
`hLower` (verified by the exact Python bridge).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper32

open Paper28

abbrev TypTgt (lam : List ℕ) := {ct : ℕ × Fin 2 // ct.1 ∈ Paper28.targetSet lam}

def typTgtEquiv (lam : List ℕ) : TypTgt lam ≃ Tgt lam × Fin 2 where
  toFun ct := (⟨ct.1.1, ct.2⟩, ct.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv ct := by cases ct; rfl
  right_inv p := by rfl

noncomputable instance typTgtFintype (lam : List ℕ) : Fintype (TypTgt lam) :=
  Fintype.ofEquiv (Tgt lam × Fin 2) (typTgtEquiv lam).symm

instance typTgtDecEq (lam : List ℕ) : DecidableEq (TypTgt lam) :=
  fun a b => by classical exact inferInstance

def typedTgtCap (lam : List ℕ) (z0 z1 : ℕ) : TypTgt lam → ℕ :=
  fun ct =>
    if ct.1.1 = 0 then (if ct.1.2 = 0 then z0 else z1)
    else if ct.1.2 = 1 then Paper28.lamCount lam ct.1.1 else 0

def typedRel (q : ℕ) (lam : List ℕ) : Src lam → TypTgt lam → Prop :=
  fun p ct => bAllowedBits q p.1.1 p.1.2 ct.1.1 1 1 ct.1.2

noncomputable def typedB (q : ℕ) (lam : List ℕ) (z0 z1 : ℕ) : ℕ :=
  bipMaxFlow (srcCap lam) (typedTgtCap lam z0 z1) (typedRel q lam)

lemma sum_typTgt_eq (lam : List ℕ) (F : TypTgt lam → ℕ) :
    (∑ ct : TypTgt lam, F ct) =
      ∑ c : Tgt lam, ∑ t : Fin 2, F ⟨(c.1, t), c.2⟩ := by
  classical
  rw [← Fintype.sum_prod_type (f := fun p : Tgt lam × Fin 2 => F ⟨(p.1.1, p.2), p.1.2⟩)]
  exact Fintype.sum_equiv (typTgtEquiv lam) _ _ (fun ct => by rfl)

theorem typedB_le_untyped (q m : ℕ) (lam : List ℕ) (z0 z1 : ℕ)
    (hlam : ∀ a ∈ lam, 1 ≤ a ∧ a ≤ q - 1)
    (hz : z0 + z1 = m - 1 - lam.length) :
    typedB q lam z0 z1 ≤ Paper28.BMatching q m lam := by
  classical
  have hB := BMatching_eq_BipB q m lam
  unfold typedB
  rw [hB]
  apply bipMaxFlow_le_of_bound (srcCap lam) (typedTgtCap lam z0 z1) (typedRel q lam)
  intro f hf
  let g : Src lam → Tgt lam → ℕ := fun p c => ∑ t : Fin 2, f p ⟨(c.1, t), c.2⟩
  have hzero : ∀ p c, ¬ bRel q lam p c → g p c = 0 := by
    intro p c hnot
    unfold g
    apply Finset.sum_eq_zero
    intro t _
    apply hf.1
    intro hR
    have hp := p.2
    unfold Paper28.sourcePairs at hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have ha_mem : p.1.1 ∈ lam := by simpa using hp.1.1
    have hb_mem : p.1.2 ∈ lam := by simpa using hp.1.2
    have ha := hlam p.1.1 ha_mem
    have hb := hlam p.1.2 hb_mem
    have hba := bAllowed_of_bits ha.2 hb.2 hR
    exact hnot hba
  have hrow : ∀ p : Src lam, ∑ c : Tgt lam, g p c ≤ srcCap lam p := by
    intro p
    have h1 : ∑ c : Tgt lam, g p c = ∑ ct : TypTgt lam, f p ct := by
      unfold g
      exact (sum_typTgt_eq lam (fun ct => f p ct)).symm
    rw [h1]
    exact hf.2.1 p
  have hcol : ∀ c : Tgt lam,
      ∑ p : Src lam, g p c ≤ tgtCapZ lam (m - 1 - lam.length) c := by
    intro c
    have hsum : ∑ p : Src lam, g p c =
        ∑ t : Fin 2, ∑ p : Src lam, f p ⟨(c.1, t), c.2⟩ := by
      unfold g
      rw [Finset.sum_comm]
    rw [hsum]
    calc
      ∑ t : Fin 2, ∑ p : Src lam, f p ⟨(c.1, t), c.2⟩
          ≤ ∑ t : Fin 2, typedTgtCap lam z0 z1 ⟨(c.1, t), c.2⟩ :=
            Finset.sum_le_sum (fun t _ => hf.2.2 _)
      _ = tgtCapZ lam (m - 1 - lam.length) c := by
            rw [Fin.sum_univ_two]
            unfold typedTgtCap tgtCapZ
            by_cases hc : c.1 = 0
            · simp [hc, hz]
            · simp [hc]
  have hval : bipFlowValue g = bipFlowValue f := by
    unfold bipFlowValue
    apply Finset.sum_congr rfl
    intro p _
    exact (sum_typTgt_eq lam (fun ct => f p ct)).symm
  have hg : IsBipFlow (srcCap lam) (tgtCapZ lam (m - 1 - lam.length)) (bRel q lam) g :=
    ⟨hzero, hrow, hcol⟩
  have hle := bipFlowValue_le_max (srcCap lam) (tgtCapZ lam (m - 1 - lam.length))
    (bRel q lam) hg
  rw [hval] at hle
  exact hle

/-- Paper 32, Proposition `prop:typed-wall`: the typed value is 13 for F1 and
14 for F2 for every `q ≥ 26`, conditional on the explicit typed lower bounds
`hLower` (certificate checked by `verify_paper32_value.py`). -/
theorem prop_typed_wall_conditional (q : ℕ) (hq : 26 ≤ q)
    (hLower : 13 ≤ typedB q (f1List q) 5 0 ∧ 14 ≤ typedB q (f2List q) 5 0) :
    typedB q (f1List q) 5 0 = 13 ∧ typedB q (f2List q) 5 0 = 14 := by
  have hlam1 : ∀ a ∈ f1List q, 1 ≤ a ∧ a ≤ q - 1 := by
    intro a ha; simp [f1List] at ha; omega
  have hlam2 : ∀ a ∈ f2List q, 1 ≤ a ∧ a ≤ q - 1 := by
    intro a ha; simp [f2List] at ha; omega
  have hz1 : 5 + 0 = 20 - 1 - (f1List q).length := by
    rw [Paper28.f1_length]
  have hz2 : 5 + 0 = 21 - 1 - (f2List q).length := by
    rw [Paper28.f2_length]
  have hu1 := typedB_le_untyped q 20 (f1List q) 5 0 hlam1 hz1
  have hu2 := typedB_le_untyped q 21 (f2List q) 5 0 hlam2 hz2
  have hmw := Paper28.matchingwall
  have h1 := (hmw.1 q hq).1
  have h2 := (hmw.2.1 q hq).1
  constructor <;> omega

end Paper32
end NumericalSemigroup