import NumericalSemigroup.M3LeafZ2

/-!
# Fixed-assignment map for the support-branch tree bridge

We translate the checker's `fixed : List (Nat × Nat)` (a partial assignment
of support variables, in the order they were branched on) to the semantic
`Fixed p c : Fin (numPairs p c) → Option Bool` map used by `TreeValid`.
-/

open scoped BigOperators
open NumericalSemigroup

namespace GeneralProfilesD7
namespace Q7Small

noncomputable section

open GeneralProfilesQ7Small

/-- All values stored in the checker `fixed` list are `0` or `1`. -/
def FixedSpec (fixed : List (Nat × Nat)) : Prop :=
  ∀ kv ∈ fixed, kv.2 = 0 ∨ kv.2 = 1

/-- Semantic fixed-assignment map induced by a checker `fixed` list. -/
def fixedOf {p : List Nat} {c : Cell} (fixed : List (Nat × Nat)) : Fixed p c :=
  fun k => if GeneralProfilesQ7Small.isFixed fixed k.val then
      some (GeneralProfilesQ7Small.fixedVal fixed k.val == 1) else none

lemma isFixed_nodup_cons (k' v : Nat) (rest : List (Nat × Nat)) (k : Nat) :
    GeneralProfilesQ7Small.isFixed ((k', v) :: rest) k =
      ((k' == k) || GeneralProfilesQ7Small.isFixed rest k) := rfl

lemma fixedVal_cons (k' v : Nat) (rest : List (Nat × Nat)) (k : Nat) :
    GeneralProfilesQ7Small.fixedVal ((k', v) :: rest) k =
      if k' == k then v else GeneralProfilesQ7Small.fixedVal rest k := by
  unfold GeneralProfilesQ7Small.fixedVal
  rfl

lemma fixedVal_mem_01 {fixed : List (Nat × Nat)} (h : FixedSpec fixed) (k : Nat) :
    GeneralProfilesQ7Small.fixedVal fixed k = 0 ∨
      GeneralProfilesQ7Small.fixedVal fixed k = 1 := by
  induction fixed with
  | nil => left; rfl
  | cons kv rest ih =>
      rcases kv with ⟨k', v⟩
      have hv := h (k', v) (by simp)
      have hrest : FixedSpec rest := fun x hx => h x (by simp [hx])
      have hrec := ih hrest
      rw [fixedVal_cons]
      by_cases hk : k' = k
      · simp [hk, hv]
      · have hb : (k' == k) = false := by simp [Nat.beq_eq, hk]
        simp [hb, hrec]

lemma fixedVal_eq_zero_of_not_isFixed {fixed : List (Nat × Nat)} {k : Nat}
    (h : GeneralProfilesQ7Small.isFixed fixed k = false) :
    GeneralProfilesQ7Small.fixedVal fixed k = 0 := by
  induction fixed with
  | nil => rfl
  | cons kv rest ih =>
      rcases kv with ⟨k', v⟩
      rw [isFixed_nodup_cons] at h
      rw [fixedVal_cons]
      rw [Bool.or_eq_false_iff] at h
      have hb : (k' == k) = false := h.1
      simp [hb, ih h.2]

lemma fixedOf_eq_none_iff {p : List Nat} {c : Cell} {fixed : List (Nat × Nat)}
    {k : Fin (numPairs p c)} :
    fixedOf (p:=p) (c:=c) fixed k = none ↔
      GeneralProfilesQ7Small.isFixed fixed k.val = false := by
  unfold fixedOf
  cases GeneralProfilesQ7Small.isFixed fixed k.val <;> simp

lemma fixedVal_fixedOf {p : List Nat} {c : Cell} {fixed : List (Nat × Nat)}
    (h : FixedSpec fixed) (k : Fin (numPairs p c)) :
    fixedVal (fixedOf (p:=p) (c:=c) fixed) k =
      (GeneralProfilesQ7Small.fixedVal fixed k.val : ℚ) := by
  unfold fixedVal
  unfold fixedOf
  cases hfix : GeneralProfilesQ7Small.isFixed fixed k.val with
  | false =>
      simp [fixedVal_eq_zero_of_not_isFixed hfix]
  | true =>
      simp only
      have hmem := fixedVal_mem_01 h k.val
      rcases hmem with h0 | h1
      · simp [h0]
      · simp [h1]

lemma fixedVal_fixedOf_le_one {p : List Nat} {c : Cell} {fixed : List (Nat × Nat)}
    (h : FixedSpec fixed) (k : Fin (numPairs p c)) :
    fixedVal (fixedOf (p:=p) (c:=c) fixed) k = 0 ∨
      fixedVal (fixedOf (p:=p) (c:=c) fixed) k = 1 := by
  rw [fixedVal_fixedOf h k]
  have hmem := fixedVal_mem_01 h k.val
  rcases hmem with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

lemma fixedOf_cons_zero {p : List Nat} {c : Cell} (fixed : List (Nat × Nat))
    (z : Nat) (hz : z < numPairs p c) :
    fixedOf (p:=p) (c:=c) ((z, 0) :: fixed) =
      Function.update (fixedOf (p:=p) (c:=c) fixed) ⟨z, hz⟩ (some false) := by
  funext k
  by_cases hk : k.val = z
  · have hkfin : k = ⟨z, hz⟩ := Fin.ext hk
    subst hkfin
    simp [fixedOf, isFixed_nodup_cons, fixedVal_cons]
  · have hne : k ≠ ⟨z, hz⟩ := fun hh => hk (congrArg Fin.val hh)
    have hbz : (z == k.val) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      exact hk (Nat.beq_eq.mp hh).symm
    simp [fixedOf, isFixed_nodup_cons, fixedVal_cons, hbz, Function.update, hne]

lemma fixedOf_cons_one {p : List Nat} {c : Cell} (fixed : List (Nat × Nat))
    (z : Nat) (hz : z < numPairs p c) :
    fixedOf (p:=p) (c:=c) ((z, 1) :: fixed) =
      Function.update (fixedOf (p:=p) (c:=c) fixed) ⟨z, hz⟩ (some true) := by
  funext k
  by_cases hk : k.val = z
  · have hkfin : k = ⟨z, hz⟩ := Fin.ext hk
    subst hkfin
    simp [fixedOf, isFixed_nodup_cons, fixedVal_cons]
  · have hne : k ≠ ⟨z, hz⟩ := fun hh => hk (congrArg Fin.val hh)
    have hbz : (z == k.val) = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      exact hk (Nat.beq_eq.mp hh).symm
    simp [fixedOf, isFixed_nodup_cons, fixedVal_cons, hbz, Function.update, hne]

lemma fixedSpec_cons_zero {fixed : List (Nat × Nat)} (h : FixedSpec fixed) (z : Nat) :
    FixedSpec ((z, 0) :: fixed) := by
  intro kv hkv
  rcases List.mem_cons.mp hkv with rfl | hmem
  · left; rfl
  · exact h kv hmem

lemma fixedSpec_cons_one {fixed : List (Nat × Nat)} (h : FixedSpec fixed) (z : Nat) :
    FixedSpec ((z, 1) :: fixed) := by
  intro kv hkv
  rcases List.mem_cons.mp hkv with rfl | hmem
  · right; rfl
  · exact h kv hmem

lemma fixedSpec_nil : FixedSpec [] := by
  intro kv hkv; cases hkv

lemma fixedOf_nil (p : List Nat) (c : Cell) :
    fixedOf (p:=p) (c:=c) [] = (fun _ => none) := by
  funext k
  simp [fixedOf, GeneralProfilesQ7Small.isFixed]

end

end Q7Small
end GeneralProfilesD7
