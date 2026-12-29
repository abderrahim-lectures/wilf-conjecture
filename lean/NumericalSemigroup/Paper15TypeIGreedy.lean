import NumericalSemigroup.Paper15TypeITripleBound
/-!
# Soundness of the Type-I greedy interval packing

`PackingModel` contains only the actual combinatorial facts available for a
realized offset set: each triple has a class and a value, its value is in the
class window, and a class has at most `classCount` representatives.  The main
theorem proves the greedy bound from those facts, not by adding it as a field.
-/

namespace NumericalSemigroup
namespace Paper15.TypeI

namespace PrefixChoice

variable {k τ S : ℕ} (C : PrefixChoice k τ S)

lemma mem_sortedClasses {id : C.ClassId} : id ∈ C.sortedClasses ↔ id ∈ C.classes := by
  rw [sortedClasses]
  exact (List.mergeSort_perm C.classes.toList _).mem_iff.trans Finset.mem_toList

lemma sortedClasses_pairwise :
    C.sortedClasses.Pairwise (fun a b => C.classLower b ≤ C.classLower a) := by
  let r := fun a b : C.ClassId => C.classLower b ≤ C.classLower a
  letI : IsTrans C.ClassId r := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  letI : Std.Total r := ⟨fun a b => le_total (C.classLower b) (C.classLower a)⟩
  exact List.pairwise_mergeSort' r C.classes.toList

end PrefixChoice

open PrefixChoice

/-- Actual values assigned to the classes of a fixed prefix choice. -/
structure PackingModel {k τ S : ℕ} (ρ : ℕ) (C : PrefixChoice k τ S) where
  ι : Type
  [fintype : Fintype ι]
  Z : Finset ι
  classOf : ι → C.ClassId
  value : ι → ℕ
  class_mem : ∀ z ∈ Z, classOf z ∈ C.classes
  lower : ∀ z ∈ Z, C.classLower (classOf z) ≤ value z
  window_lower : ∀ z ∈ Z, τ ≤ value z
  global_lower : ∀ z ∈ Z, C.globalLower ≤ value z
  upper : ∀ z ∈ Z, value z < Wup τ ρ
  total_count : Z.card ≤ Nat.choose (k + 2) 3
  fiber_count : ∀ a, (Z.filter (fun z => classOf z = a)).card ≤ C.classCount a

namespace PackingModel

variable {k τ S : ℕ} {C : PrefixChoice k τ S} (M : PackingModel (ρ := ρ) C)

/-- Induction invariant for the greedy fold.  `P` is the already processed
value set, contained in `[B,W_up)`, and `used` is its current upper bound. -/
lemma greedy_aux (l : List C.ClassId)
    (hsorted : l.Pairwise (fun a b => C.classLower b ≤ C.classLower a))
    (hrest : ∀ z ∈ M.Z, M.classOf z ∈ l)
    (used : ℕ) (P : Finset ℕ) (B : ℕ)
    (hLB : ∀ a ∈ l, C.classLower a ≤ B)
    (hτB : τ ≤ B)
    (hused : used ≤ Wup τ ρ - B)
    (hPcard : P.card ≤ used)
    (hPsub : P ⊆ Finset.Ico B (Wup τ ρ)) :
    (P ∪ M.Z.image M.value).card ≤
      l.foldl (fun u a => u + C.allocation τ ρ u a) used := by
  induction l generalizing used P B M with
  | nil =>
      have hZ : M.Z = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hne
        obtain ⟨z, hz⟩ := hne
        exact (hrest z hz) |> List.not_mem_nil
      simpa [hZ] using hPcard
  | cons a tail ih =>
      have haTail : ∀ b ∈ tail, C.classLower b ≤ C.classLower a :=
        fun b hb => List.rel_of_pairwise_cons hsorted hb
      have haLB : C.classLower a ≤ B := hLB a (by simp)
      have htailLB : ∀ b ∈ tail, C.classLower b ≤ B := by
        intro b hb
        exact le_trans (haTail b hb) haLB
      have hmaxB : max τ (C.classLower a) ≤ B :=
        max_le hτB haLB
      have husedA : used ≤ Wup τ ρ - max τ (C.classLower a) := by omega
      let Zhead := M.Z.filter (fun z => M.classOf z = a)
      let Ztail := M.Z.filter (fun z => M.classOf z ≠ a)
      let H := Zhead.image M.value
      let T := Ztail.image M.value
      have hHsub : H ⊆ Finset.Ico (max τ (C.classLower a)) (Wup τ ρ) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hz' := Finset.mem_filter.mp hz
        have hlo := M.lower z hz'.1
        have hhi := M.upper z hz'.1
        rw [hz'.2] at hlo
        have hlo' : max τ (C.classLower a) ≤ M.value z :=
          max_le (M.window_lower z hz'.1) hlo
        exact Finset.mem_Ico.mpr ⟨hlo', hhi⟩
      have hHcard : H.card ≤ C.classCount a := by
        exact le_trans Finset.card_image_le (M.fiber_count a)
      have hPsubA : P ⊆ Finset.Ico (max τ (C.classLower a)) (Wup τ ρ) := by
        intro x hx
        have hx' := Finset.mem_Ico.mp (hPsub hx)
        exact Finset.mem_Ico.mpr ⟨by omega, hx'.2⟩
      have hP1sub : P ∪ H ⊆ Finset.Ico (max τ (C.classLower a)) (Wup τ ρ) :=
        Finset.union_subset hPsubA hHsub
      have hP1add : (P ∪ H).card ≤ used + C.classCount a := by
        calc
          (P ∪ H).card ≤ P.card + H.card := Finset.card_union_le _ _
          _ ≤ used + C.classCount a := Nat.add_le_add hPcard hHcard
      have hP1width : (P ∪ H).card ≤ Wup τ ρ - max τ (C.classLower a) := by
        calc
          (P ∪ H).card ≤ (Finset.Ico (max τ (C.classLower a)) (Wup τ ρ)).card :=
            Finset.card_le_card hP1sub
          _ = Wup τ ρ - max τ (C.classLower a) := Nat.card_Ico _ _
      have halloc : used + C.allocation τ ρ used a =
          min (used + C.classCount a) (Wup τ ρ - max τ (C.classLower a)) := by
        unfold PrefixChoice.allocation
        omega
      have hP1card : (P ∪ H).card ≤ used + C.allocation τ ρ used a := by
        rw [halloc]
        exact le_min hP1add hP1width
      have hused1 : used + C.allocation τ ρ used a ≤
          Wup τ ρ - max τ (C.classLower a) := by
        rw [halloc]
        exact min_le_right _ _
      have hrestT : ∀ z ∈ Ztail, M.classOf z ∈ tail := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        have hmem := hrest z hz'.1
        rcases List.mem_cons.mp hmem with heq | htail
        · exact False.elim (hz'.2 heq)
        · exact htail
      have himage : M.Z.image M.value = H ∪ T := by
        ext y
        constructor
        · intro hy
          rw [Finset.mem_image] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          by_cases hza : M.classOf z = a
          · apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hza⟩, rfl⟩
          · apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hza⟩, rfl⟩
        · intro hy
          rcases Finset.mem_union.mp hy with hyH | hyT
          · rw [Finset.mem_image] at hyH
            obtain ⟨z, hz, rfl⟩ := hyH
            exact Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, rfl⟩
          · rw [Finset.mem_image] at hyT
            obtain ⟨z, hz, rfl⟩ := hyT
            exact Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, rfl⟩
      let Mtail : PackingModel ρ C :=
        { ι := M.ι
          Z := Ztail
          fintype := M.fintype
          classOf := M.classOf
          value := M.value
          class_mem := by
            intro z hz
            have hz' : z ∈ M.Z ∧ M.classOf z ≠ a := by simpa [Ztail] using hz
            exact M.class_mem z hz'.1
          lower := by
            intro z hz
            have hz' : z ∈ M.Z ∧ M.classOf z ≠ a := by simpa [Ztail] using hz
            exact M.lower z hz'.1
          window_lower := by
            intro z hz
            have hz' : z ∈ M.Z ∧ M.classOf z ≠ a := by simpa [Ztail] using hz
            exact M.window_lower z hz'.1
          global_lower := by
            intro z hz
            have hz' : z ∈ M.Z ∧ M.classOf z ≠ a := by simpa [Ztail] using hz
            exact M.global_lower z hz'.1
          upper := by
            intro z hz
            have hz' : z ∈ M.Z ∧ M.classOf z ≠ a := by simpa [Ztail] using hz
            exact M.upper z hz'.1
          total_count := by
            exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) M.total_count
          fiber_count := by
            intro b
            apply le_trans _ (M.fiber_count b)
            apply Finset.card_le_card
            intro z hz
            have hz' : z ∈ M.Z.filter (fun z => M.classOf z ≠ a) ∧
                M.classOf z = b := by simpa [Ztail] using hz
            rw [Finset.mem_filter]
            exact ⟨(Finset.mem_filter.mp hz'.1).1, hz'.2⟩ }
      have hrec := ih Mtail (List.pairwise_cons.mp hsorted).2 (by simpa [Mtail] using hrestT)
        (used + C.allocation τ ρ used a) (P ∪ H) (max τ (C.classLower a))
        (fun b hb => le_trans (haTail b hb) (le_max_right _ _))
        (le_max_left _ _) hused1 hP1card hP1sub

      rw [himage]
      simpa [Mtail, Ztail, T, List.foldl_cons, Finset.union_assoc] using hrec

/-- The greedy count bounds all actual distinct values in the packing. -/
theorem le_greedyCount : (M.Z.image M.value).card ≤ C.greedyCount τ ρ := by
  generalize hl : C.sortedClasses = l
  cases l with
  | nil =>
      have hrest : ∀ z ∈ M.Z, M.classOf z ∈ ([] : List C.ClassId) := by
        intro z hz
        rw [← hl]
        exact (mem_sortedClasses (C := C)).mpr (M.class_mem z hz)
      have hZ : M.Z = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hne
        obtain ⟨z, hz⟩ := hne
        exact (hrest z hz) |> List.not_mem_nil
      simp [PrefixChoice.greedyCount, hl, hZ]
  | cons a tail =>
      have hrest : ∀ z ∈ M.Z, M.classOf z ∈ a :: tail := by
        intro z hz
        rw [← hl]
        exact (mem_sortedClasses (C := C)).mpr (M.class_mem z hz)
      have hsorted : (a :: tail).Pairwise
          (fun x y => C.classLower y ≤ C.classLower x) := by
        rw [← hl]
        exact sortedClasses_pairwise C
      have hrec := greedy_aux M (a :: tail) hsorted hrest 0 ∅
        (max τ (C.classLower a))
        (by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact le_max_right _ _
          · exact le_trans (List.rel_of_pairwise_cons hsorted hb) (le_max_right _ _))
        (le_max_left _ _) (by simp) (by simp) (by simp)
      simpa [PrefixChoice.greedyCount, hl] using hrec

/-- The full capped prefix-choice bound. -/
theorem le_choiceBound : (M.Z.image M.value).card ≤ C.choiceBound τ ρ := by
  apply le_min
  · apply le_min M.le_greedyCount
    exact le_trans Finset.card_image_le M.total_count
  · have hsub : M.Z.image M.value ⊆
        Finset.Ico (max τ C.globalLower) (Wup τ ρ) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact Finset.mem_Ico.mpr ⟨max_le (M.window_lower z hz) (M.global_lower z hz),
        M.upper z hz⟩
    calc
      (M.Z.image M.value).card ≤
          (Finset.Ico (max τ C.globalLower) (Wup τ ρ)).card :=
        Finset.card_le_card hsub
      _ = Wup τ ρ - max τ C.globalLower := Nat.card_Ico _ _

/-- A realized prefix choice is bounded by the finite supremum `N_{Δ³}`. -/
theorem le_NDelta3 : (M.Z.image M.value).card ≤ NDelta3 k τ ρ S :=
  le_trans M.le_choiceBound (choiceBound_le_NDelta3 C)

end PackingModel
end Paper15.TypeI
end NumericalSemigroup
