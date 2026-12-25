import NumericalSemigroup.Q7BridgeHcoeff

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

noncomputable def yTypeFrom (wtype : List Nat) (L : Nat)
    (TO : List (Paper5Q7Sound2.TypeIdx × TypeInfo))
    (τ : Paper5Q7Sound2.TypeIdx) : ℚ := by
  classical
  exact if h : ∃ idx : Fin TO.length, (TO.get idx).1 = τ then
    -((wtype.getD (Classical.choose h).1 0 : ℚ) / (L : ℚ))
  else 0

lemma yTypeFrom_nonpos (wtype : List Nat) (L : Nat)
    (TO : List (Paper5Q7Sound2.TypeIdx × TypeInfo))
    (τ : Paper5Q7Sound2.TypeIdx) : yTypeFrom wtype L TO τ ≤ 0 := by
  classical
  unfold yTypeFrom
  by_cases h : ∃ idx : Fin TO.length, (TO.get idx).1 = τ
  · rw [dif_pos h]
    have hLpos : 0 ≤ (L : ℚ) := by positivity
    have hw : 0 ≤ (wtype.getD (Classical.choose h).1 0 : ℚ) := by positivity
    by_cases hL : (L : ℚ) = 0
    · simp [hL]
    · have : 0 ≤ (wtype.getD (Classical.choose h).1 0 : ℚ) / (L : ℚ) :=
        div_nonneg hw (le_of_lt (lt_of_le_of_ne hLpos (Ne.symm hL)))
      linarith
  · rw [dif_neg h]

lemma yTypeFrom_at (wtype : List Nat) (L : Nat)
    (TO : List (Paper5Q7Sound2.TypeIdx × TypeInfo))
    (hnd : (TO.map Prod.fst).Nodup)
    (i : Fin TO.length) :
    yTypeFrom wtype L TO (TO.get i).1 =
      -((wtype.getD i.1 0 : ℚ) / (L : ℚ)) := by
  classical
  have h : ∃ idx : Fin TO.length, (TO.get idx).1 = (TO.get i).1 := ⟨i, rfl⟩
  unfold yTypeFrom
  rw [dif_pos h]
  have hch := Classical.choose_spec h
  have hlen1 : (Classical.choose h).1 < (TO.map Prod.fst).length := by simp
  have hlen2 : i.1 < (TO.map Prod.fst).length := by simp
  have hget : (TO.map Prod.fst)[(Classical.choose h).1] =
      (TO.map Prod.fst)[i.1] := by
    simp only [List.getElem_map]
    simpa [List.get_eq_getElem] using hch
  have heqnat := (List.Nodup.getElem_inj_iff hnd).mp hget
  have heqfin : Classical.choose h = i := Fin.ext heqnat
  rw [heqfin]

lemma yTypeFrom_eq_zero_of_not_mem (wtype : List Nat) (L : Nat)
    (TO : List (Paper5Q7Sound2.TypeIdx × TypeInfo))
    {τ : Paper5Q7Sound2.TypeIdx}
    (hnot : τ ∉ TO.map Prod.fst) :
    yTypeFrom wtype L TO τ = 0 := by
  classical
  unfold yTypeFrom
  rw [dif_neg]
  intro h
  rcases h with ⟨i, hi⟩
  apply hnot
  rw [List.mem_map]
  refine ⟨TO.get i, ?_, hi⟩
  rw [List.get_eq_getElem]
  exact List.getElem_mem _

lemma list_map_sum_eq_fin_sum {α : Type} (l : List α) (g : α → ℚ) :
    (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons]
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      have h0 : (a :: t).get (0 : Fin (t.length + 1)) = a := rfl
      rw [h0, ih]
      rfl

lemma sum_typeIdx_eq_list_sum {f : Paper5Q7Sound2.TypeIdx → ℚ}
    {L : List Paper5Q7Sound2.TypeIdx}
    (hnd : L.Nodup) (hzero : ∀ τ, τ ∉ L → f τ = 0) :
    ∑ τ : Paper5Q7Sound2.TypeIdx, f τ = (L.map f).sum := by
  classical
  have h1 : (∑ τ : Paper5Q7Sound2.TypeIdx, f τ) =
      ∑ τ ∈ L.toFinset, f τ := by
    have hsub := Finset.sum_subset (s₁ := L.toFinset)
      (s₂ := (Finset.univ : Finset Paper5Q7Sound2.TypeIdx))
      (Finset.subset_univ _)
      (fun x hxuniv hxnot => by
        apply hzero x
        intro hxmem
        exact hxnot (by simpa using List.mem_toFinset.mpr hxmem))
    exact hsub.symm
  rw [h1]
  exact List.sum_toFinset f hnd

end Q7Bridge
