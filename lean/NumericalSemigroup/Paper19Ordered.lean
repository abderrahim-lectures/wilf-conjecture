import NumericalSemigroup.Paper19OrderedBase

/-!
# The full ordered identity (10.1)

Formalizes Theorem 10 (10.1) of `results/graph-type.md` in its ordered form,
using the order-free `split_identity` of `Ordered.lean` and the increasing
enumeration `orderEmbOfFin` of the lower pseudo-Frobenius set.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

variable {S : NS}

/-- The increasing enumeration of the lower pseudo-Frobenius numbers
`f_1 < ... < f_s`, `s = t - K`. -/
noncomputable def enumLowerPF (S : NS) : Fin S.lowerPF.card ↪o ℕ :=
  S.lowerPF.orderEmbOfFin rfl

lemma enumLowerPF_mem (i : Fin S.lowerPF.card) :
    S.enumLowerPF i ∈ S.lowerPF := by
  unfold enumLowerPF
  exact Finset.orderEmbOfFin_mem _ _ i

lemma enumLowerPF_image_univ :
    Finset.univ.image (fun i : Fin S.lowerPF.card => S.enumLowerPF i) = S.lowerPF := by
  unfold enumLowerPF
  exact Finset.image_orderEmbOfFin_univ _ _

lemma card_fin_filter_lt (s d : ℕ) :
    (Finset.univ.filter (fun i : Fin s => (i : ℕ) < d)).card = min d s := by
  classical
  have himg : (Finset.univ.filter (fun i : Fin s => (i : ℕ) < d)).image
      (fun i : Fin s => (i : ℕ)) = Finset.range (min d s) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      have := i.isLt
      omega
    · intro hx
      rw [Finset.mem_range] at hx
      have hxd : x < d := by omega
      have hxs : x < s := by omega
      refine Finset.mem_image.mpr ⟨⟨x, hxs⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      simp [hxd]
  have hinj : Function.Injective (fun i : Fin s => (i : ℕ)) := Fin.val_injective
  rw [← Finset.card_image_of_injective _ hinj, himg, Finset.card_range]

/-- The set of the `min d s` smallest lower pseudo-Frobenius numbers. -/
noncomputable def firstLowerPF (S : NS) (d : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin S.lowerPF.card => (i : ℕ) < d)).image
    (fun i => S.enumLowerPF i)

lemma firstLowerPF_subset (d : ℕ) : S.firstLowerPF d ⊆ S.lowerPF := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  exact S.enumLowerPF_mem i

lemma firstLowerPF_card (d : ℕ) : (S.firstLowerPF d).card = min d S.lowerPF.card := by
  classical
  unfold firstLowerPF
  rw [Finset.card_image_of_injective]
  · exact card_fin_filter_lt S.lowerPF.card d
  · intro a b hab
    exact S.enumLowerPF.injective hab

/-- Sum of a function over `firstLowerPF d` as a filtered sum over `Fin s`. -/
lemma sum_firstLowerPF (d : ℕ) (F : ℕ → ℤ) :
    ∑ x ∈ S.firstLowerPF d, F x =
      ∑ i : Fin S.lowerPF.card, if (i : ℕ) < d then F (S.enumLowerPF i) else 0 := by
  classical
  unfold firstLowerPF
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
  · intro a _ b _ hab
    exact S.enumLowerPF.injective hab

/-- Sum over the complement `lowerPF \ firstLowerPF d` as a filtered sum over `Fin s`. -/
lemma sum_lowerPF_sdiff_first (d : ℕ) (F : ℕ → ℤ) :
    ∑ x ∈ S.lowerPF \ S.firstLowerPF d, F x =
      ∑ i : Fin S.lowerPF.card, if d ≤ (i : ℕ) then F (S.enumLowerPF i) else 0 := by
  classical
  have hset : S.lowerPF \ S.firstLowerPF d =
      (Finset.univ.filter (fun i : Fin S.lowerPF.card => ¬ ((i : ℕ) < d))).image
        (fun i => S.enumLowerPF i) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨hxlow, hxnot⟩ := hx
      have hxmem : x ∈ Finset.univ.image (fun i : Fin S.lowerPF.card => S.enumLowerPF i) := by
        rw [enumLowerPF_image_univ]; exact hxlow
      rcases Finset.mem_image.mp hxmem with ⟨i, _, rfl⟩
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hid
      apply hxnot
      unfold firstLowerPF
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid⟩, rfl⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_sdiff]
      constructor
      · exact S.enumLowerPF_mem i
      · intro hmem
        unfold firstLowerPF at hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
        rw [Finset.mem_filter] at hj
        have hij : j = i := S.enumLowerPF.injective hji
        subst hij
        exact hi.2 hj.2
  rw [hset, Finset.sum_image]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : (i : ℕ) < d
    · have hnot : ¬ d ≤ (i : ℕ) := by omega
      simp [h, hnot]
    · have hge : d ≤ (i : ℕ) := by omega
      simp [h, hge]
  · intro a _ b _ hab
    exact S.enumLowerPF.injective hab

/-- **Theorem 10 (10.1), ordered form.**  With `f_1 < ... < f_s` the lower
pseudo-Frobenius numbers (`s = t - K`) and `d = t + 1 - e`,
`W = Θ - Σ_{i=1}^{min(d,s)} λ_S(f_i) - max(0,d-s)|L|
     + Σ_{i=min(d,s)+1}^{s} (|L| - λ_S(f_i))`. -/
theorem ordered_identity (d : ℕ) (hd : S.type + 1 = S.embeddingDim + d) :
    S.W = S.Theta
      - (∑ i : Fin S.lowerPF.card,
          if (i : ℕ) < d then (S.lam (S.enumLowerPF i) : ℤ) else 0)
      - ((d - S.lowerPF.card : ℕ) : ℤ) * (S.L.card : ℤ)
      + (∑ i : Fin S.lowerPF.card,
          if d ≤ (i : ℕ) then ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ)) else 0) := by
  classical
  let A := S.firstLowerPF d
  have hAsub : A ⊆ S.lowerPF := S.firstLowerPF_subset d
  have hAcard : A.card = min d S.lowerPF.card := S.firstLowerPF_card d
  have hmain := S.split_identity d A hAsub hAcard hd
  rw [hmain]
  have hsumA := S.sum_firstLowerPF d (fun f => (S.lam f : ℤ))
  have hsumB := S.sum_lowerPF_sdiff_first d
    (fun f => ((S.L.card : ℤ) - (S.lam f : ℤ)))
  have hcardmin : ((d - A.card : ℕ) : ℤ) =
      ((d - S.lowerPF.card : ℕ) : ℤ) := by
    rw [hAcard]
    by_cases hds : d ≤ S.lowerPF.card
    · rw [min_eq_left hds, Nat.sub_self]
      have : d - S.lowerPF.card = 0 := by omega
      simp [this]
    · have hsd : S.lowerPF.card ≤ d := by omega
      rw [min_eq_right hsd]
  rw [← hsumA, ← hsumB]
  rw [hcardmin]


/-- Cardinality of the upper index segment `{d, ..., s-1}` in `Fin s`. -/
lemma card_fin_filter_ge (s d : ℕ) :
    (Finset.univ.filter (fun i : Fin s => d ≤ (i : ℕ))).card = s - d := by
  classical
  have himg : (Finset.univ.filter (fun i : Fin s => d ≤ (i : ℕ))).image
      (fun i : Fin s => (i : ℕ)) = Finset.Ico d s := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ico]
      exact ⟨hi.2, i.isLt⟩
    · intro hx
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_image.mpr ⟨⟨x, hx.2⟩, by rw [Finset.mem_filter]; simp [hx.1], rfl⟩
  have hinj : Function.Injective (fun i : Fin s => (i : ℕ)) := Fin.val_injective
  rw [← Finset.card_image_of_injective _ hinj, himg, Nat.card_Ico]

/-- **The tail lower bound (10.2).**  On `K_top ≤ e - 1` (so `d ≤ s`),
`W ≥ Θ - Σ_{i=1}^{d} λ_S(f_i) + (e - 1 - K_top)`; equivalently the
Conjecture 5.2 excess over Wilf is at least `e-1-K_top ≥ 1`. -/
theorem ordered_identity_tail_ge (d : ℕ) (hd : S.type + 1 = S.embeddingDim + d)
    (hK : S.Ktop + 1 ≤ S.embeddingDim) :
    S.Theta
      - (∑ i : Fin S.lowerPF.card,
          if (i : ℕ) < d then (S.lam (S.enumLowerPF i) : ℤ) else 0)
      + ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ))
      ≤ S.W := by
  classical
  have hslow : S.lowerPF.card = S.type - S.Ktop := by
    have h := S.type_eq_slow_add_Ktop
    have hc : S.lowerPF.card = S.slow := rfl
    omega
  have hds : d ≤ S.lowerPF.card := by omega
  have htail_ge : ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ)) ≤
      (∑ i : Fin S.lowerPF.card,
        if d ≤ (i : ℕ) then
          ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ)) else 0) := by
    let sf := Finset.univ.filter (fun i : Fin S.lowerPF.card => d ≤ (i : ℕ))
    have hrewrite : (∑ i : Fin S.lowerPF.card,
        if d ≤ (i : ℕ) then
          ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ)) else 0)
        = ∑ i ∈ sf, ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ)) := by
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hcard := card_fin_filter_ge S.lowerPF.card d
    have hterm : ∀ i ∈ sf, (1 : ℤ) ≤
        ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hlow : S.enumLowerPF i ∈ S.lowerPF := S.enumLowerPF_mem i
      have hlt : S.enumLowerPF i < S.maxL := (Finset.mem_filter.mp hlow).2
      have hle := S.lam_le_cardL_sub_one_of_lt hlt
      have hLpos : 1 ≤ S.L.card := Finset.card_pos.mpr ⟨0, S.zero_mem_L⟩
      have h2 : S.lam (S.enumLowerPF i) + 1 ≤ S.L.card := by omega
      have h3 : (S.lam (S.enumLowerPF i) : ℤ) + 1 ≤ (S.L.card : ℤ) := by
        exact_mod_cast h2
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    have hsum_one : ∑ i ∈ sf, (1 : ℤ) = (sf.card : ℤ) := by simp
    rw [hsum_one, hcard] at hsum_le
    have hsd : ((S.lowerPF.card - d : ℕ) : ℤ) =
        (S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ) := by
      have htZ : (S.type : ℤ) + 1 = (S.embeddingDim : ℤ) + (d : ℤ) := by
        exact_mod_cast hd
      have hslowZ : (S.lowerPF.card : ℤ) = (S.type : ℤ) - (S.Ktop : ℤ) := by
        have hsub : S.Ktop ≤ S.type := by omega
        have h := congrArg (fun n : ℕ => (n : ℤ)) hslow
        rw [Nat.cast_sub hsub] at h
        exact h
      have hdsZ : (d : ℤ) ≤ (S.lowerPF.card : ℤ) := by exact_mod_cast hds
      omega
    rwa [← hsd]
  rw [S.ordered_identity d hd]
  have hzero : ((d - S.lowerPF.card : ℕ) : ℤ) = 0 := by
    have : d - S.lowerPF.card = 0 := by omega
    simp [this]
  rw [hzero]
  linarith


end NS
end NumericalSemigroup
