import NumericalSemigroup.Paper15TypeICore
/-!
# Paper 15: unconditional Type-I pair and triple combinatorics

The small-pair statement is expressed at the exact finite-multiset level used
by the paper.  The three representative sets are obtained in a realization by
choosing one pair multiset for each distinct decomposable Apéry value at
levels 2, 3 and 4; no semigroup-specific axiom is hidden in the model.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper15.TypeI

/-- Sum of an unordered pair of natural numbers. -/
def pairSumN (p : Sym2 ℕ) : ℕ :=
  Sym2.lift ⟨fun a b => a + b, fun a b => Nat.add_comm a b⟩ p

/-- Unordered pair multisets from `Δ` with sum below `τ`. -/
def smallPairs (Δ : Finset ℕ) (τ : ℕ) : Finset (Sym2 ℕ) :=
  Δ.sym2.filter (fun p => pairSumN p < τ)

lemma mem_smallPairs {Δ : Finset ℕ} {τ : ℕ} {p : Sym2 ℕ} :
    p ∈ smallPairs Δ τ ↔ p ∈ Δ.sym2 ∧ pairSumN p < τ := Finset.mem_filter

/-- The representative data in the proof of `lem:smallpair`. -/
structure SmallPairModel where
  Δ : Finset ℕ
  V : Finset ℕ
  τ : ℕ
  a : ℕ
  u : ℕ
  b2 : ℕ
  rep2 : Finset (Sym2 ℕ)
  rep3 : Finset (Sym2 ℕ)
  rep4 : Finset (Sym2 ℕ)
  rep2_small : rep2 ⊆ smallPairs Δ τ
  reps_sub : rep2 ∪ rep3 ∪ rep4 ⊆ (Δ ∪ V).sym2
  rep3_not_small : Disjoint rep3 (smallPairs Δ τ)
  rep4_not_small : Disjoint rep4 (smallPairs Δ τ)
  disjoint23 : Disjoint rep2 rep3
  disjoint24 : Disjoint rep2 rep4
  disjoint34 : Disjoint rep3 rep4
  card2 : rep2.card = a
  card3 : rep3.card = u
  card4 : rep4.card = b2

namespace SmallPairModel

variable (M : SmallPairModel)

lemma rep2_card_small_inter :
    smallPairs M.Δ M.τ ∩ M.rep2 = M.rep2 :=
  Finset.inter_eq_right.mpr M.rep2_small

lemma small_inter_reps : smallPairs M.Δ M.τ ∩ (M.rep2 ∪ M.rep3 ∪ M.rep4) = M.rep2 := by
  have h3 : smallPairs M.Δ M.τ ∩ M.rep3 = ∅ := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_iff_inter_eq_empty.mp M.rep3_not_small
  have h4 : smallPairs M.Δ M.τ ∩ M.rep4 = ∅ := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_iff_inter_eq_empty.mp M.rep4_not_small
  rw [Finset.union_assoc, Finset.inter_union_distrib_left,
    Finset.inter_union_distrib_left, rep2_card_small_inter, h3, h4]
  simp

lemma reps_card : (M.rep2 ∪ M.rep3 ∪ M.rep4).card = M.a + M.u + M.b2 := by
  have h34 : Disjoint (M.rep2 ∪ M.rep3) M.rep4 :=
    Finset.disjoint_union_left.mpr ⟨M.disjoint24, M.disjoint34⟩
  rw [Finset.card_union_of_disjoint h34,
    Finset.card_union_of_disjoint M.disjoint23, M.card2, M.card3, M.card4]

lemma small_residual_card :
    (smallPairs M.Δ M.τ \ (M.rep2 ∪ M.rep3 ∪ M.rep4)).card + M.a =
      (smallPairs M.Δ M.τ).card := by
  have h := Finset.card_sdiff_add_card_inter (smallPairs M.Δ M.τ)
    (M.rep2 ∪ M.rep3 ∪ M.rep4)
  rw [small_inter_reps, M.card2] at h
  exact h

lemma small_residual_subset :
    smallPairs M.Δ M.τ \ (M.rep2 ∪ M.rep3 ∪ M.rep4) ⊆
      (M.Δ ∪ M.V).sym2 \ (M.rep2 ∪ M.rep3 ∪ M.rep4) := by
  intro p hp
  rw [Finset.mem_sdiff] at hp ⊢
  refine ⟨?_, hp.2⟩
  have hs := hp.1
  rw [mem_smallPairs] at hs
  rw [Finset.mem_sym2_iff] at hs ⊢
  intro x hx
  exact Finset.mem_union_left M.V (hs.1 x hx)

/-- `lem:smallpair`: `P_small ≤ S_* = U-u-b₂`. -/
theorem lem_smallpair :
    (smallPairs M.Δ M.τ).card ≤ (M.Δ ∪ M.V).sym2.card - M.u - M.b2 := by
  have hres := small_residual_card M
  have hsub := Finset.card_le_card (small_residual_subset M)
  have hrep := reps_card M
  have hinter : (M.Δ ∪ M.V).sym2 ∩ (M.rep2 ∪ M.rep3 ∪ M.rep4) =
      M.rep2 ∪ M.rep3 ∪ M.rep4 := Finset.inter_eq_right.mpr M.reps_sub
  have hcard := Finset.card_sdiff_add_card_inter ((M.Δ ∪ M.V).sym2)
    (M.rep2 ∪ M.rep3 ∪ M.rep4)
  rw [hinter, hrep] at hcard
  omega

end SmallPairModel

/-- The largest `h ≤ S` with `C(h+1,2) ≤ S`; this agrees with the paper's
unbounded maximum because `h ≤ C(h+1,2)` whenever the latter is at most `S`. -/
def hmax (S : ℕ) : ℕ := Nat.findGreatest (fun h => Nat.choose (h + 1) 2 ≤ S) S

lemma self_le_choose_succ_two (h : ℕ) : h ≤ Nat.choose (h + 1) 2 := by
  by_cases hh : h = 0
  · subst h
    decide
  · simp only [Nat.choose_two_right, Nat.add_sub_cancel]
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
    have hh1 : 1 ≤ h := by omega
    calc
      h * 2 ≤ h * (h + 1) := Nat.mul_le_mul_left h (by omega)
      _ = (h + 1) * h := Nat.mul_comm _ _

lemma le_hmax {S h : ℕ} (hh : Nat.choose (h + 1) 2 ≤ S) : h ≤ hmax S := by
  apply Nat.le_findGreatest
  · exact le_trans (self_le_choose_succ_two h) hh
  · exact hh

lemma hmax_spec (S : ℕ) : Nat.choose (hmax S + 1) 2 ≤ S := by
  unfold hmax
  exact Nat.findGreatest_spec (P := fun h => Nat.choose (h + 1) 2 ≤ S)
    (m := 0) (n := S) (Nat.zero_le S) (by norm_num)

end Paper15.TypeI
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper15.TypeI

/-- `T₀ = ceil(τ/2)` for natural `τ`. -/
def T0 (τ : ℕ) : ℕ := (τ + 1) / 2

lemma T0_bounds (τ : ℕ) : τ ≤ 2 * T0 τ ∧ 2 * T0 τ ≤ τ + 1 := by
  have hdiv := Nat.div_add_mod (τ + 1) 2
  have hmod := Nat.mod_lt (τ + 1) (by norm_num : 0 < 2)
  unfold T0
  omega

lemma prefix_sym2_subset_smallPairs (Δ : Finset ℕ) (τ : ℕ) :
    (Δ.filter (fun d => d < T0 τ)).sym2 ⊆ smallPairs Δ τ := by
  intro p hp
  induction p using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sym2_iff] at hp
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    rw [mem_smallPairs, Finset.mem_sym2_iff]
    refine ⟨fun x hx => ?_, ?_⟩
    · exact (Finset.mem_filter.mp (hp x hx)).1
    · have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hT := T0_bounds τ
      simp only [pairSumN, Sym2.lift_mk]
      omega

lemma prefix_card_le_hmax {Δ : Finset ℕ} {τ S : ℕ}
    (hsmall : (smallPairs Δ τ).card ≤ S) :
    (Δ.filter (fun d => d < T0 τ)).card ≤ hmax S := by
  apply le_hmax
  rw [← Finset.card_sym2]
  exact le_trans (Finset.card_le_card (prefix_sym2_subset_smallPairs Δ τ)) hsmall

/-- Sum of an unordered pair of integers. -/
def pairSumZ (p : Sym2 ℤ) : ℤ :=
  Sym2.lift ⟨fun a b => a + b, fun a b => Int.add_comm a b⟩ p

/-- Integer small-pair version, used for negative level-two offsets. -/
def smallPairsZ (Δ : Finset ℤ) (τ : ℤ) : Finset (Sym2 ℤ) :=
  Δ.sym2.filter (fun p => pairSumZ p < τ)

/-- Distinct level-four candidate values with two level-one offsets and one
level-two offset `v`.  Only the upper level inequality is needed for the
cardinality bound. -/
def dvPairs (Δ : Finset ℤ) (τ v : ℤ) : Finset (Sym2 ℤ) :=
  Δ.sym2.filter (fun p => pairSumZ p + v < τ)

def dvValues (Δ : Finset ℤ) (τ v : ℤ) : Finset ℤ :=
  (dvPairs Δ τ v).image (fun p => pairSumZ p + v)

lemma dvValues_eq_translate (Δ : Finset ℤ) (τ v : ℤ) :
    dvValues Δ τ v = ((dvPairs Δ τ v).image pairSumZ).image (fun s => s + v) := by
  simp [dvValues, Finset.image_image, Function.comp_def]

lemma dv_base_subset (Δ : Finset ℤ) (τ v : ℤ) :
    (dvPairs Δ τ v).image pairSumZ ⊆
      (smallPairsZ Δ τ).image pairSumZ ∪ Finset.Ico τ (τ - v) := by
  intro s hs
  rw [Finset.mem_image] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  have hp' := (Finset.mem_filter.mp hp)
  by_cases hsmall : pairSumZ p < τ
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp'.1, hsmall⟩, rfl⟩
  · apply Finset.mem_union_right
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

lemma dvValues_card_le (Δ : Finset ℤ) (τ v : ℤ) :
    (dvValues Δ τ v).card ≤ (smallPairsZ Δ τ).card + (-v).toNat := by
  rw [dvValues_eq_translate]
  have hinj : Function.Injective (fun s : ℤ => s + v) := by
    intro a b hab
    exact add_right_cancel hab
  rw [Finset.card_image_of_injective _ hinj]
  calc
    ((dvPairs Δ τ v).image pairSumZ).card ≤
        ((smallPairsZ Δ τ).image pairSumZ ∪ Finset.Ico τ (τ - v)).card :=
      Finset.card_le_card (dv_base_subset Δ τ v)
    _ ≤ ((smallPairsZ Δ τ).image pairSumZ).card + (Finset.Ico τ (τ - v)).card :=
      Finset.card_union_le _ _
    _ ≤ (smallPairsZ Δ τ).card + (-v).toNat := by
      have h1 := Finset.card_image_le (s := smallPairsZ Δ τ) (f := pairSumZ)
      have h2 : (Finset.Ico τ (τ - v)).card = (-v).toNat := by
        rw [Int.card_Ico]
        congr 1
        omega
      omega

lemma dvValues_card_le_sym2 (Δ : Finset ℤ) (τ v : ℤ) :
    (dvValues Δ τ v).card ≤ Δ.sym2.card := by
  exact le_trans Finset.card_image_le
    (Finset.card_le_card (Finset.filter_subset _ _))

lemma dvValues_card_uniform {Δ : Finset ℤ} {τ ρ S : ℕ} {v : ℤ}
    (hsmall : (smallPairsZ Δ (τ : ℤ)).card ≤ S) (hv : -(ρ : ℤ) ≤ v) :
    (dvValues Δ (τ : ℤ) v).card ≤ min Δ.sym2.card (S + ρ) := by
  apply le_min (dvValues_card_le_sym2 Δ (τ : ℤ) v)
  have hneg : (-v).toNat ≤ ρ := by
    exact Int.toNat_le_toNat (show -v ≤ (ρ : ℤ) by omega)
  exact le_trans (dvValues_card_le Δ (τ : ℤ) v) (by omega)

/-- All `Δ²V` candidate values, grouped by the chosen `v ∈ V`. -/
def deltaTwoV (Δ V : Finset ℤ) (τ : ℤ) : Finset ℤ :=
  V.biUnion (fun v => dvValues Δ τ v)

lemma deltaTwoV_card_uniform {Δ V : Finset ℤ} {τ ρ S : ℕ}
    (hsmall : (smallPairsZ Δ (τ : ℤ)).card ≤ S)
    (hV : ∀ v ∈ V, -(ρ : ℤ) ≤ v) :
    (deltaTwoV Δ V (τ : ℤ)).card ≤ V.card * min Δ.sym2.card (S + ρ) := by
  unfold deltaTwoV
  calc
    (V.biUnion (fun v => dvValues Δ (τ : ℤ) v)).card ≤
        ∑ v ∈ V, (dvValues Δ (τ : ℤ) v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ V, min Δ.sym2.card (S + ρ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact dvValues_card_uniform hsmall (hV v hv)
    _ = V.card * min Δ.sym2.card (S + ρ) := by simp

end Paper15.TypeI

namespace Paper15.TypeI

/-- Integer prefix at `T₀`, including the empty/negative-`τ` edge cases. -/
def T0Z (τ : ℤ) : ℤ := (τ + 1) / 2

lemma T0Z_bounds (τ : ℤ) : τ ≤ 2 * T0Z τ ∧ 2 * T0Z τ ≤ τ + 1 := by
  unfold T0Z
  omega

lemma prefixZ_sym2_subset_smallPairsZ (Δ : Finset ℤ) (τ : ℤ) :
    (Δ.filter (fun d => d < T0Z τ)).sym2 ⊆ smallPairsZ Δ τ := by
  intro p hp
  induction p using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sym2_iff] at hp
    rw [smallPairsZ, Finset.mem_filter, Finset.mem_sym2_iff]
    refine ⟨fun x hx => (Finset.mem_filter.mp (hp x hx)).1, ?_⟩
    have ha := (Finset.mem_filter.mp (hp a (by simp))).2
    have hb := (Finset.mem_filter.mp (hp b (by simp))).2
    have hT := T0Z_bounds τ
    simp only [pairSumZ, Sym2.lift_mk]
    omega

lemma prefixZ_card_le_hmax {Δ : Finset ℤ} {τ : ℤ} {S : ℕ}
    (hsmall : (smallPairsZ Δ τ).card ≤ S) :
    (Δ.filter (fun d => d < T0Z τ)).card ≤ hmax S := by
  apply le_hmax
  rw [← Finset.card_sym2]
  exact le_trans (Finset.card_le_card (prefixZ_sym2_subset_smallPairsZ Δ τ)) hsmall

/-- Values with one level-one offset and an unordered pair of level-two
offsets, satisfying the lower-window necessary inequality. -/
def dvvPairs (Δ : Finset ℤ) (ρ : ℕ) (w : Sym2 ℤ) : Finset ℤ :=
  Δ.filter (fun d => d + pairSumZ w < -(ρ : ℤ))

def dvvValues (Δ : Finset ℤ) (ρ : ℕ) (w : Sym2 ℤ) : Finset ℤ :=
  (dvvPairs Δ ρ w).image (fun d => d + pairSumZ w)

lemma dvv_pairs_subset_prefix {Δ : Finset ℤ} {τ ρ : ℕ} {w : Sym2 ℤ}
    (hpos : ∀ d ∈ Δ, 1 ≤ d) (hw : ∀ v ∈ w, -(ρ : ℤ) ≤ v)
    (hρT : (ρ : ℤ) < T0Z (τ : ℤ)) :
    dvvPairs Δ ρ w ⊆ Δ.filter (fun d => d < T0Z (τ : ℤ)) := by
  intro d hd
  rw [dvvPairs, Finset.mem_filter] at hd
  rw [Finset.mem_filter]
  refine ⟨hd.1, ?_⟩
  induction w using Sym2.ind with
  | _ v₁ v₂ =>
    have h1 := hw v₁ (by simp)
    have h2 := hw v₂ (by simp)
    simp only [pairSumZ, Sym2.lift_mk] at hd
    omega

lemma dvv_pairs_subset_interval {Δ : Finset ℤ} {ρ : ℕ} {w : Sym2 ℤ}
    (hpos : ∀ d ∈ Δ, 1 ≤ d) (hw : ∀ v ∈ w, -(ρ : ℤ) ≤ v) :
    dvvPairs Δ ρ w ⊆ Finset.Ico (1 : ℤ) (ρ : ℤ) := by
  intro d hd
  rw [dvvPairs, Finset.mem_filter] at hd
  induction w using Sym2.ind with
  | _ v₁ v₂ =>
    have h1 := hw v₁ (by simp)
    have h2 := hw v₂ (by simp)
    have hdpos := hpos d hd.1
    simp only [pairSumZ, Sym2.lift_mk] at hd
    exact Finset.mem_Ico.mpr ⟨hdpos, by omega⟩

lemma dvvValues_card_uniform {Δ : Finset ℤ} {τ ρ S : ℕ} {w : Sym2 ℤ}
    (hpos : ∀ d ∈ Δ, 1 ≤ d) (hw : ∀ v ∈ w, -(ρ : ℤ) ≤ v)
    (hρT : (ρ : ℤ) < T0Z (τ : ℤ))
    (hsmall : (smallPairsZ Δ (τ : ℤ)).card ≤ S) :
    (dvvValues Δ ρ w).card ≤ min (hmax S) (ρ - 1) := by
  apply le_min
  · calc
      (dvvValues Δ ρ w).card ≤ (dvvPairs Δ ρ w).card := Finset.card_image_le
      _ ≤ (Δ.filter (fun d => d < T0Z (τ : ℤ))).card :=
        Finset.card_le_card (dvv_pairs_subset_prefix hpos hw hρT)
      _ ≤ hmax S := prefixZ_card_le_hmax hsmall
  · calc
      (dvvValues Δ ρ w).card ≤ (dvvPairs Δ ρ w).card := Finset.card_image_le
      _ ≤ (Finset.Ico (1 : ℤ) (ρ : ℤ)).card :=
        Finset.card_le_card (dvv_pairs_subset_interval hpos hw)
      _ = ρ - 1 := by
        rw [Int.card_Ico]
        congr 1
        omega

/-- All `ΔV²` values, grouped by unordered level-two pairs. -/
def deltaVV (Δ V : Finset ℤ) (ρ : ℕ) : Finset ℤ :=
  V.sym2.biUnion (fun w => dvvValues Δ ρ w)

lemma deltaVV_card_uniform {Δ V : Finset ℤ} {τ ρ S : ℕ}
    (hpos : ∀ d ∈ Δ, 1 ≤ d) (hV : ∀ v ∈ V, -(ρ : ℤ) ≤ v)
    (hρT : (ρ : ℤ) < T0Z (τ : ℤ))
    (hsmall : (smallPairsZ Δ (τ : ℤ)).card ≤ S) :
    (deltaVV Δ V ρ).card ≤ V.sym2.card * min (hmax S) (ρ - 1) := by
  unfold deltaVV
  calc
    (V.sym2.biUnion (fun w => dvvValues Δ ρ w)).card ≤
        ∑ w ∈ V.sym2, (dvvValues Δ ρ w).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ V.sym2, min (hmax S) (ρ - 1) := by
      apply Finset.sum_le_sum
      intro w hw
      apply dvvValues_card_uniform hpos _ hρT hsmall
      intro v hv
      rw [Finset.mem_sym2_iff] at hw
      exact hV v (hw v hv)
    _ = V.sym2.card * min (hmax S) (ρ - 1) := by simp

end Paper15.TypeI

end NumericalSemigroup
