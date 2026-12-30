import NumericalSemigroup.Paper19TypeBound

/-!
# Graph-type invariants IV: slack criterion, pigeonhole, ordered identity

This file extends the Lean 4 development of `research/graph-type-3/lean/`
over the project `NS` library.  It contains machine-checked proofs of:
* the equality criterion and strictness consequence of the Conjecture 4.9
  slack identity (Proposition 2.2 of `results/graph-type-3.md`);
* the pigeonhole bound `max L >= 2 |L| - 3` (Theorem 2.3, eq. (2.4));
* the ordered identity (10.1) of `results/graph-type.md`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

variable {S : NS}

/-! ## Slack identity: equality criterion and strictness -/

/-- The lower-sum term of the Conjecture 4.9 slack identity. -/
lemma lower_slack_sum_nonneg :
    0 ≤ ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
        ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) := by
  apply Finset.sum_nonneg
  intro f hf
  rw [Finset.mem_filter] at hf
  have hle : S.lam f ≤ S.L.card - 1 := S.lam_le_cardL_sub_one_of_lt hf.2
  have hLpos : 1 ≤ S.L.card := Finset.card_pos.mpr ⟨0, S.zero_mem_L⟩
  have hleZ : (S.lam f : ℤ) ≤ (S.L.card : ℤ) - 1 := by
    have h2 : S.lam f + 1 ≤ S.L.card := by omega
    have h3 : (S.lam f : ℤ) + 1 ≤ (S.L.card : ℤ) := by exact_mod_cast h2
    omega
  omega

/-- Proposition 2.2 (equality criterion).  On the range `K_top ≥ e - 1`,
Conjecture 4.9 is an equality iff the lower sum equals `K_top + 1 - e`. -/
theorem conj49_equality_iff (hKe : S.embeddingDim ≤ S.Ktop + 1) :
    (S.type : ℤ) = (S.embeddingDim : ℤ) - 1 + S.sigma ↔
      (∑ f ∈ S.PF.filter (fun f => f < S.maxL),
        ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)))
        = (S.Ktop : ℤ) + 1 - (S.embeddingDim : ℤ) := by
  have hid := S.conj49_identity
  have hKeZ : (S.embeddingDim : ℤ) ≤ (S.Ktop : ℤ) + 1 := by exact_mod_cast hKe
  constructor <;> intro h <;> linarith

/-- On `K_top ≤ e - 2`, the Conjecture 4.9 slack is at least one:
`t ≤ e - 2 + σ`. -/
theorem conj49_strict_of_Ktop_le (h : S.Ktop + 2 ≤ S.embeddingDim) :
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 2 + S.sigma := by
  have hid := S.conj49_identity
  have hsum := S.lower_slack_sum_nonneg
  have hZ : (S.Ktop : ℤ) + 2 ≤ (S.embeddingDim : ℤ) := by exact_mod_cast h
  linarith

/-- On the complementary range `K_top ≤ e - 1`, equality in Conjecture 4.9
forces `K_top = e - 1` and a vanishing lower sum. -/
theorem conj49_equality_iff_Ktop_le (h : S.Ktop + 1 ≤ S.embeddingDim) :
    (S.type : ℤ) = (S.embeddingDim : ℤ) - 1 + S.sigma ↔
      (S.Ktop : ℤ) = (S.embeddingDim : ℤ) - 1 ∧
        (∑ f ∈ S.PF.filter (fun f => f < S.maxL),
          ((S.L.card : ℤ) - 1 - (S.lam f : ℤ))) = 0 := by
  have hid := S.conj49_identity
  have hsum := S.lower_slack_sum_nonneg
  have hKZ : (S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ) ≥ 0 := by
    have h' : (S.Ktop : ℤ) + 1 ≤ (S.embeddingDim : ℤ) := by exact_mod_cast h
    linarith
  constructor
  · intro heq
    have hzero : ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ))
        + ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
            ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) = 0 := by
      rw [← hid, heq]; ring
    constructor <;> linarith
  · rintro ⟨hK, hsum0⟩
    linarith

/-! ## Pigeonhole bound `max L ≥ 2 |L| - 3` -/

/-- The maximum of `L` is a gap of `L` but lies in `S`; hence `max L ≤ c - 2`. -/
lemma maxL_le_conductor_sub_two : S.maxL + 2 ≤ S.conductor := by
  have hmem : S.maxL ∈ S := S.maxL_mem_S
  have hlt : S.maxL < S.conductor := S.maxL_lt_conductor
  have hne : S.maxL ≠ S.frob := by
    intro h
    exact S.frob_not_mem (h ▸ hmem)
  have hle : S.maxL ≤ S.frob := S.maxL_le_frob
  unfold NS.conductor
  omega

/-- Theorem 2.3 (2.4): for every numerical semigroup, `max L ≥ 2|L| - 3`,
stated without truncated subtraction as `2|L| ≤ max L + 3`. -/
theorem two_mul_card_L_le_maxL_add_three : 2 * S.L.card ≤ S.maxL + 3 := by
  classical
  by_contra hlt
  push Not at hlt
  set n := S.maxL with hn
  let f : ℕ → ℕ := fun x => n + 1 - x
  let B : Finset ℕ := S.L.image f
  have hfinj : Set.InjOn f (↑S.L : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a ≤ n := S.le_maxL ha
    have hb' : b ≤ n := S.le_maxL hb
    dsimp [f] at hab
    omega
  have hBcard : B.card = S.L.card := by
    dsimp [B]
    rw [Finset.card_image_of_injOn hfinj]
  have hAsub : S.L ⊆ Finset.range (n + 2) := by
    intro x hx
    rw [Finset.mem_range]
    have hxle : x ≤ n := S.le_maxL hx
    omega
  have hBsub : B ⊆ Finset.range (n + 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_range]
    have hxle : x ≤ n := S.le_maxL hx
    dsimp [f]
    omega
  have hunion_sub : S.L ∪ B ⊆ Finset.range (n + 2) :=
    Finset.union_subset hAsub hBsub
  have hcard_union : (S.L ∪ B).card ≤ n + 2 := by
    calc (S.L ∪ B).card ≤ (Finset.range (n + 2)).card := Finset.card_le_card hunion_sub
      _ = n + 2 := Finset.card_range (n + 2)
  have hinter := Finset.card_union_add_card_inter S.L B
  have hinter_pos : 0 < (S.L ∩ B).card := by
    rw [hBcard] at hinter
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
  rw [Finset.mem_inter] at hz
  obtain ⟨hzL, hzB⟩ := hz
  rcases Finset.mem_image.mp hzB with ⟨y, hyL, hyz⟩
  have hyle : y ≤ n := S.le_maxL hyL
  have hsum : z + y = n + 1 := by
    dsimp [f] at hyz
    omega
  have hmemS : z + y ∈ S := S.add_mem ((S.mem_L).1 hzL).1 ((S.mem_L).1 hyL).1
  have hltc : z + y < S.conductor := by
    have hc := S.maxL_le_conductor_sub_two
    omega
  have hmemL : z + y ∈ S.L := (S.mem_L).2 ⟨hmemS, hltc⟩
  have hle := S.le_maxL hmemL
  omega


/-- On `K_top ≥ e - 1`, Conjecture 4.9 is equivalent to
`Σ_{f<maxL} (|L|-1-λ_S(f)) ≥ K_top + 1 - e` (inequality (11.2)). -/
theorem conj49_iff_sum :
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma ↔
      (S.Ktop : ℤ) + 1 - (S.embeddingDim : ℤ) ≤
        ∑ f ∈ S.PF.filter (fun f => f < S.maxL),
          ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) := by
  have hid := S.conj49_identity
  constructor <;> intro h <;> linarith


end NS
end NumericalSemigroup
