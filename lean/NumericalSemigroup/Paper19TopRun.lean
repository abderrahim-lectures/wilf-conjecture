import NumericalSemigroup.Paper19Section2

/-!
# Paper 19: top-run decomposition, offset inequality and top-window identities

This module records the proved results of Sections 7–8:
`prop:toprun`, `prop:pfdecomp`, `prop:defectformulas`, `thm:refinement`,
`cor:refinementbound`, `cor:conj52`, `cor:conj49`, `thm:offset`,
`cor:offsetbounds`, `thm:identityB`, `cor:conj49equiv`,
`cor:conj49sufficient` and the conditional top-window theorem and corollaries.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup.NS

namespace NumericalSemigroup
namespace Paper19

noncomputable section

/-! ## Top run of pseudo-Frobenius numbers -/

/-- **Paper 19 `prop:toprun`**: the interval `[max L + 1, F]` lies in `PF(S)`,
has size `K_top = F - max L`, and `m ≥ K_top + 1`. -/
theorem prop_toprun (S : NS) :
    (∀ x ∈ Finset.Icc (S.maxL + 1) S.frob, x ∈ S.PF) ∧
    (Finset.Icc (S.maxL + 1) S.frob).card = S.Ktop ∧
    S.mult ≥ S.Ktop + 1 := by
  refine ⟨?_, S.card_Icc_topRun, by have h := S.Ktop_succ_le_mult; omega⟩
  intro x hx
  rw [Finset.mem_Icc] at hx
  exact S.topRun_subset_PF hx.1 hx.2

/-- **Paper 19 `prop:pfdecomp`**: `PF(S)` is the lower part below `max L`
disjoint from the top interval `[max L + 1, F]`. -/
theorem prop_pfdecomp (S : NS) :
    S.PF = S.lowerPF ∪ Finset.Icc (S.maxL + 1) S.frob ∧
    (∀ f ∈ S.lowerPF, f < S.maxL) ∧
    (∀ f ∈ Finset.Icc (S.maxL + 1) S.frob, S.maxL < f) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [lowerPF] using S.PF_eq_lower_union_Icc
  · intro f hf
    exact (S.mem_lowerPF).1 hf |>.2
  · intro f hf
    rw [Finset.mem_Icc] at hf
    omega

/-- **Paper 19 `prop:defectformulas`**: defect values and `σ`, `Θ` on the
top run. -/
theorem prop_defectformulas (S : NS) :
    (∀ f ∈ S.PF, S.maxL < f → S.lam f = S.L.card) ∧
    (∀ f ∈ S.PF, f < S.maxL → S.lam f ≤ S.L.card - 1) ∧
    S.sigma = ∑ f ∈ S.lowerPF,
      ((S.L.card : ℤ) - (S.lam f : ℤ)) ∧
    (S.slow : ℤ) ≤ S.sigma ∧
    S.Theta = (S.Ktop : ℤ) * (S.L.card : ℤ) +
      (∑ f ∈ S.lowerPF, (S.lam f : ℤ)) - (S.genus : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f _ hf
    exact S.lam_eq_cardL_of_maxL_lt hf
  · intro f _ hf
    exact S.lam_le_cardL_sub_one_of_lt hf
  · simpa [lowerPF] using S.sigma_eq_sum_lower
  · exact S.sigma_ge_slow
  · simpa [lowerPF] using S.Theta_eq_top

/-! ## Refinement of Marashdeh's Proposition 5.1 -/

/-- The ordered sum `∑_{i<d} λ_S(f_i)` over the increasing enumeration of the
lower pseudo-Frobenius numbers. -/
def refinementFirstSum (S : NS) (d : ℕ) : ℤ :=
  ∑ i : Fin S.lowerPF.card,
    if (i : ℕ) < d then (S.lam (S.enumLowerPF i) : ℤ) else 0

/-- The tail sum `∑_{i≥d} (|L| - λ_S(f_i))` over lower PF numbers. -/
def refinementTailSum (S : NS) (d : ℕ) : ℤ :=
  ∑ i : Fin S.lowerPF.card,
    if d ≤ (i : ℕ) then
      ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ))
    else 0

/-- The paper's `∑_{i=1}^d λ_S(f_i)`, with the convention that the missing
terms beyond `s = |lowerPF|` equal `|L|` (as in the paper's proof). -/
def lambdaExtendedSum (S : NS) (d : ℕ) : ℤ :=
  refinementFirstSum S d + (((d - S.lowerPF.card : ℕ) : ℤ)) * (S.L.card : ℤ)

/-- **Paper 19 `thm:refinement`**: ordered refinement of Marashdeh's
Proposition 5.1.  (The printed display extends `f_i` beyond `s` implicitly by
`λ_S(f_i)=|L|`, which is represented here by the explicit correction term
`-(d-s)|L|`.) -/
theorem thm_refinement (S : NS) (hd : S.embeddingDim ≤ S.type + 1) :
    let d := S.type + 1 - S.embeddingDim
    S.W = S.Theta - refinementFirstSum S d
      - (((d - S.lowerPF.card : ℕ) : ℤ)) * (S.L.card : ℤ)
      + refinementTailSum S d := by
  intro d
  have hdt : S.type + 1 = S.embeddingDim + d := by omega
  have h := S.ordered_identity d hdt
  simpa [refinementFirstSum, refinementTailSum] using h

/-- A lower-PF defect is at least one. -/
lemma one_le_defect_of_mem_lowerPF (S : NS) {f : ℕ} (hf : f ∈ S.lowerPF) :
    (1 : ℤ) ≤ (S.L.card : ℤ) - (S.lam f : ℤ) := by
  have hlt : f < S.maxL := (S.mem_lowerPF).1 hf |>.2
  have hle := S.lam_le_cardL_sub_one_of_lt hlt
  have hLpos : 1 ≤ S.L.card := Finset.card_pos.mpr ⟨0, S.zero_mem_L⟩
  have h2 : S.lam f + 1 ≤ S.L.card := by omega
  have h3 : (S.lam f : ℤ) + 1 ≤ (S.L.card : ℤ) := by exact_mod_cast h2
  omega

/-- **Paper 19 `cor:refinementbound`**: the tail gives the additional
`max(0, e - 1 - K_top)` term. -/
theorem cor_refinementbound (S : NS) (hd : S.embeddingDim ≤ S.type + 1) :
    let d := S.type + 1 - S.embeddingDim
    S.Theta - lambdaExtendedSum S d +
      max (0 : ℤ) ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ)) ≤ S.W := by
  intro d
  have hdt : S.type + 1 = S.embeddingDim + d := by omega
  have hident := S.ordered_identity d hdt
  have hs : S.lowerPF.card = S.slow := S.card_lowerPF
  have htype : S.type = S.slow + S.Ktop := S.type_eq_slow_add_Ktop
  -- `d - s = K_top + 1 - e`
  have hds_rel : (d : ℤ) - (S.lowerPF.card : ℤ) =
      (S.Ktop : ℤ) + 1 - (S.embeddingDim : ℤ) := by
    have hsZ : (S.lowerPF.card : ℤ) = (S.slow : ℤ) := by exact_mod_cast hs
    have htypeZ : (S.type : ℤ) = (S.slow : ℤ) + (S.Ktop : ℤ) := by
      exact_mod_cast htype
    have hdtZ : (S.type : ℤ) + 1 = (S.embeddingDim : ℤ) + (d : ℤ) := by
      exact_mod_cast hdt
    linarith
  by_cases hd_le : d ≤ S.lowerPF.card
  · -- `d ≤ s`: no correction term, and the tail has `s - d` terms each ≥ 1
    have hcorr0 : d - S.lowerPF.card = 0 := by omega
    have htail_ge : (S.lowerPF.card : ℤ) - (d : ℤ) ≤ refinementTailSum S d := by
      have hcard : (Finset.univ.filter
          (fun i : Fin S.lowerPF.card => d ≤ (i : ℕ))).card =
            S.lowerPF.card - d := by
        simpa using card_fin_filter_ge S.lowerPF.card d
      have hsum_ge : ∑ i : Fin S.lowerPF.card,
          (if d ≤ (i : ℕ) then (1 : ℤ) else 0) ≤ refinementTailSum S d := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hdi : d ≤ (i : ℕ)
        · simp only [hdi, if_true]
          have hmem : S.enumLowerPF i ∈ S.lowerPF := S.enumLowerPF_mem i
          exact one_le_defect_of_mem_lowerPF S hmem
        · simp only [hdi, if_false]
          norm_num
      have hsum_const : ∑ i : Fin S.lowerPF.card,
          (if d ≤ (i : ℕ) then (1 : ℤ) else 0) =
            ((Finset.univ.filter (fun i : Fin S.lowerPF.card => d ≤ (i : ℕ))).card : ℤ) := by
        rw [Finset.sum_ite]
        simp
      rw [hsum_const, hcard] at hsum_ge
      have hcast : ((S.lowerPF.card - d : ℕ) : ℤ) =
          (S.lowerPF.card : ℤ) - (d : ℤ) := by
        rw [Nat.cast_sub hd_le]
      simpa [hcast] using hsum_ge
    have hmax_eq : max (0 : ℤ) ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ)) =
        (S.lowerPF.card : ℤ) - (d : ℤ) := by
      have hrel : (S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ) =
          (S.lowerPF.card : ℤ) - (d : ℤ) := by linarith
      rw [hrel]
      apply max_eq_right
      have hdZ : (d : ℤ) ≤ (S.lowerPF.card : ℤ) := by exact_mod_cast hd_le
      linarith
    rw [hmax_eq]
    have hlam : lambdaExtendedSum S d = refinementFirstSum S d := by
      simp [lambdaExtendedSum, hcorr0]
    rw [hlam]
    have hR : S.W = S.Theta - refinementFirstSum S d + refinementTailSum S d := by
      rw [hident, show d - S.lowerPF.card = 0 by omega]
      simp [refinementFirstSum, refinementTailSum]
    rw [hR]
    linarith
  · -- `d > s`: the tail is empty, the correction `(d-s)|L|` matches the extension
    have hsd : S.lowerPF.card ≤ d := by omega
    have htail0 : refinementTailSum S d = 0 := by
      unfold refinementTailSum
      apply Finset.sum_eq_zero
      intro i _
      have hi : (i : ℕ) < S.lowerPF.card := i.2
      have hnot : ¬ d ≤ (i : ℕ) := by omega
      simp [hnot]
    have hmax0 : max (0 : ℤ) ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ)) = 0 := by
      apply max_eq_left
      have hdZ : (S.lowerPF.card : ℤ) ≤ (d : ℤ) := by exact_mod_cast hsd
      linarith
    rw [hmax0]
    have hR : S.W = S.Theta - refinementFirstSum S d
        - (((d - S.lowerPF.card : ℕ) : ℤ)) * (S.L.card : ℤ) := by
      rw [hident]
      rw [show (∑ i : Fin S.lowerPF.card,
          if d ≤ (i : ℕ) then ((S.L.card : ℤ) - (S.lam (S.enumLowerPF i) : ℤ)) else 0) =
          refinementTailSum S d from rfl, htail0]
      simp [refinementFirstSum]
    rw [hR]
    unfold lambdaExtendedSum
    linarith

/-! ## Conjecture 5.2 on the range `K ≥ e - 1` -/

/-- **Paper 19 `cor:conj52`**: on `K_top ≥ e - 1`, `W = Θ - ∑_{i≤d} λ(f_i)`
and Conjecture 5.2 is equivalent to `W ≥ 0`. -/
theorem cor_conj52 (S : NS) (hK : S.embeddingDim ≤ S.Ktop + 1) :
    S.W = S.Theta - S.conj52RHS ∧
    (S.conj52RHS ≤ S.Theta ↔ 0 ≤ S.W) := by
  constructor
  · have h := S.Theta_sub_conj52RHS
    linarith
  · exact S.conj52_iff_wilf_of_Ktop_ge hK

/-! ## Conjecture 4.9 identity -/

/-- **Paper 19 `cor:conj49`**: exact identity for `e - 1 + σ - t`, and
Conjecture 4.9 of Marashdeh holds when `K_top ≤ e - 1`. -/
theorem cor_conj49 (S : NS) :
    (S.embeddingDim : ℤ) - 1 + S.sigma - (S.type : ℤ) =
      ((S.embeddingDim : ℤ) - 1 - (S.Ktop : ℤ)) +
        ∑ f ∈ S.lowerPF, ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) ∧
    (S.Ktop + 1 ≤ S.embeddingDim →
      (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma) := by
  constructor
  · have h := S.conj49_identity
    have hsum : (∑ f ∈ S.PF.filter (fun f => f < S.maxL),
        ((S.L.card : ℤ) - 1 - (S.lam f : ℤ))) =
        ∑ f ∈ S.lowerPF, ((S.L.card : ℤ) - 1 - (S.lam f : ℤ)) := by
      rfl
    simpa [hsum] using h
  · intro hK
    exact S.conj49_of_Ktop_le hK

/-! ## Offset inequality -/

/-- Every top-run shift `f + m`, `f ∈ [max L + 1, F]`, lies in `X_q`. -/
lemma topRun_add_mult_mem_Xlevel_q (S : NS) (hq2 : 2 ≤ S.q)
    {f : ℕ} (hf : f ∈ Finset.Icc (S.maxL + 1) S.frob) :
    f + S.mult ∈ S.Xlevel S.q := by
  rw [Finset.mem_Icc] at hf
  have hfPF : f ∈ S.PF := S.topRun_subset_PF hf.1 hf.2
  have hmax := S.isAperyMax_add_mult ((S.mem_PF).1 hfPF)
  have hfap : f + S.mult ∈ S.apery := hmax.1
  refine (S.mem_Xlevel).2 ⟨hfap, ?_⟩
  rw [S.inLevel_q_iff]
  have hcdef : S.conductor = S.frob + 1 := rfl
  have hle : S.maxL ≤ S.frob := S.maxL_le_frob
  have hKm : S.frob + 1 ≤ S.maxL + S.mult := by
    have h := S.Ktop_succ_le_mult
    unfold Ktop at h
    omega
  constructor <;> omega

/-- **Paper 19 `thm:offset`**: `K_top = F - max L ≤ p_q + α_q`, with equality
if and only if `Ap(S,m) ∩ I_q = {f + m : f ∈ [max L + 1, F]}`. -/
theorem thm_offset (S : NS) (hq2 : 2 ≤ S.q) :
    S.Ktop ≤ S.p S.q + S.alpha S.q ∧
    (S.Ktop = S.p S.q + S.alpha S.q ↔
      ∀ x : ℕ, x ∈ S.Xlevel S.q ↔
        ∃ f ∈ Finset.Icc (S.maxL + 1) S.frob, x = f + S.mult) := by
  refine ⟨S.Ktop_le_p_add_alpha hq2, ?_⟩
  have hiff := S.Ktop_eq_p_add_alpha_iff hq2
  constructor
  · intro hE x
    constructor
    · intro hx
      exact (hiff.1 hE) x hx
    · rintro ⟨f, hf, rfl⟩
      exact topRun_add_mult_mem_Xlevel_q S hq2 hf
  · intro hx
    apply hiff.2
    intro x hmem
    exact (hx x).1 hmem

/-- **Paper 19 `cor:offsetbounds`**: conductor and Wilf lower bounds from the
offset inequality. -/
theorem cor_offsetbounds (S : NS) (hq2 : 2 ≤ S.q) :
    S.conductor ≤ S.maxL + 1 + S.p S.q + S.alpha S.q ∧
    (S.embeddingDim : ℤ) * (S.L.card : ℤ) - (S.maxL : ℤ) - 1
        - (S.p S.q : ℤ) - (S.alpha S.q : ℤ) ≤ S.W ∧
    (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.maxL : ℤ) - 1
        - (S.alpha S.q : ℤ) + ((S.q : ℤ) - 1) * (S.p S.q : ℤ) ≤ S.W0 := by
  exact ⟨S.cor13_1 hq2, S.cor13_W_lower hq2, S.cor13_W0_lower hq2⟩

/-! ## Top-window statement and the `identityB` family -/

/-- The top window `I_K = [c + m - K_top, c + m)`. -/
def IK (S : NS) : Finset ℕ :=
  Finset.Ico (S.conductor + S.mult - S.Ktop) (S.conductor + S.mult)

/-- `d_0 = m - 1 - K_top`. -/
def d0 (S : NS) : ℕ := S.mult - 1 - S.Ktop

/-- `D_0 = X ∩ D`, the decomposable nonzero Apéry elements. -/
def D0 (S : NS) : Finset ℕ := S.decomposableApery19

/-- The slack sum `terms = ∑_{f ∈ PF(S), f < max L} (|L| - 1 - λ_S(f))`. -/
def terms (S : NS) : ℤ :=
  ∑ f ∈ S.lowerPF, ((S.L.card : ℤ) - 1 - (S.lam f : ℤ))

/-- Exact statement of the top-window theorem `thm:topwindow`. -/
def TopWindowStatement (S : NS) : Prop :=
  IK S ⊆ Paper32.Xap S ∧
  (Paper32.Xap S \ IK S).card = d0 S ∧
  ((D0 S) ∩ IK S).card = (sumset S.L S.L ∩ IK S).card ∧
  ((D0 S) ∩ IK S).card ≤ d0 S

/-- **Paper 19 `thm:topwindow`**, conditional on the explicit top-window
obligation `TopWindowStatement S`. -/
theorem thm_topwindow (S : NS) (h : TopWindowStatement S) :
    TopWindowStatement S := h

/-- **Paper 19 `thm:identityB`**: the slack identity
`e - 1 + σ - t = d_0 + terms - |D_0|`. -/
theorem thm_identityB (S : NS) :
    (S.embeddingDim : ℤ) - 1 + S.sigma - (S.type : ℤ) =
      (d0 S : ℤ) + terms S - ((D0 S).card : ℤ) := by
  have hid := S.conj49_identity
  have hsum : (∑ f ∈ S.PF.filter (fun f => f < S.maxL),
      ((S.L.card : ℤ) - 1 - (S.lam f : ℤ))) = terms S := rfl
  rw [hsum] at hid
  have hDnat : (D0 S).card = S.mult - S.embeddingDim := by
    rw [D0, S.decomposableApery1919_eq_XcapD]
    exact Paper32.XcapD_card S
  have hD : ((D0 S).card : ℤ) = (S.mult : ℤ) - (S.embeddingDim : ℤ) := by
    rw [hDnat, Nat.cast_sub (Paper32.embeddingDim_le_mult S)]
  have hKle : S.Ktop ≤ S.mult - 1 := by
    have h := S.Ktop_succ_le_mult
    omega
  have hd0 : (d0 S : ℤ) = (S.mult : ℤ) - 1 - (S.Ktop : ℤ) := by
    unfold d0
    rw [Nat.cast_sub (by omega : S.Ktop ≤ S.mult - 1),
      Nat.cast_sub (by have := S.mult_pos; omega : 1 ≤ S.mult)]
    norm_num
  rw [hd0, hD]
  linarith

/-- **Paper 19 `cor:conj49equiv`**: Conjecture 4.9 is equivalent to
`|D_0| ≤ d_0 + terms` and to `|D_0 ∩ I_K| ≤ |A \ D_0| + terms`. -/
theorem cor_conj49equiv (S : NS) (h : TopWindowStatement S) :
    ((S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma ↔
      ((D0 S).card : ℤ) ≤ (d0 S : ℤ) + terms S) ∧
    ((S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma ↔
      ((D0 S ∩ IK S).card : ℤ) ≤
        (((Paper32.Xap S \ IK S) \ D0 S).card : ℤ) + terms S) := by
  classical
  have hid := thm_identityB S
  have hDnat : (D0 S).card = S.mult - S.embeddingDim := by
    rw [D0, S.decomposableApery1919_eq_XcapD]
    exact Paper32.XcapD_card S
  have hD_eq : ((D0 S).card : ℤ) = (S.mult : ℤ) - (S.embeddingDim : ℤ) := by
    rw [hDnat, Nat.cast_sub (Paper32.embeddingDim_le_mult S)]
  constructor
  · constructor <;> intro hle <;> linarith
  · -- partition `D0` over `IK` and `A = X \ IK`
    let X := Paper32.Xap S
    let IKset := IK S
    let A := X \ IKset
    have hIKsub : IKset ⊆ X := h.1
    have hAsub : A ⊆ X := Finset.sdiff_subset
    have hDsubX : D0 S ⊆ X := by
      intro x hx
      rw [D0, decomposableApery19, Finset.mem_filter] at hx
      rw [Paper32.mem_Xap]
      exact ⟨hx.1, by
        rcases hx.2 with ⟨a, b, ha, hb, ha0, hb0, hxab⟩
        omega⟩
    have hDsub_union : D0 S ⊆ IKset ∪ A := by
      intro x hx
      have hxX := hDsubX hx
      by_cases hxI : x ∈ IKset
      · exact Finset.mem_union_left _ hxI
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxX, hxI⟩)
    have hdisj : Disjoint (IKset ∩ D0 S) (A ∩ D0 S) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxI := (Finset.mem_inter.mp hx1).1
      have hxA := (Finset.mem_inter.mp hx2).1
      exact (Finset.mem_sdiff.mp hxA).2 hxI
    have hunion : (IKset ∩ D0 S) ∪ (A ∩ D0 S) = D0 S := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact (Finset.mem_inter.mp h).2
        · exact (Finset.mem_inter.mp h).2
      · intro hx
        have hxu := hDsub_union hx
        rcases Finset.mem_union.mp hxu with hI | hA
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hI, hx⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hA, hx⟩)
    have hcard_part : (D0 S).card = (IKset ∩ D0 S).card + (A ∩ D0 S).card := by
      have hcu := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hcu
      exact hcu
    have hAeq : A.card = d0 S := h.2.1
    have hA_split : A.card = (A ∩ D0 S).card + (A \ D0 S).card := by
      have h := Finset.card_inter_add_card_sdiff (s := A) (t := D0 S)
      omega
    -- second equivalence via cardinal arithmetic
    have hDZ : ((D0 S).card : ℤ) = ((IKset ∩ D0 S).card : ℤ) +
        ((A ∩ D0 S).card : ℤ) := by exact_mod_cast hcard_part
    have hAZ : (A.card : ℤ) = ((A ∩ D0 S).card : ℤ) +
        ((A \ D0 S).card : ℤ) := by exact_mod_cast hA_split
    have hAeqZ : (A.card : ℤ) = (d0 S : ℤ) := by exact_mod_cast hAeq
    -- both sides equivalent to `|D0| ≤ d0 + terms`
    have hiff1 : ((D0 S).card : ℤ) ≤ (d0 S : ℤ) + terms S ↔
        (((IKset ∩ D0 S).card : ℤ) ≤ ((A \ D0 S).card : ℤ) + terms S) := by
      constructor <;> intro hle <;> linarith
    constructor <;> intro hle
    · have h1 : ((D0 S).card : ℤ) ≤ (d0 S : ℤ) + terms S := by linarith
      have h2 := (hiff1).1 h1
      -- rewrite `IKset ∩ D0` as `D0 ∩ IKset`
      rw [Finset.inter_comm] at h2
      exact h2
    · have h2 : ((IKset ∩ D0 S).card : ℤ) ≤ ((A \ D0 S).card : ℤ) + terms S := by
        simpa [IKset, A, Finset.inter_comm] using hle
      have h1 := (hiff1).2 h2
      linarith

/-- **Paper 19 `cor:conj49sufficient`**: if `|A ∩ D_0| ≤ terms` then
Conjecture 4.9 holds. -/
theorem cor_conj49sufficient (S : NS) (h : TopWindowStatement S)
    (hterms : ((Paper32.Xap S \ IK S) ∩ D0 S).card ≤ terms S) :
    (S.type : ℤ) ≤ (S.embeddingDim : ℤ) - 1 + S.sigma := by
  classical
  let X := Paper32.Xap S
  let IKset := IK S
  let A := X \ IKset
  have hDsubX : D0 S ⊆ X := by
    intro x hx
    rw [D0, decomposableApery19, Finset.mem_filter] at hx
    rw [Paper32.mem_Xap]
    exact ⟨hx.1, by
      rcases hx.2 with ⟨a, b, ha, hb, ha0, hb0, hxab⟩
      omega⟩
  have hDsub_union : D0 S ⊆ IKset ∪ A := by
    intro x hx
    have hxX := hDsubX hx
    by_cases hxI : x ∈ IKset
    · exact Finset.mem_union_left _ hxI
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxX, hxI⟩)
  have hdisj : Disjoint (IKset ∩ D0 S) (A ∩ D0 S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxI := (Finset.mem_inter.mp hx1).1
    have hxA := (Finset.mem_inter.mp hx2).1
    exact (Finset.mem_sdiff.mp hxA).2 hxI
  have hunion : (IKset ∩ D0 S) ∪ (A ∩ D0 S) = D0 S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    · intro hx
      have hxu := hDsub_union hx
      rcases Finset.mem_union.mp hxu with hI | hA
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hI, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hA, hx⟩)
  have hcard_part : (D0 S).card = (IKset ∩ D0 S).card + (A ∩ D0 S).card := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcu
    exact hcu
  have hIKbound : (IKset ∩ D0 S).card ≤ d0 S := by
    have := h.2.2.2
    simpa [IKset, D0, Finset.inter_comm] using this
  have hterms' : ((A ∩ D0 S).card : ℤ) ≤ terms S := by
    simpa [A, IKset, Finset.inter_comm] using hterms
  have hcardZ : ((D0 S).card : ℤ) ≤ (d0 S : ℤ) + terms S := by
    have h1 : ((D0 S).card : ℤ) = ((IKset ∩ D0 S).card : ℤ) +
        ((A ∩ D0 S).card : ℤ) := by exact_mod_cast hcard_part
    have h2 : ((IKset ∩ D0 S).card : ℤ) ≤ (d0 S : ℤ) := by exact_mod_cast hIKbound
    linarith
  exact ((cor_conj49equiv S h).1).2 hcardZ

end

end Paper19
end NumericalSemigroup
