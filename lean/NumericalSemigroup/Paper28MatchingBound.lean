import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Section2

/-!
# Fractional weighted-matching bound on the Eliahou graph (Paper 28,
# Theorem `thm:matchingbound`)

We formalize the Eliahou graph `G(S)` on `X = Ap(S,m) \ {0}`, the edge
weights `ω`, feasible fractional weights `w`, the maximum `μ_f`, and prove
`τ(X) ≥ |V| + μ_f(G)`.

Only the checked Section 2 foundation `Paper28Section2` is imported (plus
`NumericalSemigroup.Basic`); no TauCeti transport is used.
-/

namespace Paper28MatchingBound

open NumericalSemigroup Paper28Section2 Classical

variable (S : NumericalSemigroup.NS)

/-- `X = Ap(S,m) \ {0}`. -/
noncomputable def Xstar : Finset ℕ := S.apery.erase 0

lemma mem_Xstar {x : ℕ} : x ∈ Xstar S ↔ x ∈ S.apery ∧ x ≠ 0 := by
  simp [Xstar, and_comm]

/-- Depth on the Apéry set: `δ(x) = q - level(x)` (equals the unique
integer with `x + δ(x)m ∈ [c,c+m)` for `x ∈ Ap(S,m)`). -/
noncomputable def depth (x : ℕ) : ℕ := S.q - levelOf S x

/-- Edge candidates, canonically oriented `x ≤ y`, on `X`. -/
noncomputable def EdgeFinset : Finset (ℕ × ℕ) :=
  ((Xstar S) ×ˢ (Xstar S)).filter
    (fun p => p.1 ≤ p.2 ∧ p.1 + p.2 ∈ S.apery)

lemma mem_EdgeFinset {p : ℕ × ℕ} :
    p ∈ EdgeFinset S ↔
      p.1 ∈ Xstar S ∧ p.2 ∈ Xstar S ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ∈ S.apery := by
  simp [EdgeFinset, and_assoc]

/-- The vertex set `V`: endpoints of edges of `G(S)`. -/
noncomputable def Vfinset : Finset ℕ :=
  (Xstar S).filter (fun x => ∃ y ∈ Xstar S, x + y ∈ S.apery)

lemma mem_Vfinset {x : ℕ} :
    x ∈ Vfinset S ↔ x ∈ Xstar S ∧ ∃ y ∈ Xstar S, x + y ∈ S.apery := by
  simp [Vfinset]

/-- Endpoints of an oriented edge. -/
def endpts (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2}

lemma mem_endpts {p : ℕ × ℕ} {x : ℕ} : x ∈ endpts p ↔ x = p.1 ∨ x = p.2 := by
  simp [endpts]

lemma edge_endpts_subset_V {p : ℕ × ℕ} (hp : p ∈ EdgeFinset S) :
    p.1 ∈ Vfinset S ∧ p.2 ∈ Vfinset S := by
  rw [mem_EdgeFinset] at hp
  obtain ⟨h1, h2, hle, hsum⟩ := hp
  constructor
  · rw [mem_Vfinset]; exact ⟨h1, p.2, h2, hsum⟩
  · rw [mem_Vfinset]; exact ⟨h2, p.1, h1, by rwa [add_comm]⟩

/-- Eliahou's edge inequality: for an edge `{x,y}` of `G(S)`,
`δ(x) + δ(y) ≥ q - 1`. -/
lemma edge_depth_sum_ge (p : ℕ × ℕ) (hp : p ∈ EdgeFinset S) :
    S.q - 1 ≤ depth S p.1 + depth S p.2 := by
  rw [mem_EdgeFinset] at hp
  obtain ⟨h1, h2, hle, hsum⟩ := hp
  have hp1S : p.1 ∈ S.apery := ((mem_Xstar (S := S)).mp h1).1
  have hp2S : p.2 ∈ S.apery := ((mem_Xstar (S := S)).mp h2).1
  have hsumS : p.1 + p.2 ∈ S.apery := hsum
  let i := levelOf S p.1
  let j := levelOf S p.2
  let k := levelOf S (p.1 + p.2)
  have hi : S.inLevel i p.1 := (inLevel_iff_levelOf S i p.1).mpr rfl
  have hj : S.inLevel j p.2 := (inLevel_iff_levelOf S j p.2).mpr rfl
  have hk : S.inLevel k (p.1 + p.2) := (inLevel_iff_levelOf S k (p.1 + p.2)).mpr rfl
  have hlow1 : i * S.mult ≤ p.1 + S.rho := Nat.sub_le_iff_le_add.mp hi.1
  have hlow2 : j * S.mult ≤ p.2 + S.rho := Nat.sub_le_iff_le_add.mp hj.1
  have hup : p.1 + p.2 + S.rho < (k + 1) * S.mult :=
    Nat.lt_sub_iff_add_lt.mp hk.2
  have hlow : (i + j) * S.mult ≤ p.1 + p.2 + 2 * S.rho := by
    have h := Nat.add_le_add hlow1 hlow2
    have h' : (i + j) * S.mult = i * S.mult + j * S.mult := by ring
    have h2' : p.1 + S.rho + (p.2 + S.rho) = p.1 + p.2 + 2 * S.rho := by ring
    omega
  have hrho : S.rho < S.mult := S.rho_lt_mult
  have hlt : (i + j) * S.mult < (k + 2) * S.mult := by
    have hstep : (k + 1) * S.mult + S.rho < (k + 2) * S.mult := by
      have : (k + 2) * S.mult = (k + 1) * S.mult + S.mult := by ring
      omega
    omega
  have hij : i + j < k + 2 := by
    exact (Nat.mul_lt_mul_right S.mult_pos).mp hlt
  have hkq : k ≤ S.q := by
    obtain ⟨kk, hkkq, hkklev⟩ := exists_level_of_apery hsumS
    have hkk_eq : levelOf S (p.1 + p.2) = kk :=
      (inLevel_iff_levelOf S kk (p.1 + p.2)).mp hkklev
    omega
  have hiq : i ≤ S.q := by
    obtain ⟨ii, hiiq, hiilev⟩ := exists_level_of_apery hp1S
    have hii_eq : levelOf S p.1 = ii :=
      (inLevel_iff_levelOf S ii p.1).mp hiilev
    omega
  have hjq : j ≤ S.q := by
    obtain ⟨jj, hjjq, hjjlev⟩ := exists_level_of_apery hp2S
    have hjj_eq : levelOf S p.2 = jj :=
      (inLevel_iff_levelOf S jj p.2).mp hjjlev
    omega
  unfold depth
  omega

/-- Every vertex `v` has `δ(v) ≥ 1`. -/
lemma vertex_depth_pos {v : ℕ} (hv : v ∈ Vfinset S) :
    1 ≤ depth S v := by
  rw [mem_Vfinset] at hv
  obtain ⟨hvX, y, hyX, hsum⟩ := hv
  have hvAp : v ∈ S.apery := ((mem_Xstar (S := S)).mp hvX).1
  have hyAp : y ∈ S.apery := ((mem_Xstar (S := S)).mp hyX).1
  have hv0 : v ≠ 0 := ((mem_Xstar (S := S)).mp hvX).2
  have hy0 : y ≠ 0 := ((mem_Xstar (S := S)).mp hyX).2
  have hm : S.mult ≤ y := by
    have hypos : 0 < y := Nat.pos_of_ne_zero hy0
    exact S.mult_le ((S.mem_apery.mp hyAp).1) hypos
  have hmax : v + y ≤ S.frob + S.mult := S.apery_le_frob_add_mult hsum
  have hvc : v < S.conductor := by
    have hc : S.conductor = S.frob + 1 := rfl
    omega
  have hvle : levelOf S v < S.q := by
    have hlt : v + S.rho < S.q * S.mult := by
      have h := S.conductor_eq_q_mul_sub_rho
      omega
    unfold levelOf
    rw [Nat.div_lt_iff_lt_mul S.mult_pos]
    exact hlt
  unfold depth
  omega

end Paper28MatchingBound

namespace Paper28MatchingBound

open NumericalSemigroup Paper28Section2 Classical

variable (S : NumericalSemigroup.NS)

/-- Edge weights `ω` of Paper 28, §3. -/
noncomputable def omega (p : ℕ × ℕ) : ℝ :=
  if p.1 = p.2 then
    if S.q ≤ 2 * depth S p.1 then ((S.q : ℝ) - 2) / 2
    else ((S.q : ℝ) - 3) / 2
  else
    if S.q ≤ depth S p.1 + depth S p.2 then (S.q : ℝ) - 2
    else (S.q : ℝ) - 3

/-- Load `ℓ_v = Σ_{e ∋ v} w_e` (a loop counts once at its vertex). -/
noncomputable def load (w : (ℕ × ℕ) → ℝ) (v : ℕ) : ℝ :=
  ∑ e ∈ (EdgeFinset S).filter (fun e => v = e.1 ∨ v = e.2), w e

/-- Feasible fractional matching weights. -/
def Feasible (w : (ℕ × ℕ) → ℝ) : Prop :=
  (∀ e ∈ EdgeFinset S, 0 ≤ w e) ∧
  (∀ v ∈ Vfinset S, load S w v ≤ 1)

/-- Objective value `Σ_e ω(e) w_e`. -/
noncomputable def obj (w : (ℕ × ℕ) → ℝ) : ℝ :=
  ∑ e ∈ EdgeFinset S, omega S e * w e

/-- The edge coefficient `ω` is bounded by `(δ(u)-1)+(δ(v)-1)` (loop: `δ(v)-1`). -/
noncomputable def coef (p : ℕ × ℕ) : ℝ :=
  if p.1 = p.2 then (depth S p.1 : ℝ) - 1
  else ((depth S p.1 : ℝ) - 1) + ((depth S p.2 : ℝ) - 1)

lemma omega_le_coef (p : ℕ × ℕ) (hp : p ∈ EdgeFinset S) :
    omega S p ≤ coef S p := by
  have hedge := edge_depth_sum_ge S p hp
  have hv := edge_endpts_subset_V S hp
  have hd1 : 1 ≤ depth S p.1 := vertex_depth_pos S hv.1
  have hd2 : 1 ≤ depth S p.2 := vertex_depth_pos S hv.2
  have hqpos : 1 ≤ S.q := S.q_pos
  have cast_sub_q : ((S.q - 1 : ℕ) : ℝ) = (S.q : ℝ) - 1 := by
    rw [Nat.cast_sub hqpos]
    simp
  rcases p with ⟨a, b⟩
  simp only at hedge hv hd1 hd2 ⊢
  by_cases hab : a = b
  · subst hab
    unfold omega coef
    simp only [if_true]
    have hedge' : ((S.q - 1 : ℕ) : ℝ) ≤ (depth S a : ℝ) + (depth S a : ℝ) := by
      exact_mod_cast hedge
    rw [cast_sub_q] at hedge'
    by_cases hnorm : S.q ≤ 2 * depth S a
    · simp only [hnorm, if_true]
      have hq : (S.q : ℝ) ≤ 2 * (depth S a : ℝ) := by exact_mod_cast hnorm
      linarith
    · simp only [hnorm, if_false]
      linarith
  · unfold omega coef
    simp only [hab, if_false]
    have hedge' : ((S.q - 1 : ℕ) : ℝ) ≤ (depth S a : ℝ) + (depth S b : ℝ) := by
      exact_mod_cast hedge
    rw [cast_sub_q] at hedge'
    by_cases hnorm : S.q ≤ depth S a + depth S b
    · simp only [hnorm, if_true]
      have hq : (S.q : ℝ) ≤ (depth S a : ℝ) + (depth S b : ℝ) := by exact_mod_cast hnorm
      linarith
    · simp only [hnorm, if_false]
      linarith

end Paper28MatchingBound

namespace Paper28MatchingBound

open NumericalSemigroup Paper28Section2 Classical

variable (S : NumericalSemigroup.NS)

lemma sum_indicator_single (V : Finset ℕ) (a : ℕ) (ha : a ∈ V) (g : ℕ → ℝ) :
    ∑ v ∈ V, (if v = a then g v else 0) = g a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro v hv hne
    simp [hne]
  · intro h
    exact absurd ha h

lemma sum_ite_endpts (V : Finset ℕ) (e : ℕ × ℕ) (h1 : e.1 ∈ V) (h2 : e.2 ∈ V)
    (g : ℕ → ℝ) :
    ∑ v ∈ V, (if v = e.1 ∨ v = e.2 then g v else 0) =
      if e.1 = e.2 then g e.1 else g e.1 + g e.2 := by
  rcases e with ⟨a, b⟩
  simp only at h1 h2 ⊢
  by_cases hdiag : a = b
  · rw [← hdiag] at h2 ⊢
    have hcond : ∀ v : ℕ, (v = a ∨ v = a) ↔ v = a := by
      intro v; constructor <;> intro h <;> tauto
    simp_rw [hcond]
    simp only [if_true]
    exact sum_indicator_single V a h1 g
  · have hpoint : ∀ v : ℕ, (if v = a ∨ v = b then g v else 0) =
        (if v = a then g v else 0) + (if v = b then g v else 0) := by
      intro v
      by_cases hv1 : v = a
      · rw [hv1]
        have hne : ¬ (a = b) := hdiag
        simp [hne, Ne.symm hne]
      · by_cases hv2 : v = b
        · rw [hv2]
          have hba : ¬ (b = a) := fun h => hdiag h.symm
          simp [hba]
        · simp [hv1, hv2]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, sum_indicator_single V a h1 g,
      sum_indicator_single V b h2 g]
    simp only [hdiag, if_false]

/-- Swapping the vertex and edge sums for the load `ℓ_v`. -/
lemma sum_load_mul (w : (ℕ × ℕ) → ℝ) (g : ℕ → ℝ) :
    ∑ v ∈ Vfinset S, load S w v * g v =
      ∑ e ∈ EdgeFinset S, w e *
        (if e.1 = e.2 then g e.1 else g e.1 + g e.2) := by
  calc
    ∑ v ∈ Vfinset S, load S w v * g v
        = ∑ v ∈ Vfinset S, ∑ e ∈ EdgeFinset S,
            (if v = e.1 ∨ v = e.2 then w e * g v else 0) := by
          apply Finset.sum_congr rfl
          intro v hv
          unfold load
          rw [Finset.sum_mul]
          rw [Finset.sum_filter]
    _ = ∑ e ∈ EdgeFinset S, ∑ v ∈ Vfinset S,
            (if v = e.1 ∨ v = e.2 then w e * g v else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ e ∈ EdgeFinset S, w e *
          (if e.1 = e.2 then g e.1 else g e.1 + g e.2) := by
          apply Finset.sum_congr rfl
          intro e he
          have hv := edge_endpts_subset_V S he
          have hinner : ∑ v ∈ Vfinset S,
                (if v = e.1 ∨ v = e.2 then w e * g v else 0) =
              w e * ∑ v ∈ Vfinset S,
                (if v = e.1 ∨ v = e.2 then g v else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v hv
            by_cases h : v = e.1 ∨ v = e.2 <;> simp [h]
          rw [hinner, sum_ite_endpts (Vfinset S) e hv.1 hv.2 g]

/-- The fractional weighted-matching bound in pointwise form: for every
feasible weight `w`, `τ(X) ≥ |V| + Σ_e ω(e) w_e`. -/
theorem matching_pointwise (w : (ℕ × ℕ) → ℝ) (hw : Feasible S w) :
    ∑ x ∈ Xstar S, (depth S x : ℝ) ≥
      ((Vfinset S).card : ℝ) + obj S w := by
  let V := Vfinset S
  let g : ℕ → ℝ := fun x => (depth S x : ℝ)
  have hVsub : V ⊆ Xstar S := by
    intro x hx
    exact ((mem_Vfinset (S := S)).mp hx).1
  have htau : ∑ v ∈ V, g v ≤ ∑ x ∈ Xstar S, g x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hVsub ?_
    intro x hx _
    exact Nat.cast_nonneg _
  have hload_le : ∀ v ∈ V, load S w v ≤ 1 := by
    intro v hv
    exact hw.2 v hv
  have hload_nonneg : ∀ v ∈ V, 0 ≤ 1 - load S w v := by
    intro v hv
    have := hload_le v hv
    linarith
  have hg1 : ∀ v ∈ V, 1 ≤ g v := by
    intro v hv
    have h := vertex_depth_pos S hv
    change (1 : ℝ) ≤ (depth S v : ℝ)
    exact_mod_cast h
  have hterm2 : ∑ v ∈ V, (1 - load S w v) ≤ ∑ v ∈ V, (1 - load S w v) * g v := by
    apply Finset.sum_le_sum
    intro v hv
    have h0 := hload_nonneg v hv
    have h1 := hg1 v hv
    nlinarith
  have h3 : ∑ v ∈ V, (1 - load S w v) * g v =
      ∑ v ∈ V, g v - ∑ v ∈ V, load S w v * g v := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  have h2 : ∑ v ∈ V, (1 - load S w v) = (V.card : ℝ) - ∑ v ∈ V, load S w v := by
    rw [Finset.sum_sub_distrib]
    simp
  have hobj_eq : ∑ v ∈ V, load S w v * (g v - 1) =
      ∑ e ∈ EdgeFinset S, w e * coef S e := by
    have h := sum_load_mul S w (fun v => g v - 1)
    calc
      ∑ v ∈ V, load S w v * (g v - 1)
          = ∑ e ∈ EdgeFinset S, w e *
              (if e.1 = e.2 then g e.1 - 1 else (g e.1 - 1) + (g e.2 - 1)) := h
      _ = ∑ e ∈ EdgeFinset S, w e * coef S e := by
            apply Finset.sum_congr rfl
            intro e he
            rfl
  have hobj_le : obj S w ≤ ∑ v ∈ V, load S w v * (g v - 1) := by
    rw [hobj_eq]
    unfold obj
    apply Finset.sum_le_sum
    intro e he
    have hw0 : 0 ≤ w e := hw.1 e he
    have hle : omega S e ≤ coef S e := omega_le_coef S e he
    nlinarith
  have hswap : ∑ v ∈ V, load S w v * g v - ∑ v ∈ V, load S w v =
      ∑ v ∈ V, load S w v * (g v - 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  have hkey : (V.card : ℝ) + obj S w ≤ ∑ v ∈ V, g v := by
    have hstep : (V.card : ℝ) - ∑ v ∈ V, load S w v ≤
        ∑ v ∈ V, g v - ∑ v ∈ V, load S w v * g v := by
      calc
        (V.card : ℝ) - ∑ v ∈ V, load S w v
            = ∑ v ∈ V, (1 - load S w v) := h2.symm
        _ ≤ ∑ v ∈ V, (1 - load S w v) * g v := hterm2
        _ = ∑ v ∈ V, g v - ∑ v ∈ V, load S w v * g v := h3
    linarith [hstep, hswap, hobj_le]
  exact le_trans hkey htau

end Paper28MatchingBound

namespace Paper28MatchingBound

open NumericalSemigroup Paper28Section2 Classical

variable (S : NumericalSemigroup.NS)

/-- The fractional weighted-matching value `μ_f(G)` as the supremum of the
objective over feasible weights (the feasible polytope is nonempty, contains
`0`, hence the supremum is a maximum). -/
noncomputable def muF : ℝ :=
  sSup {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w}

lemma feasible_zero : Feasible S (fun _ => 0) := by
  constructor
  · intro e he; simp
  · intro v hv
    simp [load]

lemma obj_zero : obj S (fun _ => 0) = 0 := by
  simp [obj]

/-- Paper 28, Theorem `thm:matchingbound`: `τ(X) ≥ |V| + μ_f(G)`. -/
theorem matchingbound :
    (∑ x ∈ Xstar S, (depth S x : ℝ)) ≥
      ((Vfinset S).card : ℝ) + muF S := by
  have hset_nonempty : {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w}.Nonempty := by
    refine ⟨0, fun _ => 0, feasible_zero S, ?_⟩
    exact (obj_zero S).symm
  have hle : ∀ r ∈ {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w},
      r ≤ (∑ x ∈ Xstar S, (depth S x : ℝ)) - ((Vfinset S).card : ℝ) := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := hr
    have h := matching_pointwise S w hw
    linarith
  have hmu : muF S ≤ (∑ x ∈ Xstar S, (depth S x : ℝ)) - ((Vfinset S).card : ℝ) :=
    csSup_le hset_nonempty hle
  unfold muF at hmu ⊢
  linarith

end Paper28MatchingBound

/-! ## Axiom audit -/

#print axioms Paper28MatchingBound.matchingbound
#print axioms Paper28MatchingBound.matching_pointwise
#print axioms Paper28MatchingBound.edge_depth_sum_ge

namespace Paper28MatchingBound

open NumericalSemigroup Paper28Section2 Classical

variable (S : NumericalSemigroup.NS)

/-- When `ρ = 0`, every edge is normal: `δ(u)+δ(v) ≥ q`. -/
lemma edge_depth_sum_ge_of_rho_zero (hρ : S.rho = 0) (p : ℕ × ℕ)
    (hp : p ∈ EdgeFinset S) :
    S.q ≤ depth S p.1 + depth S p.2 := by
  rw [mem_EdgeFinset] at hp
  obtain ⟨h1, h2, hle, hsum⟩ := hp
  have hp1S : p.1 ∈ S.apery := ((mem_Xstar (S := S)).mp h1).1
  have hp2S : p.2 ∈ S.apery := ((mem_Xstar (S := S)).mp h2).1
  have hsumS : p.1 + p.2 ∈ S.apery := hsum
  let i := levelOf S p.1
  let j := levelOf S p.2
  let k := levelOf S (p.1 + p.2)
  have hi : S.inLevel i p.1 := (inLevel_iff_levelOf S i p.1).mpr rfl
  have hj : S.inLevel j p.2 := (inLevel_iff_levelOf S j p.2).mpr rfl
  have hk : S.inLevel k (p.1 + p.2) := (inLevel_iff_levelOf S k (p.1 + p.2)).mpr rfl
  have hlow1 : i * S.mult ≤ p.1 := by
    have := Nat.sub_le_iff_le_add.mp hi.1
    rwa [hρ, add_zero] at this
  have hlow2 : j * S.mult ≤ p.2 := by
    have := Nat.sub_le_iff_le_add.mp hj.1
    rwa [hρ, add_zero] at this
  have hup : p.1 + p.2 < (k + 1) * S.mult := by
    have := Nat.lt_sub_iff_add_lt.mp hk.2
    rwa [hρ, add_zero] at this
  have hlow : (i + j) * S.mult ≤ p.1 + p.2 := by
    have h := Nat.add_le_add hlow1 hlow2
    have h' : (i + j) * S.mult = i * S.mult + j * S.mult := by ring
    omega
  have hlt : (i + j) * S.mult < (k + 1) * S.mult := lt_of_le_of_lt hlow hup
  have hij : i + j ≤ k := by
    have hlt' : i + j < k + 1 := (Nat.mul_lt_mul_right S.mult_pos).mp hlt
    omega
  have hkq : k ≤ S.q := by
    obtain ⟨kk, hkkq, hkklev⟩ := exists_level_of_apery hsumS
    have hkk_eq : levelOf S (p.1 + p.2) = kk :=
      (inLevel_iff_levelOf S kk (p.1 + p.2)).mp hkklev
    omega
  have hiq : i ≤ S.q := by
    obtain ⟨ii, hiiq, hiilev⟩ := exists_level_of_apery hp1S
    have hii_eq : levelOf S p.1 = ii := (inLevel_iff_levelOf S ii p.1).mp hiilev
    omega
  have hjq : j ≤ S.q := by
    obtain ⟨jj, hjjq, hjjlev⟩ := exists_level_of_apery hp2S
    have hjj_eq : levelOf S p.2 = jj := (inLevel_iff_levelOf S jj p.2).mp hjjlev
    omega
  have hqj : j ≤ S.q := hjq
  unfold depth
  omega

lemma omega_eq_of_rho_zero (hρ : S.rho = 0) (p : ℕ × ℕ) (hp : p ∈ EdgeFinset S) :
    omega S p = ((S.q : ℝ) - 2) / 2 * (if p.1 = p.2 then 1 else 2) := by
  have hge := edge_depth_sum_ge_of_rho_zero S hρ p hp
  rcases p with ⟨a, b⟩
  simp only at hge hp ⊢
  by_cases hdiag : a = b
  · subst b
    have hnorm : S.q ≤ 2 * depth S a := by
      have : depth S a + depth S a = 2 * depth S a := by ring
      omega
    unfold omega
    simp only [if_true]
    rw [if_pos]
    · ring
    · simpa [mul_comm] using hnorm
  · have hnorm : S.q ≤ depth S a + depth S b := hge
    unfold omega
    simp only [hdiag, if_false, hnorm, if_true]
    ring

/-- `vm_f` objective: `2 Σ_true w_e + Σ_loops w_e`. -/
noncomputable def vmObj (w : (ℕ × ℕ) → ℝ) : ℝ :=
  ∑ e ∈ EdgeFinset S, (if e.1 = e.2 then (1 : ℝ) else 2) * w e

/-- `vm_f(G)`. -/
noncomputable def vmf : ℝ :=
  sSup {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = vmObj S w}

lemma obj_eq_scale_vmObj (hρ : S.rho = 0) (w : (ℕ × ℕ) → ℝ) :
    obj S w = ((S.q : ℝ) - 2) / 2 * vmObj S w := by
  unfold obj vmObj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [omega_eq_of_rho_zero S hρ e he]
  ring

lemma vmf_bddAbove : BddAbove {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = vmObj S w} := by
  refine ⟨((Vfinset S).card : ℝ), ?_⟩
  rintro r ⟨w, hw, rfl⟩
  have h := sum_load_mul S w (fun _ : ℕ => (1 : ℝ))
  have hR : (∑ e ∈ EdgeFinset S, w e *
      (if e.1 = e.2 then (1 : ℝ) else (1 : ℝ) + 1)) = vmObj S w := by
    unfold vmObj
    apply Finset.sum_congr rfl
    intro e he
    by_cases hd : e.1 = e.2
    · simp [hd, mul_comm]
    · simp [hd]; ring
  have hL : (∑ v ∈ Vfinset S, load S w v * (1 : ℝ)) =
      ∑ v ∈ Vfinset S, load S w v := by simp
  rw [hL, hR] at h
  rw [← h]
  calc ∑ v ∈ Vfinset S, load S w v ≤ ∑ v ∈ Vfinset S, (1 : ℝ) :=
        Finset.sum_le_sum (fun v hv => hw.2 v hv)
    _ = ((Vfinset S).card : ℝ) := by simp

lemma muF_bddAbove :
    BddAbove {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w} := by
  refine ⟨(∑ x ∈ Xstar S, (depth S x : ℝ)) - ((Vfinset S).card : ℝ), ?_⟩
  rintro r ⟨w, hw, rfl⟩
  have h := matching_pointwise S w hw
  linarith

lemma muF_nonneg : 0 ≤ muF S := by
  unfold muF
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w} := by
    refine ⟨fun _ => 0, feasible_zero S, ?_⟩
    exact (obj_zero S).symm
  exact le_csSup (muF_bddAbove S) hmem

lemma muF_eq_scale_vmf (hρ : S.rho = 0) (hq : 2 ≤ S.q) :
    muF S = ((S.q : ℝ) - 2) / 2 * vmf S := by
  let scale : ℝ := ((S.q : ℝ) - 2) / 2
  have hscale_nonneg : 0 ≤ scale := by
    have : (2 : ℝ) ≤ S.q := by exact_mod_cast hq
    dsimp [scale]; linarith
  have hset_ne_v : {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = vmObj S w}.Nonempty := by
    refine ⟨0, fun _ => 0, feasible_zero S, ?_⟩
    simp [vmObj]
  have hset_ne_o : {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w}.Nonempty := by
    refine ⟨0, fun _ => 0, feasible_zero S, ?_⟩
    exact (obj_zero S).symm
  by_cases hscale0 : scale = 0
  · have hscale0' : ((S.q : ℝ) - 2) / 2 = 0 := by simpa [scale] using hscale0
    have hobj0 : ∀ w : (ℕ × ℕ) → ℝ, obj S w = 0 := by
      intro w
      rw [obj_eq_scale_vmObj S hρ w, hscale0', zero_mul]
    have hmu0 : muF S = 0 := by
      unfold muF
      have hset : {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = obj S w} = {0} := by
        ext r
        constructor
        · rintro ⟨w, hw, rfl⟩; simp [hobj0 w]
        · intro hr; rw [Set.mem_singleton_iff] at hr; subst hr
          exact ⟨fun _ => 0, feasible_zero S, by simp [hobj0]⟩
      rw [hset]
      simp
    rw [hmu0, hscale0']
    simp
  · have hscale_pos : 0 < scale := lt_of_le_of_ne hscale_nonneg (Ne.symm hscale0)
    have hle1 : muF S ≤ scale * vmf S := by
      unfold muF
      apply csSup_le hset_ne_o
      intro r hr
      obtain ⟨w, hw, rfl⟩ := hr
      rw [obj_eq_scale_vmObj S hρ w]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hscale_pos)
      exact le_csSup (vmf_bddAbove S) ⟨w, hw, rfl⟩
    have hle2 : scale * vmf S ≤ muF S := by
      have hbound : vmf S ≤ muF S / scale := by
        unfold vmf
        apply csSup_le hset_ne_v
        intro r hr
        obtain ⟨w, hw, rfl⟩ := hr
        have hle : scale * vmObj S w ≤ muF S := by
          have hobj : scale * vmObj S w = obj S w := (obj_eq_scale_vmObj S hρ w).symm
          rw [hobj]
          unfold muF
          exact le_csSup (muF_bddAbove S) ⟨w, hw, rfl⟩
        rw [le_div_iff₀ hscale_pos]
        linarith
      calc scale * vmf S ≤ scale * (muF S / scale) :=
            mul_le_mul_of_nonneg_left hbound (le_of_lt hscale_pos)
        _ = muF S := by field_simp
    exact le_antisymm hle1 hle2

/-- If `q = 1` (i.e. `S = {0} ∪ [m,∞)`), the Eliahou graph has no edges. -/
lemma edgeFinset_empty_of_q_eq_one (hq : S.q = 1) : EdgeFinset S = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  rw [mem_EdgeFinset] at hp
  obtain ⟨h1, h2, hle, hsum⟩ := hp
  have hp1 := (mem_Xstar (S := S)).mp h1
  have hp2 := (mem_Xstar (S := S)).mp h2
  have hc : S.conductor = S.mult := (q_eq_one_characterization S hq).1
  have hp1pos : 0 < p.1 := Nat.pos_of_ne_zero hp1.2
  have hp2pos : 0 < p.2 := Nat.pos_of_ne_zero hp2.2
  have hm1 : S.mult ≤ p.1 := S.mult_le ((S.mem_apery.mp hp1.1).1) hp1pos
  have hm2 : S.mult ≤ p.2 := S.mult_le ((S.mem_apery.mp hp2.1).1) hp2pos
  have hnotlt1 : ¬ p.1 < S.mult := Nat.not_lt.mpr hm1
  have hnotsub1 : p.1 - S.mult ∉ S :=
    ((S.mem_apery.mp hp1.1).2).resolve_left hnotlt1
  have hne1 : p.1 ≠ S.mult := by
    intro h; apply hnotsub1; rw [h, Nat.sub_self]; exact S.zero_mem
  have hnotlt2 : ¬ p.2 < S.mult := Nat.not_lt.mpr hm2
  have hnotsub2 : p.2 - S.mult ∉ S :=
    ((S.mem_apery.mp hp2.1).2).resolve_left hnotlt2
  have hne2 : p.2 ≠ S.mult := by
    intro h; apply hnotsub2; rw [h, Nat.sub_self]; exact S.zero_mem
  have hbound := S.apery_le_frob_add_mult hsum
  have hfr : S.frob + 1 = S.mult := by
    have hcd : S.conductor = S.frob + 1 := rfl
    omega
  omega

lemma vmf_eq_zero_of_q_eq_one (hq : S.q = 1) : vmf S = 0 := by
  have hE := edgeFinset_empty_of_q_eq_one S hq
  have hset : {r : ℝ | ∃ w : (ℕ × ℕ) → ℝ, Feasible S w ∧ r = vmObj S w} = {0} := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp [vmObj, hE]
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨fun _ => 0, feasible_zero S, ?_⟩
      simp [vmObj, hE]
  unfold vmf
  rw [hset]
  simp

/-- Paper 28, Corollary `cor:matchingzero`, first (general) assertion:
when `ρ = 0`, `τ(X) ≥ |V| + (q−2)/2 · vm_f(G)`. -/
theorem matchingzero_general (hρ : S.rho = 0) :
    ∑ x ∈ Xstar S, (depth S x : ℝ) ≥
      ((Vfinset S).card : ℝ) + ((S.q : ℝ) - 2) / 2 * vmf S := by
  by_cases hq1 : S.q = 1
  · have hvmf0 : vmf S = 0 := vmf_eq_zero_of_q_eq_one S hq1
    rw [hvmf0, mul_zero, add_zero]
    have hm := matchingbound S
    have hm0 := muF_nonneg S
    linarith
  · have hq2 : 2 ≤ S.q := by
      have := S.q_pos
      omega
    have heq := muF_eq_scale_vmf S hρ hq2
    have hm := matchingbound S
    rw [heq] at hm
    exact hm

end Paper28MatchingBound

#print axioms Paper28MatchingBound.matchingbound
#print axioms Paper28MatchingBound.matchingzero_general
#print axioms Paper28MatchingBound.muF_eq_scale_vmf
