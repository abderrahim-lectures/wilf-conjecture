import NSFormal.Core

/-!
# Core numerical-semigroup identities (Eliahou profile arithmetic)

This module proves, on the shared `NSFormal.Core` API (which itself is built on
Mathlib's `AddSubmonoid ℕ` and TauCeti's `IsNumericalSemigroup` and Apéry set):

* `dq_eq_mult_sub_pq`          : `d_q = m - p_q`;
* `dq_eq_sum_alpha`            : `d_q = Σ_{i=0}^q α_i` (for `q ≥ 2`);
* `L_card_eq_sum_alpha`        : `|L| = Σ_{i=0}^{q-1} (q-i) α_i`;
* `W_eq_W0_add_pq`             : `W = W₀ + p_q (|L| - q)`;
* `W0_eq_definitional`         : `W₀ = n |L| - q d_q + ρ` (definitional);
* `W_eq_completion_profile`    : the completion profile identity
  `W = (e-q)Σ + eD + q(n-1-α_q) + ρ` (for `q ≥ 2`);
* `card_L_ge_depth`            : `|L| ≥ q`.

Every proof is explicit: no `sorry`, `admit`, `native_decide` or new axioms.
The auxiliary lemmas are private to this file (the shared `Core` file is not
modified); they are the level-interval, primitives and Apéry-level facts used
by the summation identities.
-/

namespace NSFormal

open AddSubmonoid
open scoped BigOperators

variable {S : AddSubmonoid ℕ}

private lemma one_le_of_two_le {a : ℕ} (h : 2 ≤ a) : 1 ≤ a :=
  Nat.le_of_succ_le h

private lemma add_swap_right (a b c : ℕ) : (a + b) + c = (a + c) + b := by
  calc
    (a + b) + c = a + (b + c) := Nat.add_assoc a b c
    _ = a + (c + b) := by rw [Nat.add_comm b c]
    _ = (a + c) + b := (Nat.add_assoc a c b).symm

/-! ## Basic facts about `mult`, `cond`, `depth`, `rho` -/

private lemma mult_mem' (hS : S.IsNumericalSemigroup) : mult S ∈ S :=
  AddSubmonoid.numericalMultiplicity_mem hS

private lemma mult_pos' (hS : S.IsNumericalSemigroup) : 0 < mult S :=
  AddSubmonoid.numericalMultiplicity_pos hS

private lemma mult_le' {x : ℕ} (hx : x ∈ S) (hpos : 0 < x) : mult S ≤ x :=
  S.numericalMultiplicity_le hx hpos

private lemma mem_of_cond_le (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hn : cond S ≤ n) : n ∈ S :=
  AddSubmonoid.mem_of_numericalConductor_le hS hn

private lemma cond_mem (hS : S.IsNumericalSemigroup) : cond S ∈ S :=
  mem_of_cond_le hS (le_refl (cond S))

private lemma cond_pos (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 0 < cond S := by
  apply Nat.pos_of_ne_zero
  intro hc0
  exact hne ((AddSubmonoid.numericalConductor_eq_zero_iff hS).mp hc0)

private lemma mult_le_cond (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    mult S ≤ cond S :=
  mult_le' (cond_mem hS) (cond_pos hS hne)

private lemma divider_add_mod (S : AddSubmonoid ℕ) :
    depth S * mult S + (cond S + mult S - 1) % mult S = cond S + mult S - 1 := by
  unfold depth
  rw [Nat.mul_comm]
  exact Nat.div_add_mod (cond S + mult S - 1) (mult S)

private lemma cond_le_depth_mul (hS : S.IsNumericalSemigroup) :
    cond S ≤ depth S * mult S := by
  have hm : 0 < mult S := mult_pos' hS
  have hm1 : 1 ≤ mult S := Nat.succ_le_of_lt hm
  let r := (cond S + mult S - 1) % mult S
  have hdiv : depth S * mult S + r = cond S + mult S - 1 := divider_add_mod S
  have hdiv' : depth S * mult S + r = cond S + (mult S - 1) := by
    rw [hdiv, Nat.add_sub_assoc hm1]
  have hr : r < mult S := Nat.mod_lt _ hm
  by_contra hnot
  have hlt : depth S * mult S < cond S := Nat.lt_of_not_ge hnot
  have hsucc : depth S * mult S + 1 ≤ cond S := Nat.succ_le_of_lt hlt
  have hle : depth S * mult S + 1 + (mult S - 1) ≤ cond S + (mult S - 1) :=
    Nat.add_le_add_right hsucc (mult S - 1)
  have hleft : depth S * mult S + 1 + (mult S - 1) = depth S * mult S + mult S := by
    calc
      depth S * mult S + 1 + (mult S - 1)
          = depth S * mult S + (1 + (mult S - 1)) :=
            Nat.add_assoc (depth S * mult S) 1 (mult S - 1)
      _ = depth S * mult S + ((mult S - 1) + 1) := by
            rw [Nat.add_comm 1 (mult S - 1)]
      _ = depth S * mult S + mult S := by rw [Nat.sub_add_cancel hm1]
  have hle' : depth S * mult S + mult S ≤ depth S * mult S + r := by
    calc
      depth S * mult S + mult S
          = depth S * mult S + 1 + (mult S - 1) := hleft.symm
      _ ≤ cond S + (mult S - 1) := hle
      _ = depth S * mult S + r := hdiv'.symm
  have hlt' : depth S * mult S + r < depth S * mult S + mult S :=
    Nat.add_lt_add_left hr (depth S * mult S)
  exact (Nat.not_lt_of_ge hle') hlt'

private lemma cond_add_rho (hS : S.IsNumericalSemigroup) :
    cond S + rho S = depth S * mult S :=
  Nat.add_sub_cancel' (cond_le_depth_mul hS)

private lemma rho_lt_mult (hS : S.IsNumericalSemigroup) : rho S < mult S := by
  have hm : 0 < mult S := mult_pos' hS
  have hm1 : 1 ≤ mult S := Nat.succ_le_of_lt hm
  let r := (cond S + mult S - 1) % mult S
  have hdiv : depth S * mult S + r = cond S + mult S - 1 := divider_add_mod S
  have hdiv' : depth S * mult S + r = cond S + (mult S - 1) := by
    rw [hdiv, Nat.add_sub_assoc hm1]
  have hsum : cond S + rho S = depth S * mult S := cond_add_rho hS
  have hsumr : cond S + rho S + r = cond S + (mult S - 1) := by
    rw [hsum]
    exact hdiv'
  have hcancel : rho S + r = mult S - 1 := by
    apply Nat.add_left_cancel (n := cond S)
    calc
      cond S + (rho S + r) = cond S + rho S + r :=
        (Nat.add_assoc (cond S) (rho S) r).symm
      _ = cond S + (mult S - 1) := hsumr
  have hle : rho S ≤ mult S - 1 := by
    rw [← hcancel]
    exact Nat.le_add_right (rho S) r
  exact Nat.lt_of_le_of_lt hle (Nat.sub_lt_self Nat.zero_lt_one hm1)

private lemma cond_eq_depth_mul_sub_rho (hS : S.IsNumericalSemigroup) :
    cond S = depth S * mult S - rho S := by
  rw [← cond_add_rho hS, Nat.add_sub_cancel]

private lemma q_succ_mul_sub_rho (hS : S.IsNumericalSemigroup) :
    (depth S + 1) * mult S - rho S = cond S + mult S := by
  have hsum : cond S + rho S = depth S * mult S := cond_add_rho hS
  have hq : (depth S + 1) * mult S = cond S + mult S + rho S := by
    rw [Nat.succ_mul, ← hsum]
    calc
      cond S + rho S + mult S = cond S + (rho S + mult S) :=
        Nat.add_assoc (cond S) (rho S) (mult S)
      _ = cond S + (mult S + rho S) := by rw [Nat.add_comm (rho S) (mult S)]
      _ = cond S + mult S + rho S := (Nat.add_assoc (cond S) (mult S) (rho S)).symm
  rw [hq, Nat.add_sub_cancel]

private lemma depth_pos (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    0 < depth S := by
  have hm : 0 < mult S := mult_pos' hS
  have hc : 0 < cond S := cond_pos hS hne
  have hc1 : 1 ≤ cond S := Nat.succ_le_of_lt hc
  have hle : mult S ≤ cond S + mult S - 1 := by
    have h1 : 1 + mult S ≤ cond S + mult S := Nat.add_le_add_right hc1 (mult S)
    have h2 : (1 + mult S) - 1 ≤ cond S + mult S - 1 := Nat.sub_le_sub_right h1 1
    have h3 : (1 + mult S) - 1 = mult S := by
      rw [Nat.add_comm 1 (mult S), Nat.add_sub_cancel]
    rw [h3] at h2
    exact h2
  unfold depth
  exact Nat.div_pos hle hm

/-! ## The level intervals and primitive elements -/

private lemma mem_levelIco {j x : ℕ} :
    x ∈ levelIco S j ↔ inLevel S j x := by
  unfold levelIco inLevel
  exact Finset.mem_Ico

private lemma mem_Slevel {j x : ℕ} :
    x ∈ Slevel S j ↔ x ∈ S ∧ inLevel S j x := by
  classical
  unfold Slevel
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hI, hSx⟩
    exact ⟨hSx, (mem_levelIco).mp hI⟩
  · intro hx
    exact Finset.mem_filter.mpr ⟨(mem_levelIco).mpr hx.2, hx.1⟩

private lemma mem_Plevel {j x : ℕ} :
    x ∈ Plevel S j ↔ x ∈ Slevel S j ∧ IsPrimitive S x := by
  classical
  unfold Plevel
  exact Finset.mem_filter

private lemma mem_Dq {x : ℕ} :
    x ∈ Dq S ↔ x ∈ Slevel S (depth S) ∧ ¬ IsPrimitive S x := by
  classical
  unfold Dq
  exact Finset.mem_filter

private lemma primitive_lt_cond_add_mult (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    {x : ℕ} (hx : IsPrimitive S x) : x < cond S + mult S := by
  by_contra hge
  have hge' : cond S + mult S ≤ x := Nat.le_of_not_gt hge
  have hm : 0 < mult S := mult_pos' hS
  have hm_le : mult S ≤ x := Nat.le_trans (Nat.le_add_left (mult S) (cond S)) hge'
  have hcomm : mult S + cond S ≤ x := by
    rw [Nat.add_comm]
    exact hge'
  have hsub_ge : cond S ≤ x - mult S := Nat.le_sub_of_add_le' hcomm
  have hxm_mem : x - mult S ∈ S := mem_of_cond_le hS hsub_ge
  have hpos_xm : 0 < x - mult S :=
    Nat.lt_of_lt_of_le (cond_pos hS hne) hsub_ge
  have hdecomp : x = mult S + (x - mult S) := (Nat.add_sub_cancel' hm_le).symm
  exact hx.2.2 (mult S) (x - mult S) (mult_mem' hS) hxm_mem hm hpos_xm hdecomp

private lemma mem_primitives (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) {x : ℕ} :
    x ∈ primitives S ↔ IsPrimitive S x := by
  classical
  unfold primitives
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).2
  · intro hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (primitive_lt_cond_add_mult hS hne hx), hx⟩

private lemma mem_L {n : ℕ} : n ∈ L S ↔ n ∈ S ∧ n < cond S := by
  classical
  unfold L
  constructor
  · intro h
    rcases Finset.mem_filter.mp h with ⟨hr, hs⟩
    exact ⟨hs, Finset.mem_range.mp hr⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2, h.1⟩

private lemma mem_Pleft {x : ℕ} :
    x ∈ Pleft S ↔ x ∈ primitives S ∧ x < cond S := by
  classical
  unfold Pleft
  exact Finset.mem_filter

private lemma mem_apery_finset (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ X S ↔ x ∈ S.aperySet (mult S) := by
  classical
  unfold X
  have hfin : (S.aperySet (mult S)).Finite := AddSubmonoid.IsNumericalSemigroup.finite_aperySet hS (n := mult S)
  rw [dite_eq_left hfin]
  exact hfin.mem_toFinset

private lemma card_X_eq_mult (hS : S.IsNumericalSemigroup) :
    (X S).card = mult S := by
  classical
  have hfin : (S.aperySet (mult S)).Finite := AddSubmonoid.IsNumericalSemigroup.finite_aperySet hS (n := mult S)
  have hX : X S = hfin.toFinset := by
    unfold X
    exact dite_eq_left hfin
  rw [hX, ← Set.ncard_eq_toFinset_card _ hfin]
  exact AddSubmonoid.IsNumericalSemigroup.ncard_aperySet hS (mult_mem' hS)

private lemma mem_Xlevel (hS : S.IsNumericalSemigroup) {j x : ℕ} :
    x ∈ Xlevel S j ↔ x ∈ S.aperySet (mult S) ∧ inLevel S j x := by
  classical
  unfold Xlevel
  constructor
  · intro hx
    rcases Finset.mem_filter.mp hx with ⟨hX, hlev⟩
    exact ⟨(mem_apery_finset hS).mp hX, hlev⟩
  · intro hx
    exact Finset.mem_filter.mpr ⟨(mem_apery_finset hS).mpr hx.1, hx.2⟩

private lemma apery_lt_cond_add_mult (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.aperySet (mult S)) : x < cond S + mult S := by
  have hpos : mult S ≠ 0 := (mult_pos' hS).ne'
  have hmax := AddSubmonoid.IsNumericalSemigroup.isGreatest_aperySet hS (S := S) (n := mult S) hpos
  have hxle : x ≤ cond S + mult S - 1 := hmax.2 hx
  have hm : 0 < mult S := mult_pos' hS
  have hc1 : 0 < cond S + mult S := Nat.add_pos_right (cond S) hm
  have hle : cond S + mult S - 1 < cond S + mult S :=
    Nat.sub_lt_self Nat.zero_lt_one (Nat.succ_le_of_lt hc1)
  exact Nat.lt_of_le_of_lt hxle hle

private lemma Xlevel_disjoint (hS : S.IsNumericalSemigroup) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Xlevel S i) (Xlevel S j) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := (mem_Xlevel hS).mp hxi
  have hj := (mem_Xlevel hS).mp hxj
  unfold inLevel at hi hj
  have hm := mult_pos' hS
  have hr := rho_lt_mult hS
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : i + 1 ≤ j := Nat.succ_le_of_lt hlt
    have hupper : (i + 1) * mult S - rho S ≤ j * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right (mult S) hstep) (rho S)
    exact Nat.not_lt_of_ge (Nat.le_trans hupper hj.2.1) hi.2.2
  · have hstep : j + 1 ≤ i := Nat.succ_le_of_lt hgt
    have hupper : (j + 1) * mult S - rho S ≤ i * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right (mult S) hstep) (rho S)
    exact Nat.not_lt_of_ge (Nat.le_trans hupper hi.2.1) hj.2.2

private lemma levelIco_q_eq (hS : S.IsNumericalSemigroup) :
    levelIco S (depth S) = Finset.Ico (cond S) (cond S + mult S) := by
  ext x
  rw [mem_levelIco]
  unfold inLevel
  rw [Finset.mem_Ico]
  have hc : cond S = depth S * mult S - rho S := cond_eq_depth_mul_sub_rho hS
  have hbound : (depth S + 1) * mult S - rho S = cond S + mult S :=
    q_succ_mul_sub_rho hS
  rw [← hc, hbound]

private lemma Slevel_q_eq (hS : S.IsNumericalSemigroup) :
    Slevel S (depth S) = Finset.Ico (cond S) (cond S + mult S) := by
  classical
  ext x
  rw [mem_Slevel]
  constructor
  · intro hx
    have hmem : x ∈ levelIco S (depth S) := (mem_levelIco).mpr hx.2
    rw [levelIco_q_eq hS] at hmem
    exact hmem
  · intro hI
    have hI' := Finset.mem_Ico.mp hI
    refine ⟨mem_of_cond_le hS hI'.1, ?_⟩
    unfold inLevel
    rw [← cond_eq_depth_mul_sub_rho hS, q_succ_mul_sub_rho hS]
    exact hI'

private lemma card_Slevel_q (hS : S.IsNumericalSemigroup) :
    (Slevel S (depth S)).card = mult S := by
  rw [Slevel_q_eq hS, Nat.card_Ico]
  exact Nat.add_sub_cancel_left (cond S) (mult S)

private lemma Xlevel_zero_eq (hS : S.IsNumericalSemigroup) : Xlevel S 0 = {0} := by
  classical
  ext x
  rw [Finset.mem_singleton, mem_Xlevel hS]
  constructor
  · rintro ⟨hxap, hxlev⟩
    unfold inLevel at hxlev
    have hxS : x ∈ S := hxap.1
    by_contra hx0
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxge : mult S ≤ x := mult_le' hxS hxpos
    have hxlt : x < mult S - rho S := by
      have h := hxlev.2
      rw [Nat.zero_add, Nat.one_mul] at h
      exact h
    have hle : mult S - rho S ≤ mult S := Nat.sub_le (mult S) (rho S)
    exact (Nat.not_lt_of_ge hxge) (Nat.lt_of_lt_of_le hxlt hle)
  · rintro rfl
    have hm := mult_pos' hS
    refine ⟨?_, ?_⟩
    · rw [AddSubmonoid.mem_aperySet]
      refine ⟨S.zero_mem, ?_⟩
      intro t ht htm
      exact (Nat.ne_of_gt (Nat.add_pos_right t hm)) htm
    · unfold inLevel
      have hr := rho_lt_mult hS
      have hlow : 0 * mult S - rho S ≤ 0 := by
        calc
          0 * mult S - rho S ≤ 0 * mult S := Nat.sub_le _ _
          _ = 0 := Nat.zero_mul (mult S)
      have hup : 0 < (0 + 1) * mult S - rho S := by
        rw [Nat.zero_add, Nat.one_mul]
        exact Nat.sub_pos_of_lt hr
      exact ⟨hlow, hup⟩

private lemma Slevel_zero_eq (hS : S.IsNumericalSemigroup) : Slevel S 0 = {0} := by
  classical
  ext x
  rw [Finset.mem_singleton, mem_Slevel]
  constructor
  · rintro ⟨hxS, hxlev⟩
    by_contra hx0
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxge : mult S ≤ x := mult_le' hxS hxpos
    unfold inLevel at hxlev
    have hxlt : x < mult S - rho S := by
      have h := hxlev.2
      rw [Nat.zero_add, Nat.one_mul] at h
      exact h
    have hle : mult S - rho S ≤ mult S := Nat.sub_le (mult S) (rho S)
    exact (Nat.not_lt_of_ge hxge) (Nat.lt_of_lt_of_le hxlt hle)
  · rintro rfl
    refine ⟨S.zero_mem, ?_⟩
    unfold inLevel
    have hr := rho_lt_mult hS
    have hlow : 0 * mult S - rho S ≤ 0 := by
      calc
        0 * mult S - rho S ≤ 0 * mult S := Nat.sub_le _ _
        _ = 0 := Nat.zero_mul (mult S)
    have hup : 0 < (0 + 1) * mult S - rho S := by
      rw [Nat.zero_add, Nat.one_mul]
      exact Nat.sub_pos_of_lt hr
    exact ⟨hlow, hup⟩

private lemma alpha_zero (hS : S.IsNumericalSemigroup) (hq : 1 ≤ depth S) :
    alpha S 0 = 1 := by
  unfold alpha
  have h0 : 0 < depth S := Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  rw [ite_eq_left h0, Xlevel_zero_eq hS, Finset.card_singleton]

private lemma alpha_of_lt {i : ℕ} (hi : i < depth S) :
    alpha S i = (Xlevel S i).card := by
  unfold alpha
  rw [ite_eq_left hi]

private lemma alpha_q_eq : alpha S (depth S) = (XqDec S).card := by
  unfold alpha XqDec
  rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

/-! ## Primitives, embedding dimension and the last level -/

private lemma primitives_eq_Pleft_union_Plevel_q (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    primitives S = Pleft S ∪ Plevel S (depth S) := by
  classical
  ext x
  constructor
  · intro hx
    have hx' := (mem_primitives hS hne).mp hx
    by_cases hlt : x < cond S
    · exact Finset.mem_union_left _ (mem_Pleft.mpr ⟨hx, hlt⟩)
    · have hc : cond S ≤ x := Nat.le_of_not_gt hlt
      have hltcm : x < cond S + mult S := primitive_lt_cond_add_mult hS hne hx'
      refine Finset.mem_union_right _ ?_
      rw [mem_Plevel]
      refine ⟨?_, hx'⟩
      rw [mem_Slevel]
      refine ⟨hx'.1, ?_⟩
      unfold inLevel
      rw [← cond_eq_depth_mul_sub_rho hS, q_succ_mul_sub_rho hS]
      exact ⟨hc, hltcm⟩
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (mem_Pleft.mp h).1
    · exact (mem_primitives hS hne).mpr (mem_Plevel.mp h).2

private lemma disjoint_Pleft_Plevel_q (hS : S.IsNumericalSemigroup) :
    Disjoint (Pleft S) (Plevel S (depth S)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hlt : x < cond S := (mem_Pleft.mp hx1).2
  have hlev : inLevel S (depth S) x := (mem_Slevel.mp (mem_Plevel.mp hx2).1).2
  unfold inLevel at hlev
  rw [← cond_eq_depth_mul_sub_rho hS] at hlev
  exact (Nat.not_lt_of_ge hlev.1) hlt

private lemma embeddingDim_eq_Pleft_add_pq (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    embDim S = nLeft S + pq S := by
  calc
    embDim S = (primitives S).card := rfl
    _ = (Pleft S ∪ Plevel S (depth S)).card := by
          rw [primitives_eq_Pleft_union_Plevel_q hS hne]
    _ = (Pleft S).card + (Plevel S (depth S)).card :=
          Finset.card_union_of_disjoint (disjoint_Pleft_Plevel_q hS)
    _ = nLeft S + pq S := rfl

private lemma pq_add_dq (hS : S.IsNumericalSemigroup) :
    pq S + dq S = mult S := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Slevel S (depth S)) (p := fun x => IsPrimitive S x)
  calc
    pq S + dq S = (Plevel S (depth S)).card + (Dq S).card := rfl
    _ = (Slevel S (depth S)).card := h
    _ = mult S := card_Slevel_q hS

/-! ## Partition of the Apéry set into levels -/

private lemma exists_mem_Xlevel (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.aperySet (mult S)) :
    ∃ j ≤ depth S, x ∈ Xlevel S j := by
  have hm : 0 < mult S := mult_pos' hS
  have hbound : (depth S + 1) * mult S - rho S = cond S + mult S :=
    q_succ_mul_sub_rho hS
  have hlt : x < (depth S + 1) * mult S - rho S := by
    rw [hbound]
    exact apery_lt_cond_add_mult hS hx
  let j := (x + rho S) / mult S
  have hjdiv := Nat.div_add_mod (x + rho S) (mult S)
  have hjrem : (x + rho S) % mult S < mult S := Nat.mod_lt _ hm
  have hjmul : j * mult S ≤ x + rho S := by
    change ((x + rho S) / mult S) * mult S ≤ x + rho S
    exact Nat.div_mul_le_self _ _
  have hxlt : x + rho S < (j + 1) * mult S := by
    have h : j * mult S + (x + rho S) % mult S = x + rho S := by
      change ((x + rho S) / mult S) * mult S + (x + rho S) % mult S = x + rho S
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hstep : (j + 1) * mult S = j * mult S + mult S := by ring
    calc
      x + rho S = j * mult S + (x + rho S) % mult S := h.symm
      _ < j * mult S + mult S := Nat.add_lt_add_left hjrem (j * mult S)
      _ = (j + 1) * mult S := hstep.symm
  have hbase : j * mult S - rho S ≤ x := Nat.sub_le_iff_le_add.mpr hjmul
  have hupper : x < (j + 1) * mult S - rho S := Nat.lt_sub_iff_add_lt.mpr hxlt
  have hjle : j ≤ depth S := by
    have hxrho_lt : x + rho S < (depth S + 1) * mult S :=
      Nat.lt_sub_iff_add_lt.mp hlt
    have hjlt_succ : j < depth S + 1 := by
      by_contra hge
      have hge' : depth S + 1 ≤ j := Nat.le_of_not_gt hge
      have hmul : (depth S + 1) * mult S ≤ j * mult S :=
        Nat.mul_le_mul_right (mult S) hge'
      have hle : j * mult S ≤ x + rho S := hjmul
      exact (Nat.not_lt_of_ge (Nat.le_trans hmul hle)) hxrho_lt
    exact Nat.lt_succ_iff.mp hjlt_succ
  refine ⟨j, hjle, ?_⟩
  rw [mem_Xlevel hS]
  exact ⟨hx, by unfold inLevel; exact ⟨hbase, hupper⟩⟩

private lemma X_eq_biUnion_Xlevel (hS : S.IsNumericalSemigroup) :
    X S = (Finset.range (depth S + 1)).biUnion (fun j => Xlevel S j) := by
  classical
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    have hx' : x ∈ S.aperySet (mult S) := (mem_apery_finset hS).mp hx
    obtain ⟨j, hjle, hxj⟩ := exists_mem_Xlevel hS hx'
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), hxj⟩
  · rintro ⟨j, -, hxj⟩
    exact (mem_apery_finset hS).mpr ((mem_Xlevel hS).mp hxj).1

private lemma card_X_eq_sum_Xlevel (hS : S.IsNumericalSemigroup) :
    (X S).card = ∑ j ∈ Finset.range (depth S + 1), (Xlevel S j).card := by
  classical
  rw [X_eq_biUnion_Xlevel hS, Finset.card_biUnion]
  intro i hi j hj hij
  exact Xlevel_disjoint hS hij

/-! ## The left part `L` and the level recurrence -/

private lemma L_eq_biUnion_Slevel (hS : S.IsNumericalSemigroup) :
    L S = (Finset.range (depth S)).biUnion (fun j => Slevel S j) := by
  classical
  ext x
  rw [Finset.mem_biUnion, mem_L]
  constructor
  · rintro ⟨hxS, hxc⟩
    have hm := mult_pos' hS
    have hr := rho_lt_mult hS
    let j := (x + rho S) / mult S
    have hdiv : j * mult S + (x + rho S) % mult S = x + rho S := by
      change ((x + rho S) / mult S) * mult S + (x + rho S) % mult S = x + rho S
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have hrem : (x + rho S) % mult S < mult S := Nat.mod_lt _ hm
    have hjmul : j * mult S ≤ x + rho S := by
      have := Nat.div_mul_le_self (x + rho S) (mult S)
      simpa [j, Nat.mul_comm] using this
    have hlt : x + rho S < (j + 1) * mult S := by
      have hstep : (j + 1) * mult S = j * mult S + mult S := by ring
      calc
        x + rho S = j * mult S + (x + rho S) % mult S := hdiv.symm
        _ < j * mult S + mult S := Nat.add_lt_add_left hrem (j * mult S)
        _ = (j + 1) * mult S := hstep.symm
    have hbase : j * mult S - rho S ≤ x := Nat.sub_le_iff_le_add.mpr hjmul
    have hupper : x < (j + 1) * mult S - rho S := Nat.lt_sub_iff_add_lt.mpr hlt
    have hc_eq : cond S = depth S * mult S - rho S := cond_eq_depth_mul_sub_rho hS
    have hjlt : j < depth S := by
      have hxrho_lt : x + rho S < depth S * mult S := by
        have hxc' : x < depth S * mult S - rho S := by
          rw [← hc_eq]
          exact hxc
        exact Nat.lt_sub_iff_add_lt.mp hxc'
      by_contra hge
      have hqle : depth S ≤ j := Nat.le_of_not_gt hge
      have hle : depth S * mult S ≤ j * mult S := Nat.mul_le_mul_right _ hqle
      exact (Nat.not_lt_of_ge (Nat.le_trans hle hjmul)) hxrho_lt
    refine ⟨j, Finset.mem_range.mpr hjlt, ?_⟩
    rw [mem_Slevel]
    refine ⟨hxS, ?_⟩
    unfold inLevel
    exact ⟨hbase, hupper⟩
  · rintro ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    have hx := (mem_Slevel.mp hxj)
    refine ⟨hx.1, ?_⟩
    have hlev := hx.2
    unfold inLevel at hlev
    have hc_eq : cond S = depth S * mult S - rho S := cond_eq_depth_mul_sub_rho hS
    have hle : (j + 1) * mult S ≤ depth S * mult S :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    have hsub : (j + 1) * mult S - rho S ≤ depth S * mult S - rho S :=
      Nat.sub_le_sub_right hle (rho S)
    have hxlt : x < depth S * mult S - rho S :=
      Nat.lt_of_lt_of_le hlev.2 hsub
    rw [hc_eq]
    exact hxlt

private lemma card_L_eq_sum_Slevel (hS : S.IsNumericalSemigroup) :
    (L S).card = ∑ j ∈ Finset.range (depth S), (Slevel S j).card := by
  classical
  rw [L_eq_biUnion_Slevel hS, Finset.card_biUnion]
  intro i hi j hj hij
  change Disjoint (Slevel S i) (Slevel S j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi' := mem_Slevel.mp hxi
  have hj' := mem_Slevel.mp hxj
  have hli := hi'.2
  have hlj := hj'.2
  unfold inLevel at hli hlj
  have hne : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
  rcases hne with hlt | hgt
  · have hstep : i + 1 ≤ j := Nat.succ_le_of_lt hlt
    have hupper : (i + 1) * mult S - rho S ≤ j * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hstep) (rho S)
    exact (Nat.not_lt_of_ge (Nat.le_trans hupper hlj.1)) hli.2
  · have hstep : j + 1 ≤ i := Nat.succ_le_of_lt hgt
    have hupper : (j + 1) * mult S - rho S ≤ i * mult S - rho S :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hstep) (rho S)
    exact (Nat.not_lt_of_ge (Nat.le_trans hupper hli.1)) hlj.2

private lemma sub_one_mul_add {i : ℕ} (hi : 1 ≤ i) :
    (i - 1) * mult S + mult S = i * mult S := by
  have h : (i - 1 + 1) * mult S = i * mult S := by
    rw [Nat.sub_add_cancel hi]
  rw [Nat.add_mul, Nat.one_mul] at h
  exact h

private lemma Slevel_eq_image_add_union (hS : S.IsNumericalSemigroup) {i : ℕ}
    (hi1 : 1 ≤ i) (_hiq : i < depth S) :
    Slevel S i = (Slevel S (i - 1)).image (fun x => x + mult S) ∪ Xlevel S i := by
  classical
  ext x
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    have hxS := mem_Slevel.mp hx
    have hxlev := hxS.2
    unfold inLevel at hxlev
    by_cases hxm : x - mult S ∈ S
    · left
      have hxpos : 0 < x := by
        by_contra hzero
        have hx0 : x = 0 := Nat.eq_zero_of_not_pos hzero
        subst hx0
        have hle : mult S ≤ i * mult S := by
          calc
            mult S = 1 * mult S := by rw [one_mul]
            _ ≤ i * mult S := Nat.mul_le_mul_right (mult S) hi1
        have hpos : 0 < i * mult S - rho S :=
          Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (rho_lt_mult hS) hle)
        exact (Nat.not_lt_of_ge hxlev.1) hpos
      have hxge : mult S ≤ x := mult_le' hxS.1 hxpos
      refine ⟨x - mult S, ?_, ?_⟩
      · rw [mem_Slevel]
        refine ⟨hxm, ?_⟩
        unfold inLevel
        have hm := mult_pos' hS
        have hrr := rho_lt_mult hS
        have hsubmul := sub_one_mul_add (S := S) hi1
        have hsubeq : i - 1 + 1 = i := Nat.sub_add_cancel hi1
        have hstep : (i + 1) * mult S = i * mult S + mult S := by ring
        rw [hsubeq]
        have hxeq : x = (x - mult S) + mult S := (Nat.sub_add_cancel hxge).symm
        have hx_rho : x + rho S = ((x - mult S) + rho S) + mult S := by
          calc
            x + rho S = ((x - mult S) + mult S) + rho S :=
              congrArg (fun z => z + rho S) hxeq
            _ = ((x - mult S) + rho S) + mult S :=
                add_swap_right (x - mult S) (mult S) (rho S)
        have hlow1 : i * mult S ≤ x + rho S := Nat.sub_le_iff_le_add.mp hxlev.1
        have hlow2 : (i - 1) * mult S + mult S ≤ ((x - mult S) + rho S) + mult S := by
          rw [hsubmul, ← hx_rho]
          exact hlow1
        have hlow : (i - 1) * mult S ≤ (x - mult S) + rho S :=
          Nat.add_le_add_iff_right.mp hlow2
        have hlow' : (i - 1) * mult S - rho S ≤ x - mult S :=
          Nat.sub_le_iff_le_add.mpr hlow
        have hup1 : x + rho S < (i + 1) * mult S :=
          Nat.lt_sub_iff_add_lt.mp hxlev.2
        have hup2 : ((x - mult S) + rho S) + mult S < i * mult S + mult S := by
          rw [← hx_rho, ← hstep]
          exact hup1
        have hup3 : (x - mult S) + rho S < i * mult S :=
          Nat.add_lt_add_iff_right.mp hup2
        have hup' : x - mult S < i * mult S - rho S :=
          Nat.lt_sub_iff_add_lt.mpr hup3
        exact ⟨hlow', hup'⟩
      · exact Nat.sub_add_cancel hxge
    · right
      rw [mem_Xlevel hS]
      refine ⟨?_, ?_⟩
      · rw [AddSubmonoid.mem_aperySet]
        refine ⟨hxS.1, ?_⟩
        intro t ht htm
        apply hxm
        have hxt : x - mult S = t := by
          rw [← htm]
          exact Nat.add_sub_cancel t (mult S)
        rw [hxt]
        exact ht
      · exact hxlev
  · rintro (⟨y, hy, rfl⟩ | hxX)
    · rw [mem_Slevel] at hy
      rcases hy with ⟨hyS, hylev⟩
      rw [mem_Slevel]
      refine ⟨S.add_mem hyS (mult_mem' hS), ?_⟩
      unfold inLevel at hylev ⊢
      have hm := mult_pos' hS
      have hrr := rho_lt_mult hS
      have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      rw [hsub] at hylev
      have hsubmul := sub_one_mul_add (S := S) hi1
      have hstep : (i + 1) * mult S = i * mult S + mult S := by ring
      have hlow1 : (i - 1) * mult S ≤ y + rho S :=
        Nat.sub_le_iff_le_add.mp hylev.1
      have hlow2 : (i - 1) * mult S + mult S ≤ (y + rho S) + mult S :=
        Nat.add_le_add_right hlow1 (mult S)
      have hlow3 : i * mult S ≤ (y + mult S) + rho S := by
        rw [hsubmul, add_swap_right y (rho S) (mult S)] at hlow2
        exact hlow2
      have hlow' : i * mult S - rho S ≤ y + mult S :=
        Nat.sub_le_iff_le_add.mpr hlow3
      have hup1 : y + rho S < i * mult S :=
        Nat.lt_sub_iff_add_lt.mp hylev.2
      have hup2 : (y + rho S) + mult S < i * mult S + mult S :=
        Nat.add_lt_add_right hup1 (mult S)
      have hup3 : (y + mult S) + rho S < (i + 1) * mult S := by
        rw [add_swap_right y (rho S) (mult S), ← hstep] at hup2
        exact hup2
      have hup' : y + mult S < (i + 1) * mult S - rho S :=
        Nat.lt_sub_iff_add_lt.mpr hup3
      exact ⟨hlow', hup'⟩
    · have hx := (mem_Xlevel hS).mp hxX
      rw [mem_Slevel]
      refine ⟨hx.1.1, ?_⟩
      exact hx.2

private lemma card_Xlevel_q_eq_alpha_add_Plevel (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ depth S) :
    (Xlevel S (depth S)).card = alpha S (depth S) + (Plevel S (depth S)).card := by
  classical
  have hq1 : 1 ≤ depth S := one_le_of_two_le hq
  have hP : Plevel S (depth S) = (Xlevel S (depth S)).filter (fun x => IsPrimitive S x) := by
    ext x
    rw [mem_Plevel]
    constructor
    · rintro ⟨hxSl, hxprim⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hxprim⟩
      rw [mem_Xlevel hS]
      have hxSl' := mem_Slevel.mp hxSl
      have hxlev := hxSl'.2
      unfold inLevel at hxlev
      have hm := mult_pos' hS
      have hrr := rho_lt_mult hS
      have hlow : 2 * mult S - rho S ≤ x := by
        have hle : 2 * mult S ≤ depth S * mult S :=
          Nat.mul_le_mul_right (mult S) hq
        exact Nat.le_trans (Nat.sub_le_sub_right hle (rho S)) hxlev.1
      have hxgt : mult S < x := by
        have h1 : mult S < 2 * mult S - rho S := by
          rw [Nat.lt_sub_iff_add_lt]
          have h2 : mult S + rho S < mult S + mult S :=
            Nat.add_lt_add_left (rho_lt_mult hS) (mult S)
          have h2m : 2 * mult S = mult S + mult S := by ring
          rw [h2m]
          exact h2
        exact Nat.lt_of_lt_of_le h1 hlow
      refine ⟨⟨hxSl'.1, ?_⟩, hxlev⟩
      intro t ht htm
      have htpos : 0 < t := by
        by_contra hz
        have ht0 : t = 0 := Nat.eq_zero_of_not_pos hz
        subst ht0
        have hxm : x = mult S := by rw [← htm, Nat.zero_add]
        exact (Nat.lt_irrefl (mult S)) (hxm ▸ hxgt)
      have hxeq : x = mult S + t := htm.symm.trans (Nat.add_comm t (mult S))
      exact hxprim.2.2 (mult S) t (mult_mem' hS) ht hm htpos hxeq
    · intro hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxX, hxprim⟩
      have hxap := (mem_Xlevel hS).mp hxX
      refine ⟨?_, hxprim⟩
      rw [mem_Slevel]
      exact ⟨hxap.1.1, hxap.2⟩
  rw [alpha_q_eq]
  have h := Finset.card_filter_add_card_filter_not
    (s := Xlevel S (depth S)) (p := fun x => IsPrimitive S x)
  have hfilter : {x ∈ Xlevel S (depth S) | ¬ IsPrimitive S x} = XqDec S := by rfl
  rw [← hP, hfilter] at h
  rw [Nat.add_comm]
  exact h.symm

private lemma card_Slevel_prefix (hS : S.IsNumericalSemigroup) :
    ∀ {i : ℕ}, i < depth S →
      (Slevel S i).card = ∑ j ∈ Finset.range (i + 1), alpha S j := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [Slevel_zero_eq hS, Finset.card_singleton, Finset.sum_range_one]
      have hq : 1 ≤ depth S := Nat.succ_le_of_lt hi
      exact (alpha_zero hS hq).symm
  | succ i ih =>
      intro hi
      have hi' : i < depth S := Nat.lt_trans (Nat.lt_succ_self i) hi
      have hstep := Slevel_eq_image_add_union hS (i := i + 1) (Nat.succ_le_succ (Nat.zero_le i)) hi
      have hsub : i + 1 - 1 = i := Nat.add_sub_cancel i 1
      rw [hsub] at hstep
      have hdisj : Disjoint ((Slevel S i).image (fun x => x + mult S)) (Xlevel S (i + 1)) := by
        classical
        rw [Finset.disjoint_left]
        intro x hxim hxX
        rcases Finset.mem_image.mp hxim with ⟨y, hy, rfl⟩
        have hyS := (mem_Slevel.mp hy).1
        have hxap := (mem_Xlevel hS).mp hxX
        exact hxap.1.2 y hyS rfl
      have hinj : Function.Injective (fun x : ℕ => x + mult S) :=
        fun a b h => Nat.add_right_cancel h
      rw [hstep, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinj, ih hi', ← alpha_of_lt hi]
      exact (Finset.sum_range_succ (fun j => alpha S j) (i + 1)).symm

private lemma sum_prefix_identity (f : ℕ → ℕ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n,
        ∑ j ∈ Finset.range (i + 1), f j)
      = ∑ j ∈ Finset.range n, (n - j) * f j := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hL : (∑ i ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (i + 1), f j)
          = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), f j)
            + ∑ j ∈ Finset.range (n + 1), f j := by
        rw [Finset.sum_range_succ]
      have hR : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * f j)
          = (∑ j ∈ Finset.range n, (n + 1 - j) * f j) + f n := by
        rw [Finset.sum_range_succ]
        have h1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
        rw [h1, one_mul]
      have hcoef : (∑ j ∈ Finset.range n, (n - j) * f j)
          + (∑ j ∈ Finset.range n, f j)
          = ∑ j ∈ Finset.range n, (n + 1 - j) * f j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < n := Finset.mem_range.mp hj
        have hle : j ≤ n := Nat.le_of_lt hj'
        have hsum : (n - j + 1) + j = n + 1 := by
          calc
            (n - j + 1) + j = (n - j) + (1 + j) := Nat.add_assoc _ _ _
            _ = (n - j) + (j + 1) := by rw [Nat.add_comm 1 j]
            _ = ((n - j) + j) + 1 := (Nat.add_assoc _ _ _).symm
            _ = n + 1 := by rw [Nat.sub_add_cancel hle]
        have hsubeq : n + 1 - j = (n - j) + 1 :=
          (Nat.eq_sub_of_add_eq hsum).symm
        rw [hsubeq, Nat.add_mul, Nat.one_mul]
      rw [hL, ih, hR, Finset.sum_range_succ]
      rw [← add_assoc, hcoef]

/-! ## The core identities -/

/-- `d_q = m - p_q` (valid for every numerical semigroup, including `⊤`). -/
theorem dq_eq_mult_sub_pq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    dq S = mult S - pq S := by
  classical
  have h := pq_add_dq hS
  have hcomm : dq S + pq S = mult S := by
    rw [Nat.add_comm]
    exact h
  exact Nat.eq_sub_of_add_eq hcomm

/-- `d_q = Σ_{i=0}^q α_i`, for depth `q ≥ 2`.
(The case `q = 1` is exceptional: `α_0 = 1` has no counterpart in `d_q`,
e.g. `S = <2,3>` has `d_1 = 0` and `Σ α_i = 1`.) -/
theorem dq_eq_sum_alpha (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ depth S) :
    dq S = ∑ i ∈ Finset.range (depth S + 1), alpha S i := by
  classical
  have hpart := card_X_eq_sum_Xlevel hS
  rw [card_X_eq_mult hS, Finset.sum_range_succ] at hpart
  have hsum_lt : (∑ i ∈ Finset.range (depth S), (Xlevel S i).card)
      = ∑ i ∈ Finset.range (depth S), alpha S i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [alpha_of_lt (Finset.mem_range.mp hi)]
  rw [hsum_lt] at hpart
  have hXq := card_Xlevel_q_eq_alpha_add_Plevel hS hq
  have hpart2 : mult S
      = (∑ i ∈ Finset.range (depth S), alpha S i)
        + (alpha S (depth S) + pq S) := by
    calc
      mult S = (∑ i ∈ Finset.range (depth S), alpha S i)
          + (Xlevel S (depth S)).card := hpart
      _ = (∑ i ∈ Finset.range (depth S), alpha S i)
          + (alpha S (depth S) + (Plevel S (depth S)).card) := by rw [hXq]
      _ = (∑ i ∈ Finset.range (depth S), alpha S i)
          + (alpha S (depth S) + pq S) := rfl
  have hp := pq_add_dq hS
  have hstep : pq S + dq S
      = ((∑ i ∈ Finset.range (depth S), alpha S i) + alpha S (depth S)) + pq S := by
    calc
      pq S + dq S = mult S := hp
      _ = (∑ i ∈ Finset.range (depth S), alpha S i)
          + (alpha S (depth S) + pq S) := hpart2
      _ = ((∑ i ∈ Finset.range (depth S), alpha S i) + alpha S (depth S)) + pq S :=
          (Nat.add_assoc _ _ _).symm
  have hcancel : dq S
      = (∑ i ∈ Finset.range (depth S), alpha S i) + alpha S (depth S) := by
    have hleft : dq S + pq S
        = ((∑ i ∈ Finset.range (depth S), alpha S i) + alpha S (depth S)) + pq S := by
      rw [Nat.add_comm (dq S) (pq S)]
      exact hstep
    exact Nat.add_right_cancel hleft
  rw [Finset.sum_range_succ]
  exact hcancel

/-- `|L| = Σ_{i=0}^{q-1} (q-i) α_i` for every numerical semigroup. -/
theorem L_card_eq_sum_alpha (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    (L S).card = ∑ i ∈ Finset.range (depth S), (depth S - i) * alpha S i := by
  classical
  rw [card_L_eq_sum_Slevel hS]
  have hprefix : ∀ i ∈ Finset.range (depth S),
      (Slevel S i).card = ∑ j ∈ Finset.range (i + 1), alpha S j := by
    intro i hi
    exact card_Slevel_prefix hS (Finset.mem_range.mp hi)
  calc
    (∑ i ∈ Finset.range (depth S), (Slevel S i).card)
        = ∑ i ∈ Finset.range (depth S),
            ∑ j ∈ Finset.range (i + 1), alpha S j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hprefix i hi
    _ = ∑ j ∈ Finset.range (depth S), (depth S - j) * alpha S j :=
          sum_prefix_identity (alpha S) (depth S)

/-- `|L| ≥ q`: the number of elements below the conductor is at least the depth. -/
theorem card_L_ge_depth (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) :
    depth S ≤ (L S).card := by
  by_cases hq0 : depth S = 0
  · rw [hq0]
    exact Nat.zero_le _
  · have hqpos : 1 ≤ depth S := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
    rw [L_card_eq_sum_alpha S hS]
    have hmem : 0 ∈ Finset.range (depth S) :=
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hqpos)
    have hnonneg : ∀ i ∈ Finset.range (depth S),
        0 ≤ (depth S - i) * alpha S i := fun _ _ => Nat.zero_le _
    have hle := Finset.single_le_sum hnonneg hmem
    have hterm : (depth S - 0) * alpha S 0 = depth S := by
      rw [Nat.sub_zero, alpha_zero hS hqpos, Nat.mul_one]
    rw [hterm] at hle
    exact hle

/-- Eliahou's decomposition `W = W₀ + p_q(|L| - q)` in `ℤ`. -/
theorem W_eq_W0_add_pq (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    W S = W0 S + (pq S : ℤ) * (((L S).card : ℤ) - (depth S : ℤ)) := by
  have he : embDim S = nLeft S + pq S := embeddingDim_eq_Pleft_add_pq hS hne
  have hm : pq S + dq S = mult S := pq_add_dq hS
  have hc : cond S + rho S = depth S * mult S := cond_add_rho hS
  have heZ : (embDim S : ℤ) = (nLeft S : ℤ) + (pq S : ℤ) := by
    rw [he, Nat.cast_add]
  have hmZ : (pq S : ℤ) + (dq S : ℤ) = (mult S : ℤ) := by
    rw [← Nat.cast_add, hm]
  have hcZ : (cond S : ℤ) + (rho S : ℤ) =
      (depth S : ℤ) * (mult S : ℤ) := by
    rw [← Nat.cast_add, hc, Nat.cast_mul]
  have hc_eq : (cond S : ℤ) =
      (depth S : ℤ) * (mult S : ℤ) - (rho S : ℤ) :=
    eq_sub_of_add_eq hcZ
  unfold W W0
  rw [heZ, hc_eq, ← hmZ]
  ring

/-- Definitional unfolding of `W = e |L| - c`. -/
theorem W_eq_definitional (S : AddSubmonoid ℕ) :
    W S = (embDim S : ℤ) * ((L S).card : ℤ) - (cond S : ℤ) := rfl

/-- Definitional unfolding of `W₀ = n |L| - q d_q + ρ`. -/
theorem W0_eq_definitional (S : AddSubmonoid ℕ) :
    W0 S = (nLeft S : ℤ) * ((L S).card : ℤ)
      - (depth S : ℤ) * (dq S : ℤ) + (rho S : ℤ) := rfl

/-- Alias of `W0_eq_definitional` with the paper's name `n |L| - q d_q + ρ`. -/
theorem W0_eq_nL_sub_qdq_add_rho (S : AddSubmonoid ℕ) :
    W0 S = (nLeft S : ℤ) * ((L S).card : ℤ)
      - (depth S : ℤ) * (dq S : ℤ) + (rho S : ℤ) :=
  W0_eq_definitional S

private lemma depth_top : depth (⊤ : AddSubmonoid ℕ) = 0 := by
  unfold depth cond mult
  rw [AddSubmonoid.numericalConductor_top, AddSubmonoid.numericalMultiplicity_top]

private lemma dq_eq_one_add_sigma_add_alpha_q (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ depth S) :
    dq S = 1 + (∑ i ∈ Finset.Ico 1 (depth S), alpha S i)
      + alpha S (depth S) := by
  have hq1 : 1 ≤ depth S := one_le_of_two_le hq
  have hrange : (∑ i ∈ Finset.range (depth S), alpha S i)
      = 1 + ∑ i ∈ Finset.Ico 1 (depth S), alpha S i := by
    have h := Finset.sum_range_succ' (fun i => alpha S i) (depth S - 1)
    have hqeq : (depth S - 1) + 1 = depth S := Nat.sub_add_cancel hq1
    rw [hqeq] at h
    rw [alpha_zero hS hq1] at h
    have hshift : (∑ k ∈ Finset.range (depth S - 1), alpha S (k + 1))
        = ∑ k ∈ Finset.range (depth S - 1), alpha S (1 + k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.add_comm k 1]
    have hI := Finset.sum_Ico_eq_sum_range (fun i => alpha S i) 1 (depth S)
    rw [hshift, ← hI] at h
    exact h.trans (Nat.add_comm _ 1)
  rw [dq_eq_sum_alpha S hS hq, Finset.sum_range_succ, hrange]

private lemma L_card_eq_depth_add_sigma_add_D (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ depth S) :
    (L S).card = depth S
      + (∑ i ∈ Finset.Ico 1 (depth S), alpha S i)
      + (∑ i ∈ Finset.Ico 1 (depth S - 1),
          (depth S - 1 - i) * alpha S i) := by
  have hq1 : 1 ≤ depth S := one_le_of_two_le hq
  let f : ℕ → ℕ := fun i => (depth S - i) * alpha S i
  have hsplit : (∑ i ∈ Finset.range (depth S), f i)
      = (∑ i ∈ Finset.Ico 1 (depth S), f i) + depth S := by
    have h := Finset.sum_range_succ' f (depth S - 1)
    have hqeq : (depth S - 1) + 1 = depth S := Nat.sub_add_cancel hq1
    rw [hqeq] at h
    have hf0 : f 0 = depth S := by
      dsimp [f]
      rw [alpha_zero hS hq1, Nat.mul_one]
    rw [hf0] at h
    have hshift : (∑ k ∈ Finset.range (depth S - 1), f (k + 1))
        = ∑ k ∈ Finset.range (depth S - 1), f (1 + k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.add_comm k 1]
    have hI := Finset.sum_Ico_eq_sum_range f 1 (depth S)
    rw [hshift, ← hI] at h
    exact h
  have hcoef : (∑ i ∈ Finset.Ico 1 (depth S), f i)
      = (∑ i ∈ Finset.Ico 1 (depth S), alpha S i)
        + (∑ i ∈ Finset.Ico 1 (depth S - 1),
            (depth S - 1 - i) * alpha S i) := by
    have hterm : ∀ i ∈ Finset.Ico 1 (depth S),
        f i = alpha S i + (depth S - 1 - i) * alpha S i := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_lt : i < depth S := (Finset.mem_Ico.mp hi).2
      have hq1 : 1 ≤ depth S := Nat.le_of_lt (Nat.lt_of_le_of_lt hi1 hi_lt)
      have hile : i ≤ depth S - 1 := Nat.le_sub_one_of_lt hi_lt
      have hsum : ((depth S - 1 - i) + 1) + i = depth S := by
        calc
          ((depth S - 1 - i) + 1) + i = (depth S - 1 - i) + (1 + i) :=
            Nat.add_assoc _ _ _
          _ = (depth S - 1 - i) + (i + 1) := by rw [Nat.add_comm 1 i]
          _ = ((depth S - 1 - i) + i) + 1 := (Nat.add_assoc _ _ _).symm
          _ = (depth S - 1) + 1 := by rw [Nat.sub_add_cancel hile]
          _ = depth S := Nat.sub_add_cancel hq1
      have hsub : depth S - i = (depth S - 1 - i) + 1 :=
        (Nat.eq_sub_of_add_eq hsum).symm
      dsimp [f]
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    have hqeq' : (depth S - 1) + 1 = depth S := Nat.sub_add_cancel hq1
    have hlt1 : 1 < depth S := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hq
    have hle : 1 ≤ depth S - 1 := Nat.le_sub_one_of_lt hlt1
    have hstep := Finset.sum_Ico_succ_top (a := 1) (b := depth S - 1) hle
      (fun i => (depth S - 1 - i) * alpha S i)
    rw [hqeq'] at hstep
    rw [hstep]
    have hlast : (depth S - 1 - (depth S - 1)) * alpha S (depth S - 1) = 0 := by
      rw [Nat.sub_self, Nat.zero_mul]
    rw [hlast, Nat.add_zero]
  have hL := L_card_eq_sum_alpha S hS
  change (L S).card = ∑ i ∈ Finset.range (depth S), f i at hL
  rw [hL, hsplit, hcoef]
  rw [Nat.add_comm ((∑ i ∈ Finset.Ico 1 (depth S), alpha S i)
        + (∑ i ∈ Finset.Ico 1 (depth S - 1),
            (depth S - 1 - i) * alpha S i)) (depth S)]
  rw [Nat.add_assoc]

private lemma completion_arith (q m c e n L dq A alphaq D rho : ℤ)
    (hL : L = q + A + D) (hDq : dq = 1 + A + alphaq)
    (hm : m = e - n + dq) (hc : c = q * m - rho) :
    e * L - c = (e - q) * A + e * D + q * (n - 1 - alphaq) + rho := by
  rw [hL, hc, hm, hDq]
  ring

/-- The completion profile identity
`W = (e-q)Σ + eD + q(n-1-α_q) + ρ` for depth `q ≥ 2`, where
`Σ = Σ_{i=1}^{q-1} α_i` and `D = Σ_{i=1}^{q-2} (q-1-i) α_i`. -/
theorem W_eq_completion_profile (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ depth S) :
    W S =
      ((embDim S : ℤ) - (depth S : ℤ)) *
        (((∑ i ∈ Finset.Ico 1 (depth S), alpha S i) : ℕ) : ℤ)
      + (embDim S : ℤ) *
        (((∑ i ∈ Finset.Ico 1 (depth S - 1),
            (depth S - 1 - i) * alpha S i) : ℕ) : ℤ)
      + (depth S : ℤ) * ((nLeft S : ℤ) - 1 - (alpha S (depth S) : ℤ))
      + (rho S : ℤ) := by
  have hne : S ≠ ⊤ := by
    intro htop
    rw [htop] at hq
    rw [depth_top] at hq
    exact Nat.not_succ_le_zero 1 hq
  let A : ℕ := ∑ i ∈ Finset.Ico 1 (depth S), alpha S i
  let D : ℕ := ∑ i ∈ Finset.Ico 1 (depth S - 1),
      (depth S - 1 - i) * alpha S i
  change W S =
      ((embDim S : ℤ) - (depth S : ℤ)) * (A : ℤ)
    + (embDim S : ℤ) * (D : ℤ)
    + (depth S : ℤ) * ((nLeft S : ℤ) - 1 - (alpha S (depth S) : ℤ))
    + (rho S : ℤ)
  have hLnat : (L S).card = depth S + A + D :=
    L_card_eq_depth_add_sigma_add_D hS hq
  have hDqnat : dq S = 1 + A + alpha S (depth S) :=
    dq_eq_one_add_sigma_add_alpha_q hS hq
  have hLint : ((L S).card : ℤ) = (depth S : ℤ) + (A : ℤ) + (D : ℤ) := by
    rw [hLnat]
    rw [Nat.cast_add, Nat.cast_add]
  have hDqint : (dq S : ℤ) = 1 + (A : ℤ) + (alpha S (depth S) : ℤ) := by
    rw [hDqnat]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have hpZ : (pq S : ℤ) + (dq S : ℤ) = (mult S : ℤ) := by
    rw [← Nat.cast_add, pq_add_dq hS]
  have heZ : (embDim S : ℤ) = (nLeft S : ℤ) + (pq S : ℤ) := by
    rw [embeddingDim_eq_Pleft_add_pq hS hne, Nat.cast_add]
  have hm_int : (mult S : ℤ) =
      (embDim S : ℤ) - (nLeft S : ℤ) + (dq S : ℤ) := by
    rw [← hpZ, heZ]
    ring
  have hcZ : (cond S : ℤ) + (rho S : ℤ) =
      (depth S : ℤ) * (mult S : ℤ) := by
    rw [← Nat.cast_add, cond_add_rho hS, Nat.cast_mul]
  have hc_int : (cond S : ℤ) =
      (depth S : ℤ) * (mult S : ℤ) - (rho S : ℤ) :=
    eq_sub_of_add_eq hcZ
  exact completion_arith (depth S : ℤ) (mult S : ℤ) (cond S : ℤ)
    (embDim S : ℤ) (nLeft S : ℤ) ((L S).card : ℤ) (dq S : ℤ)
    (A : ℤ) (alpha S (depth S) : ℤ) (D : ℤ) (rho S : ℤ)
    hLint hDqint hm_int hc_int
