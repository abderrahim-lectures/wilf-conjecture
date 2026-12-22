import NumericalSemigroup.KeyLemmaGeneral
import NumericalSemigroup.Depth5GenStrata

/-!
# General-profile band table: definitions, profile expansion, condensed Macaulay

This file formalizes, for an arbitrary numerical semigroup `S` of depth `q = S.q`
and the full left primitive set `A = Pleft = P ∩ [0,c)`, the general-profile
band table of `results/general-profiles.md` §1:

* `betaQ S j r` = number of Apéry-level elements of exact primitive length `r`
  in level `j` (with `j = q` counting only decomposable elements);
* `hQ S r w = ∑_{j=r}^{min (q) (r+w-1)} betaQ S j r`;
* `bQ S j = ∑_{r=2}^{j} betaQ S j r`;
* `LpQ S = ∑_{j=1}^{q-1} (j-1) p_j`.

It proves the general-profile expansion identity
`W0 - rho = n(n-1)(q-1) - n L_p + ∑_{j=2}^q (n(q-j)-q) b_j`,
and the condensed Macaulay band inequalities
`r h_r^(w) ≤ (h_1^(w) + r - 1) h_{r-1}^(w)`,
with `h_1^(w) = ∑_{j=1}^{min(w,q-1)} p_j - 1`.

Everything is self-contained over the project `NS` API and checked by Lean;
there is no `sorry`, `admit`, or new axiom.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace GeneralBandTable

open Section5 Depth5Bands Depth5Gen

noncomputable section

variable {S : NS}

/-- The general-profile exact-length stratum count `β_{j,r}` over
`A = Pleft`. -/
noncomputable def betaQ (S : NS) (j r : ℕ) : ℕ :=
  gbeta S S.Pleft j r

/-- The band-`w` cumulative exact-`r` count
`h_r^(w) = ∑_{j=r}^{min(q,r+w-1)} β_{j,r}`. -/
noncomputable def hQ (S : NS) (r w : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc r (min S.q (r + w - 1)), betaQ S j r

/-- Total exact-`r ≥ 2` decomposable Apéry count in level `j`. -/
noncomputable def bQ (S : NS) (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 j, betaQ S j r

/-- The profile level-sum `L_p = ∑_{j=1}^{q-1} (j-1) p_j`. -/
noncomputable def LpQ (S : NS) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ)

/-! ## General-depth level partition of `Pleft` -/

/-- For `q ≥ 2`, the multiplicity `m` belongs to `Pleft`. -/
lemma mult_mem_Pleft_gen (S : NS) (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft := by
  have hprim : S.IsPrimitive S.mult := by
    refine ⟨S.mult_mem, S.mult_pos, ?_⟩
    intro y z hy hz hypos hzpos heq
    have hyge := S.mult_le hy hypos
    have hzge := S.mult_le hz hzpos
    omega
  refine (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hprim, ?_⟩
  rw [S.conductor_eq_q_mul_sub_rho]
  have hq' : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  have := S.rho_lt_mult
  omega

/-- Primitive elements in levels `1,...,q-1` lie below the conductor. -/
lemma Plevel_lt_conductor_gen (S : NS) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q - 1) {x : ℕ} (hx : x ∈ S.Plevel j) :
    x < S.conductor := by
  have hlev := ((S.mem_Plevel).1 hx).2.1
  have hup := hlev.2
  have hc := S.conductor_eq_q_mul_sub_rho
  have hstep : j + 1 ≤ S.q := by omega
  have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
    Nat.mul_le_mul_right S.mult hstep
  omega

/-- For `2 ≤ j ≤ q-1`, an Apéry element in level `j` is primitive iff it
belongs to `Plevel j`. -/
lemma Xlevel_inter_Pleft_eq_gen (S : NS) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) :
    S.Xlevel j ∩ S.Pleft = S.Plevel j := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxP⟩
    exact (S.mem_Plevel).2 ⟨Xlevel_mem_S hxX, ((S.mem_Xlevel).1 hxX).2,
      ((S.mem_Pleft).1 hxP).1⟩
  · intro hx
    rcases (S.mem_Plevel).1 hx with ⟨hxS, hlev, hxprimMem⟩
    have hprim := (S.mem_primitives).1 hxprimMem
    apply Finset.mem_inter.mpr
    constructor
    · apply (S.mem_Xlevel).2
      refine ⟨(S.mem_apery).2 ⟨hxS, ?_⟩, hlev⟩
      by_cases hlt : x < S.mult
      · exact Or.inl hlt
      · right
        intro hsub
        have hlow := hlev.1
        have hrho := S.rho_lt_mult
        have hpos : 0 < x - S.mult := by
          have hmul : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj2
          omega
        exact hprim.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hpos
          (by omega : x = S.mult + (x - S.mult))
    · exact (S.mem_Pleft).2 ⟨hxprimMem, Plevel_lt_conductor_gen S (by omega) hjq hx⟩

/-- The left primitive set is the disjoint union of levels `1,...,q-1`. -/
lemma Pleft_eq_biUnion_Plevel_gen (S : NS) (hq : 2 ≤ S.q) :
    S.Pleft = (Finset.Icc 1 (S.q - 1)).biUnion S.Plevel := by
  ext x
  constructor
  · intro hx
    rcases (S.mem_Pleft).1 hx with ⟨hxprimMem, hxltc⟩
    have hxprim := (S.mem_primitives).1 hxprimMem
    have hxS := hxprim.1
    have hxpos := hxprim.2.1
    let j := (x + S.rho) / S.mult
    have hm := S.mult_pos
    have hdiv := Nat.div_add_mod (x + S.rho) S.mult
    have hmod := Nat.mod_lt (x + S.rho) hm
    have hj : j * S.mult + (x + S.rho) % S.mult = x + S.rho := by
      simpa [j, Nat.mul_comm] using hdiv
    have hxceq : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
    have hjlt : j < S.q := by
      rw [Nat.div_lt_iff_lt_mul hm]
      omega
    have hj1 : 1 ≤ j := by
      rw [Nat.le_div_iff_mul_le hm]
      have hmx : S.mult ≤ x := S.mult_le hxS hxpos
      simp only [one_mul]
      omega
    have hin : S.inLevel j x := by
      unfold NS.inLevel
      have := S.rho_lt_mult
      have hstep : (j + 1) * S.mult = j * S.mult + S.mult := by ring
      omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      (S.mem_Plevel).2 ⟨hxS, hin, hxprimMem⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    exact (S.mem_Pleft).2 ⟨(S.mem_Plevel).1 hxj |>.2.2,
      Plevel_lt_conductor_gen S hj'.1 hj'.2 hxj⟩

/-- `|Pleft| = ∑_{j=1}^{q-1} p_j`. -/
lemma Pleft_card_eq_sum_p_gen (S : NS) (hq : 2 ≤ S.q) :
    S.Pleft.card = ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j := by
  classical
  rw [Pleft_eq_biUnion_Plevel_gen S hq]
  rw [Finset.card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact Finset.disjoint_left.mpr (fun x hxi hxj =>
      hij (inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1))

/-- The first-level stratum over `Pleft` is `X_1`. -/
lemma gStratum_one_eq_X1 (S : NS) (hq : 2 ≤ S.q) :
    gStratum S S.Pleft 1 1 = S.Xlevel 1 := by
  ext x
  rw [mem_gStratum]
  constructor
  · rintro ⟨hx, hxA, -⟩
    rw [mem_sumExact_one] at hxA
    have hxa : x ∈ Depth5Bands.aperyLevel S 1 := hx
    rw [show Depth5Bands.aperyLevel S 1 = S.Xlevel 1 by
      unfold Depth5Bands.aperyLevel
      rw [ite_eq_right (by omega)]] at hxa
    exact hxa
  · intro hxX
    refine ⟨?_, mem_sumExact_one.mpr (Xlevel_one_subset_Pleft (S := S) hq hxX), Or.inr ?_⟩
    · rw [show Depth5Bands.aperyLevel S 1 = S.Xlevel 1 by
        unfold Depth5Bands.aperyLevel
        rw [ite_eq_right (by omega)]]
      exact hxX
    · intro h0
      have hx0 : x = 0 := mem_sumLe_zero.mp h0
      subst hx0
      exact (Xlevel_pos (by norm_num : 1 ≤ 1) hxX).ne' rfl

/-- At arbitrary depth `q ≥ 2`, `β_{1,1} = p_1 - 1`. -/
lemma betaQ_one_one (S : NS) (hq : 2 ≤ S.q) :
    betaQ S 1 1 = S.p 1 - 1 := by
  unfold betaQ gbeta
  rw [gStratum_one_eq_X1 S hq]
  have hP := Plevel_one_eq (S := S) hq
  have hcard : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [hP, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  omega

/-- At arbitrary depth, `β_{j,1} = p_j` for `2 ≤ j ≤ q-1`. -/
lemma betaQ_one_level (S : NS) {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) :
    betaQ S j 1 = S.p j := by
  unfold betaQ gbeta
  have hg : gStratum S S.Pleft j 1 = (Depth5Bands.aperyLevel S j).filter (fun x => x ∈ S.Pleft) := by
    ext x
    rw [mem_gStratum]
    constructor
    · rintro ⟨hx, hxA, -⟩
      exact Finset.mem_filter.mpr ⟨hx, by rwa [mem_sumExact_one] at hxA⟩
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hxP⟩
      refine ⟨hxA, mem_sumExact_one.mpr hxP, Or.inr ?_⟩
      intro h0
      have hz : x = 0 := mem_sumLe_zero.mp h0
      subst hz
      have := Xlevel_pos (by omega : 1 ≤ j)
        (Depth5Bands.aperyLevel_subset_Xlevel S j hxA)
      omega
  rw [hg]
  have hap : Depth5Bands.aperyLevel S j = S.Xlevel j := by
    unfold Depth5Bands.aperyLevel
    rw [ite_eq_right (by omega)]
  rw [hap, Finset.filter_mem_eq_inter, Xlevel_inter_Pleft_eq_gen S hj2 hjq]
  rfl

/-- At arbitrary depth, `β_{q,1} = 0`. -/
lemma betaQ_one_top (S : NS) (_hq : 2 ≤ S.q) :
    betaQ S S.q 1 = 0 := by
  unfold betaQ gbeta
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_gStratum.mp hx) with ⟨hxa, hx1, -⟩
  rw [mem_sumExact_one] at hx1
  have hxq : x ∈ S.XqMinusP := Depth5Bands.mem_aperyLevel_q.mp hxa
  exact (Finset.mem_filter.mp hxq).2 ((S.mem_Pleft).1 hx1).1


/-! ## Exact-length strata and their partition of Apéry levels -/

/-- Every Apéry-level element of a depth-`q` semigroup has a shortest
representation over `Pleft` of length `r ∈ {1,...,j}`. -/
lemma exists_gStratum_of_aperyLevel_gen (S : NS) {j x : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q) (hx : x ∈ Depth5Bands.aperyLevel S j) :
    ∃ r ∈ Finset.Icc 1 j, x ∈ gStratum S S.Pleft j r := by
  classical
  have hxX : x ∈ S.Xlevel j := Depth5Bands.aperyLevel_subset_Xlevel S j hx
  have hxpos : 0 < x := Xlevel_pos hj1 hxX
  have hxS : x ∈ S := Xlevel_mem_S hxX
  by_cases hprim : x ∈ S.primitives
  · have hjne : j ≠ S.q := by
      intro hjeq
      subst j
      have hxq : x ∈ S.XqMinusP := Depth5Bands.mem_aperyLevel_q.mp hx
      exact (Finset.mem_filter.mp hxq).2 hprim
    have hxltc : x < S.conductor := by
      have hup := Xlevel_lt_upper hxX
      have hc := S.conductor_eq_q_mul_sub_rho
      have hstep : j + 1 ≤ S.q := by omega
      have hmul : (j + 1) * S.mult ≤ S.q * S.mult :=
        Nat.mul_le_mul_right S.mult hstep
      omega
    have hxP : x ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hxltc⟩
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩, ?_⟩
    refine (mem_gStratum).mpr ⟨hx, mem_sumExact_one.mpr hxP, Or.inr ?_⟩
    intro h0
    have hz : x = 0 := mem_sumLe_zero.mp h0
    omega
  · obtain ⟨l, hpriml, hsuml⟩ := exists_list_primitives S hxS
    have hlen2 : 2 ≤ l.length := by
      cases l with
      | nil => simp at hsuml; omega
      | cons a t =>
          cases t with
          | nil =>
              simp at hsuml
              subst hsuml
              exact absurd ((S.mem_primitives).2 (hpriml a (by simp))) hprim
          | cons b u => simp
    have hmemPleft : ∀ p ∈ l, p ∈ S.Pleft := by
      intro p hp
      have hpprim : S.IsPrimitive p := hpriml p hp
      have hrest : S.mult ≤ (l.erase p).sum := by
        apply list_sum_ge_mult
        · intro q hq'
          exact (hpriml q (List.mem_of_mem_erase hq')).1
        · intro q hq'
          exact (hpriml q (List.mem_of_mem_erase hq')).2.1
        · intro hnil
          have hlen := length_erase_eq l p hp
          rw [hnil] at hlen
          simp at hlen
          omega
      have hsum_eq := sum_eq_add_sum_erase l p hp
      have hpx : p + S.mult ≤ x := by
        rw [← hsuml, hsum_eq]
        exact Nat.add_le_add_left hrest p
      have hpc : p < S.conductor := by
        have := Xlevel_lt_conductor_add_mult hxX
        omega
      exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hpprim, hpc⟩
    have hxexact : x ∈ sumExact S.Pleft l.length := by
      rw [← hsuml]
      exact list_sum_mem_sumExact hmemPleft
    have hlenle : l.length ≤ j := by
      have hge : l.length * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hxexact
      have hup := Xlevel_lt_upper hxX
      by_contra hgt
      have hstep : j + 1 ≤ l.length := by omega
      have hmul : (j + 1) * S.mult ≤ l.length * S.mult :=
        Nat.mul_le_mul_right S.mult hstep
      have := S.rho_lt_mult
      omega
    let P : ℕ → Prop := fun r => x ∈ sumExact S.Pleft r
    have hP : ∃ r, P r := ⟨l.length, hxexact⟩
    let r := Nat.find hP
    have hrmem : x ∈ sumExact S.Pleft r := Nat.find_spec hP
    have hrle : r ≤ l.length := Nat.find_min' hP hxexact
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mem_sumExact_zero] at hrmem
      omega
    have hshort : x ∉ sumLe S.Pleft (r - 1) := by
      intro hs
      rw [mem_sumLe] at hs
      rcases hs with ⟨u, hu, hxu⟩
      exact Nat.find_min hP (by omega) hxu
    exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, mem_gStratum.mpr ⟨hx, hrmem, Or.inr hshort⟩⟩

/-- The Apéry level is the disjoint union of its exact-length strata. -/
theorem card_aperyLevel_eq_sum_betaQ_gen (S : NS) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q) :
    (Depth5Bands.aperyLevel S j).card =
      ∑ r ∈ Finset.Icc 1 j, betaQ S j r := by
  classical
  have hunion : Depth5Bands.aperyLevel S j =
      (Finset.Icc 1 j).biUnion (fun r => gStratum S S.Pleft j r) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hxr⟩ := exists_gStratum_of_aperyLevel_gen S hj1 hjq hx
      exact Finset.mem_biUnion.mpr ⟨r, hr, hxr⟩
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨r, -, hxr⟩
      exact gStratum_subset_aperyLevel hxr
  rw [hunion, Finset.card_biUnion]
  · rfl
  · intro r hr t ht hrt
    rcases lt_or_gt_of_ne hrt with hlt | hlt
    · exact gStratum_disjoint_r hlt
    · exact (gStratum_disjoint_r hlt).symm

/-- `α_j = ∑_{r=1}^{j} β_{j,r}` for every `1 ≤ j ≤ q`. -/
theorem alpha_eq_sum_betaQ_gen (S : NS) (_hq : 2 ≤ S.q) {j : ℕ}
    (hj1 : 1 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = ∑ r ∈ Finset.Icc 1 j, betaQ S j r := by
  by_cases hjeq : j = S.q
  · subst j
    have hcard : S.alpha S.q = (Depth5Bands.aperyLevel S S.q).card := by
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl]
    rw [hcard]
    exact card_aperyLevel_eq_sum_betaQ_gen S (by omega) le_rfl
  · have hjlt : j < S.q := by omega
    have hcard : S.alpha j = (Depth5Bands.aperyLevel S j).card := by
      unfold NS.alpha Depth5Bands.aperyLevel
      rw [ite_eq_left hjlt, ite_eq_right hjeq]
    rw [hcard]
    exact card_aperyLevel_eq_sum_betaQ_gen S hj1 hjq



/-! ## Relations between `alpha`, profile and `betaQ` -/

/-- `α_1 = p_1 - 1`. -/
lemma alpha_one_eq_p (S : NS) (hq : 2 ≤ S.q) :
    S.alpha 1 = S.p 1 - 1 := by
  have h := alpha_eq_sum_betaQ_gen S hq (j := 1) le_rfl (by omega)
  have hI : Finset.Icc 1 1 = {1} := by decide
  rw [hI, Finset.sum_singleton] at h
  rw [h, betaQ_one_one S hq]

/-- For `2 ≤ j ≤ q-1`, `α_j = p_j + b_j`. -/
lemma alpha_eq_p_add_bQ (S : NS) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q - 1) :
    S.alpha j = S.p j + bQ S j := by
  have hq2 : 2 ≤ S.q := by omega
  have h := alpha_eq_sum_betaQ_gen S hq2 (j := j) (by omega) (by omega)
  have hsplit : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 j := by simp
  rw [hsplit, Finset.sum_insert h1not, betaQ_one_level S hj2 hjq] at h
  rw [h]
  rfl

/-- `α_q = b_q`. -/
lemma alpha_top_eq_bQ (S : NS) (hq : 2 ≤ S.q) :
    S.alpha S.q = bQ S S.q := by
  have h := alpha_eq_sum_betaQ_gen S hq (j := S.q) (by omega) le_rfl
  have hsplit : Finset.Icc 1 S.q = insert 1 (Finset.Icc 2 S.q) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 S.q := by simp
  rw [hsplit, Finset.sum_insert h1not, betaQ_one_top S hq] at h
  simpa [bQ] using h

/-- General-profile expansion of `W0 - rho` in the Apéry counts `α_i`
(without any concentration assumption). -/
lemma W0_sub_rho_eq_sum_alpha_gen (S : NS) (hq : 2 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ)))
        - (S.q : ℤ) * (S.alpha S.q : ℤ) := by
  have hL := N2Assembly.L_card_eq_sum_alpha S hq
  have hdq := N2Assembly.dq_eq_sum_alpha S hq
  have hW : S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.q : ℤ) * (S.dq : ℤ) := by
    unfold NS.W0
    ring
  have hLZ : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q, ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hL]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_sub hiq]
  have hdqZ : (S.dq : ℤ) =
      (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) + (S.alpha S.q : ℤ) := by
    rw [hdq, Finset.sum_range_succ]
    push_cast
    ring
  rw [hW, hLZ, hdqZ]
  set Q : ℤ := (S.q : ℤ)
  set N : ℤ := (S.Pleft.card : ℤ)
  set a : ℕ → ℤ := fun i => (S.alpha i : ℤ)
  have hcalc : N * (∑ i ∈ Finset.range S.q, (Q - (i : ℤ)) * a i)
        - Q * ((∑ i ∈ Finset.range S.q, a i) + a S.q) =
      (∑ i ∈ Finset.range S.q, (N * (Q - (i : ℤ)) - Q) * a i) - Q * a S.q := by
    have hNsum : N * (∑ i ∈ Finset.range S.q, (Q - (i : ℤ)) * a i) =
        ∑ i ∈ Finset.range S.q, N * ((Q - (i : ℤ)) * a i) := by
      rw [Finset.mul_sum]
    have hQsum : Q * ((∑ i ∈ Finset.range S.q, a i) + a S.q) =
        (∑ i ∈ Finset.range S.q, Q * a i) + Q * a S.q := by
      rw [mul_add, Finset.mul_sum]
    have hcomb : (∑ i ∈ Finset.range S.q, N * ((Q - (i : ℤ)) * a i))
        - (∑ i ∈ Finset.range S.q, Q * a i) =
        ∑ i ∈ Finset.range S.q, (N * (Q - (i : ℤ)) - Q) * a i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    calc N * (∑ i ∈ Finset.range S.q, (Q - (i : ℤ)) * a i)
          - Q * ((∑ i ∈ Finset.range S.q, a i) + a S.q)
        = (∑ i ∈ Finset.range S.q, N * ((Q - (i : ℤ)) * a i))
            - ((∑ i ∈ Finset.range S.q, Q * a i) + Q * a S.q) := by
          rw [hNsum, hQsum]
      _ = ((∑ i ∈ Finset.range S.q, N * ((Q - (i : ℤ)) * a i))
            - (∑ i ∈ Finset.range S.q, Q * a i)) - Q * a S.q := by ring
      _ = (∑ i ∈ Finset.range S.q, (N * (Q - (i : ℤ)) - Q) * a i)
            - Q * a S.q := by rw [hcomb]
  simpa [Q, N, a] using hcalc

/-- Pure integer arithmetic behind the symbolic profile expansion. -/
private lemma profile_expansion_arith (q n : ℕ) (hq : 2 ≤ q)
    (a p b : ℕ → ℤ)
    (ha0 : a 0 = 1)
    (ha1 : a 1 = p 1 - 1)
    (haj : ∀ j ∈ Finset.Icc 2 (q - 1), a j = p j + b j)
    (haq : a q = b q)
    (hp_sum : p 1 + (∑ j ∈ Finset.Icc 2 (q - 1), p j) = (n : ℤ)) :
    (∑ i ∈ Finset.range q,
        (((n : ℤ) * ((q : ℤ) - (i : ℤ)) - (q : ℤ)) * a i))
      - (q : ℤ) * a q =
    (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1)
      - (n : ℤ) * (∑ j ∈ Finset.Icc 1 (q - 1), ((j : ℤ) - 1) * p j)
      + ∑ j ∈ Finset.Icc 2 q,
          (((n : ℤ) * ((q : ℤ) - (j : ℤ)) - (q : ℤ)) * b j) := by
  let c : ℕ → ℤ := fun i => (n : ℤ) * ((q : ℤ) - (i : ℤ)) - (q : ℤ)
  let I : Finset ℕ := Finset.Icc 2 (q - 1)
  have hsplit_range : Finset.range q = Finset.range 2 ∪ I := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, I]
    omega
  have hdisj_range : Disjoint (Finset.range 2) I := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_range, Finset.mem_Icc, I] at hi hj
    omega
  have hsum2 : (∑ i ∈ Finset.range 2, c i * a i) = c 0 * a 0 + c 1 * a 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  have hsum_range : (∑ i ∈ Finset.range q, c i * a i) =
      c 0 * a 0 + c 1 * a 1 + ∑ j ∈ I, c j * a j := by
    rw [hsplit_range, Finset.sum_union hdisj_range, hsum2]
  have hsum_I : (∑ j ∈ I, c j * a j) =
      (∑ j ∈ I, c j * p j) + (∑ j ∈ I, c j * b j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [haj j hj, mul_add]
  have hc0 : c 0 = (n : ℤ) * (q : ℤ) - (q : ℤ) := by simp [c]
  have hc1 : c 1 = (n : ℤ) * ((q : ℤ) - 1) - (q : ℤ) := by
    simp [c]
  have hcq : c q = -(q : ℤ) := by
    dsimp [c]
    simp
  have hIcc2q : Finset.Icc 2 q = I ∪ {q} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, I]
    omega
  have hdisj_q : Disjoint I ({q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Icc, Finset.mem_singleton, I] at hi hj
    omega
  have hsum_bq : (∑ j ∈ Finset.Icc 2 q, c j * b j) =
      (∑ j ∈ I, c j * b j) + c q * b q := by
    rw [hIcc2q, Finset.sum_union hdisj_q, Finset.sum_singleton]
  have hIcc1 : Finset.Icc 1 (q - 1) = insert 1 I := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, I]
    omega
  have h1notI : (1 : ℕ) ∉ I := by simp [I]
  have hsum_Lp : (∑ j ∈ Finset.Icc 1 (q - 1), ((j : ℤ) - 1) * p j) =
      ∑ j ∈ I, ((j : ℤ) - 1) * p j := by
    rw [hIcc1, Finset.sum_insert h1notI]
    simp
  have hpull : (∑ j ∈ I, c j * p j) =
      ((n : ℤ) * ((q : ℤ) - 1) - (q : ℤ)) * (∑ j ∈ I, p j)
        - (n : ℤ) * (∑ j ∈ I, ((j : ℤ) - 1) * p j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjq : (j : ℤ) ≤ (q : ℤ) := by
      have := (Finset.mem_Icc.mp hj).2
      omega
    dsimp [c]
    ring
  have hmain : c 0 * a 0 + c 1 * a 1 + ∑ j ∈ I, c j * a j
      - (q : ℤ) * a q =
      ((n : ℤ) * (q : ℤ) - (q : ℤ))
        + ((n : ℤ) * ((q : ℤ) - 1) - (q : ℤ)) * (p 1 - 1)
        + ((∑ j ∈ I, c j * p j) + (∑ j ∈ I, c j * b j))
        - (q : ℤ) * b q := by
    rw [ha0, ha1, haq, hsum_I]
    dsimp [c] at hc0 hc1 ⊢
    ring
  calc
    (∑ i ∈ Finset.range q, c i * a i) - (q : ℤ) * a q
        = c 0 * a 0 + c 1 * a 1 + ∑ j ∈ I, c j * a j
            - (q : ℤ) * a q := by rw [hsum_range]
    _ = ((n : ℤ) * (q : ℤ) - (q : ℤ))
          + ((n : ℤ) * ((q : ℤ) - 1) - (q : ℤ)) * (p 1 - 1)
          + ((∑ j ∈ I, c j * p j) + (∑ j ∈ I, c j * b j))
          - (q : ℤ) * b q := hmain
    _ = ((n : ℤ) * (q : ℤ) - (q : ℤ))
          + ((n : ℤ) * ((q : ℤ) - 1) - (q : ℤ)) * (p 1 - 1)
          + (((n : ℤ) * ((q : ℤ) - 1) - (q : ℤ)) * (∑ j ∈ I, p j)
              - (n : ℤ) * (∑ j ∈ I, ((j : ℤ) - 1) * p j))
          + (∑ j ∈ I, c j * b j) - (q : ℤ) * b q := by
        rw [hpull]
        ring
    _ = (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1)
          - (n : ℤ) * (∑ j ∈ I, ((j : ℤ) - 1) * p j)
          + ((∑ j ∈ I, c j * b j) + c q * b q) := by
        have hp_eq : (∑ j ∈ I, p j) = (n : ℤ) - p 1 := by linarith [hp_sum]
        rw [hp_eq, hcq]
        ring
    _ = (n : ℤ) * ((n : ℤ) - 1) * ((q : ℤ) - 1)
          - (n : ℤ) * (∑ j ∈ Finset.Icc 1 (q - 1), ((j : ℤ) - 1) * p j)
          + ∑ j ∈ Finset.Icc 2 q,
              (((n : ℤ) * ((q : ℤ) - (j : ℤ)) - (q : ℤ)) * b j) := by
        rw [hsum_bq, hsum_Lp]



/-- Positivity of the first profile entry: `1 ≤ p_1`. -/
lemma p_one_pos (S : NS) (hq : 2 ≤ S.q) : 1 ≤ S.p 1 := by
  have hcard : S.p 1 = (S.Xlevel 1).card + 1 := by
    unfold NS.p
    rw [Plevel_one_eq (S := S) hq, Finset.card_insert_of_notMem (mult_not_mem_Xlevel_one S)]
  omega

/-- **General-profile expansion identity**:
`W0 - rho = n(n-1)(q-1) - n L_p + ∑_{j=2}^q (n(q-j)-q) b_j`. -/
theorem W0_sub_rho_eq_beta_expansion (S : NS) (hq : 2 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
        - (S.Pleft.card : ℤ) * LpQ S
        + ∑ j ∈ Finset.Icc 2 S.q,
            (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
              (bQ S j : ℤ)) := by
  have halpha := W0_sub_rho_eq_sum_alpha_gen S hq
  let a : ℕ → ℤ := fun i => (S.alpha i : ℤ)
  let p : ℕ → ℤ := fun j => (S.p j : ℤ)
  let b : ℕ → ℤ := fun j => (bQ S j : ℤ)
  have hq1 : 1 ≤ S.q := by omega
  have ha0 : a 0 = 1 := by
    dsimp [a]
    exact_mod_cast N2Assembly.alpha_zero_NS S hq1
  have ha1 : a 1 = p 1 - 1 := by
    dsimp [a, p]
    have h := alpha_one_eq_p S hq
    have hp := p_one_pos S hq
    rw [h, Nat.cast_sub hp]
    norm_num
  have haj : ∀ j ∈ Finset.Icc 2 (S.q - 1), a j = p j + b j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    dsimp [a, p, b]
    have h := alpha_eq_p_add_bQ (S := S) hj'.1 hj'.2
    rw [h]
    push_cast
    ring
  have haq : a S.q = b S.q := by
    dsimp [a, b]
    exact_mod_cast alpha_top_eq_bQ S hq
  have hp_sum : p 1 + (∑ j ∈ Finset.Icc 2 (S.q - 1), p j) =
      (S.Pleft.card : ℤ) := by
    have hcard := Pleft_card_eq_sum_p_gen S hq
    have hsplit : Finset.Icc 1 (S.q - 1) =
        insert 1 (Finset.Icc 2 (S.q - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
    have hsum : (∑ j ∈ Finset.Icc 1 (S.q - 1), (S.p j : ℤ)) =
        (S.p 1 : ℤ) + ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.p j : ℤ) := by
      rw [hsplit, Finset.sum_insert h1not]
    calc p 1 + (∑ j ∈ Finset.Icc 2 (S.q - 1), p j)
        = ∑ j ∈ Finset.Icc 1 (S.q - 1), (S.p j : ℤ) := by
          dsimp [p]; rw [hsum]
      _ = (S.Pleft.card : ℤ) := by
          rw [hcard]; push_cast; rfl
  have harith := profile_expansion_arith S.q S.Pleft.card hq a p b ha0 ha1 haj haq hp_sum
  -- unfold `a,b,p` and rewrite `LpQ`
  dsimp [a, b, p] at harith
  rw [halpha]
  rw [show LpQ S =
      ∑ j ∈ Finset.Icc 1 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ) from rfl]
  exact harith



/-! ## Identification with band survivor sets and condensed Macaulay -/

/-- The general-profile band survivor set over `Pleft` is the disjoint union of
its exact-length strata `β_{j,r}` in levels `r ≤ j ≤ min(q,r+w-1)`. -/
theorem bandSurv_eq_biUnion_gStratum_gen (S : NS) (_hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) (_hrq : r ≤ S.q) :
    bandSurv S S.Pleft w r =
      (Finset.Icc r (min S.q (r + w - 1))).biUnion
        (fun j => gStratum S S.Pleft j r) := by
  classical
  ext x
  constructor
  · intro hx
    have hexact := bandSurv_exact (S := S) (A := S.Pleft) hr hx
    have hap := bandSurv_apery (S := S) (A := S.Pleft) (Pleft_subset_S S)
      (Pleft_ge_mult S) hw hr hx
    rcases hap with ⟨hxApery, hxcut⟩
    obtain ⟨j, hjq, hlevel⟩ := Depth5Bands.exists_level_of_apery (S := S) hxApery
    have hxge : r * S.mult ≤ x := sumExact_ge (Pleft_ge_mult S) hexact
    have hjge : r ≤ j := by
      by_contra hlt
      have hstep : j + 1 ≤ r := by omega
      have hmul : (j + 1) * S.mult ≤ r * S.mult := Nat.mul_le_mul_right _ hstep
      have hup := hlevel.2
      omega
    have hjle : j ≤ r + w - 1 := by
      by_contra hlt
      have hstep : r + w ≤ j := by omega
      have hmul : (r + w) * S.mult ≤ j * S.mult := Nat.mul_le_mul_right _ hstep
      have hlow := hlevel.1
      have := S.rho_lt_mult
      omega
    have hxX : x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hxApery, hlevel⟩
    have hxa : x ∈ Depth5Bands.aperyLevel S j := by
      by_cases hjqeq : j = S.q
      · subst j
        rw [Depth5Bands.mem_aperyLevel_q]
        apply Finset.mem_filter.mpr
        refine ⟨hxX, ?_⟩
        intro hprim
        have hr2 : 2 ≤ r := by
          by_contra hlt
          have hr1' : r = 1 := by omega
          rw [hr1', mem_sumExact_one] at hexact
          have hxltc := (S.mem_Pleft).1 hexact |>.2
          have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
          have hlow := hlevel.1
          omega
        exact Depth5Bands.not_isPrimitive_of_sumExact
          (fun a ha => by
            have := Pleft_ge_mult S a ha
            have := S.mult_pos
            omega)
          (Pleft_subset_S S) hr2 hexact ((S.mem_primitives).1 hprim)
      · have hne : j ≠ S.q := hjqeq
        unfold Depth5Bands.aperyLevel
        rw [ite_eq_right hne]
        exact hxX
    have hnotshort : x ∉ sumLe S.Pleft (r - 1) := by
      intro hs
      exact (mem_bandSurv.mp hx).2 (Or.inl ⟨hr, hs⟩)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hjge, le_min hjq hjle⟩,
      mem_gStratum.mpr ⟨hxa, hexact, Or.inr hnotshort⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hj' := Finset.mem_Icc.mp hj
    rcases (mem_gStratum.mp hxj) with ⟨hxa, hexact, hr0 | hshort⟩
    · omega
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap := Xlevel_isApery hxX
    have hlevel := ((S.mem_Xlevel).1 hxX).2
    have hxge : S.mult ≤ x := Xlevel_ge_mult (by omega) hxX
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hsub
      rcases hap.2 with hlt | hnot
      · omega
      · exact hnot hsub.2
    have hcut : x < (r + w) * S.mult - S.rho := by
      have hup := hlevel.2
      have hjle : j ≤ r + w - 1 := (hj'.2.trans (min_le_right _ _))
      have hstep : j + 1 ≤ r + w := by omega
      have hmul : (j + 1) * S.mult ≤ (r + w) * S.mult :=
        Nat.mul_le_mul_right _ hstep
      omega
    refine mem_bandSurv.mpr ⟨sumExact_subset_sumLe hexact, ?_⟩
    intro hb
    rcases hb with ⟨h1, hs⟩ | ⟨hmle, hmsub⟩ | ⟨h1, h1ex, h1cut⟩
    · exact hshort hs
    · exact hnotap ⟨hmle, hmsub⟩
    · rw [band_cut_eq S.mult S.rho w r S.rho_lt_mult hw] at h1cut
      exact not_le_of_gt hcut h1cut

/-- Cardinality form: `|bandSurv S Pleft w r| = h_r^(w)`. -/
theorem card_bandSurv_eq_hQ_gen (S : NS) (hq : 2 ≤ S.q) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) (hrq : r ≤ S.q) :
    (bandSurv S S.Pleft w r).card = hQ S r w := by
  classical
  rw [bandSurv_eq_biUnion_gStratum_gen S hq hr hw hrq]
  unfold hQ betaQ
  rw [Finset.card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact gStratum_disjoint_level hij

/-- Degree-one band count in profile terms:
`|bandSurv S Pleft w 1| = ∑_{j=1}^{min(w,q-1)} p_j - 1`. -/
theorem bandSurv_one_card_eq_sum_p (S : NS) (hq : 2 ≤ S.q) {w : ℕ} (hw : 1 ≤ w) :
    (bandSurv S S.Pleft w 1).card =
      (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) - 1 := by
  have hcard := card_bandSurv_eq_hQ_gen S hq (w := w) (r := 1) le_rfl hw (by omega)
  rw [hcard]
  unfold hQ
  have hmin1 : 1 + w - 1 = w := by omega
  rw [hmin1]
  by_cases hwq : w ≤ S.q - 1
  · have hminq : min S.q w = w := min_eq_right (by omega)
    have hminw : min w (S.q - 1) = w := min_eq_left hwq
    rw [hminq, hminw]
    have hsplit : Finset.Icc 1 w = insert 1 (Finset.Icc 2 w) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 w := by simp
    have hsum_rest : (∑ j ∈ Finset.Icc 2 w, betaQ S j 1) =
        ∑ j ∈ Finset.Icc 2 w, S.p j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact betaQ_one_level S hj'.1 (by omega)
    have hsum_beta : (∑ j ∈ Finset.Icc 1 w, betaQ S j 1) =
        S.p 1 - 1 + ∑ j ∈ Finset.Icc 2 w, S.p j := by
      rw [hsplit, Finset.sum_insert h1not, betaQ_one_one S hq, hsum_rest]
    rw [hsum_beta]
    have hsplit_p : (∑ j ∈ Finset.Icc 1 w, S.p j) =
        S.p 1 + ∑ j ∈ Finset.Icc 2 w, S.p j := by
      rw [hsplit, Finset.sum_insert h1not]
    have hp := p_one_pos S hq
    rw [hsplit_p]
    omega
  · have hwge : S.q ≤ w := by omega
    have hminq : min S.q w = S.q := min_eq_left hwge
    have hminw : min w (S.q - 1) = S.q - 1 := min_eq_right (by omega)
    rw [hminq, hminw]
    have hsplitq : Finset.Icc 1 S.q = Finset.Icc 1 (S.q - 1) ∪ {S.q} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisjq : Disjoint (Finset.Icc 1 (S.q - 1)) ({S.q} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro j hj hk
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hk
      omega
    have hsum_q : (∑ j ∈ Finset.Icc 1 S.q, betaQ S j 1) =
        ∑ j ∈ Finset.Icc 1 (S.q - 1), betaQ S j 1 := by
      rw [hsplitq, Finset.sum_union hdisjq, Finset.sum_singleton, betaQ_one_top S hq, add_zero]
    have hsplit : Finset.Icc 1 (S.q - 1) =
        insert 1 (Finset.Icc 2 (S.q - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
    have hsum_rest : (∑ j ∈ Finset.Icc 2 (S.q - 1), betaQ S j 1) =
        ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact betaQ_one_level S hj'.1 hj'.2
    have hsum_beta : (∑ j ∈ Finset.Icc 1 (S.q - 1), betaQ S j 1) =
        S.p 1 - 1 + ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j := by
      rw [hsplit, Finset.sum_insert h1not, betaQ_one_one S hq, hsum_rest]
    rw [hsum_q, hsum_beta]
    have hsplit_p : (∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j) =
        S.p 1 + ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j := by
      rw [hsplit, Finset.sum_insert h1not]
    have hp := p_one_pos S hq
    rw [hsplit_p]
    omega

/-- **Condensed Macaulay band inequality** for general profiles:
`r h_r^(w) ≤ (h_1^(w) + r - 1) h_{r-1}^(w)` for `1 ≤ w`, `2 ≤ r ≤ q`. -/
theorem condensed_band_inequality (S : NS) (hq : 2 ≤ S.q) {w r : ℕ}
    (hw : 1 ≤ w) (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    r * hQ S r w ≤
      (((∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) - 1) + r - 1) *
        hQ S (r - 1) w := by
  have hMac := Depth5Gen.bandMacaulay_gen (S := S) (A := S.Pleft)
    (Pleft_subset_S S) (Pleft_ge_mult S) hw (d := r) (by omega)
  have h1 : (bandSurv S S.Pleft w r).card = hQ S r w :=
    card_bandSurv_eq_hQ_gen S hq (by omega) hw hrq
  have h0 : (bandSurv S S.Pleft w (r - 1)).card = hQ S (r - 1) w :=
    card_bandSurv_eq_hQ_gen S hq (by omega) hw (by omega)
  have hone : (bandSurv S S.Pleft w 1).card =
      (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) - 1 :=
    bandSurv_one_card_eq_sum_p S hq hw
  rw [h1, h0, hone] at hMac
  exact hMac



/-- Band-count sumset cap: `h_r^(w) ≤ C(n + r - 2, r)`. -/
theorem hQ_le_choose (S : NS) (hq : 2 ≤ S.q) {w r : ℕ}
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hrq : r ≤ S.q) :
    hQ S r w ≤ (S.Pleft.card + r - 2).choose r := by
  rw [← card_bandSurv_eq_hQ_gen S hq hr hw hrq]
  have hsub : bandSurv S S.Pleft w r ⊆ sumExact (S.Pleft.erase S.mult) r := by
    intro x hx
    have hexact := bandSurv_exact (S := S) (A := S.Pleft) hr hx
    have hap := bandSurv_apery (S := S) (A := S.Pleft) (Pleft_subset_S S)
      (Pleft_ge_mult S) hw hr hx
    refine sumExact_erase_mult (Pleft_subset_S S) hexact ?_
    intro hbad
    have hap' := (S.mem_apery).1 hap.1
    rcases hap'.2 with hlt | hnot
    · omega
    · exact hnot hbad.2
  have hcardle := (Finset.card_le_card hsub).trans
    (Depth5Bands.card_sumExact_le (S.Pleft.erase S.mult) r)
  have hm := mult_mem_Pleft_gen S hq
  have herase : (S.Pleft.erase S.mult).card = S.Pleft.card - 1 :=
    Finset.card_erase_of_mem hm
  rw [herase] at hcardle
  have hnpos : 1 ≤ S.Pleft.card := Finset.card_pos.mpr ⟨S.mult, hm⟩
  have hidx : S.Pleft.card - 1 + r - 1 = S.Pleft.card + r - 2 := by omega
  simpa [hidx] using hcardle

/-- Band counts are nondecreasing in the width parameter `w`. -/
theorem hQ_mono_w (S : NS) {r w w' : ℕ} (hww : w ≤ w') :
    hQ S r w ≤ hQ S r w' := by
  unfold hQ
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_min le_rfl (by omega))⟩
  · intro j hj hnot
    exact Nat.zero_le _

/-- `h_1^(w) ≤ n - 1` for every `w ≥ 1`. -/
theorem h_one_le_Pleft_card (S : NS) (hq : 2 ≤ S.q) {w : ℕ} (_hw : 1 ≤ w) :
    (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) - 1 ≤ S.Pleft.card - 1 := by
  have hsub : Finset.Icc 1 (min w (S.q - 1)) ⊆ Finset.Icc 1 (S.q - 1) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_right _ _)⟩
  have hsumle : (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) ≤
      ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro j hj hnot; exact Nat.zero_le _)
  rw [Pleft_card_eq_sum_p_gen S hq]
  exact Nat.sub_le_sub_right hsumle 1



/-- Normalized degree monotonicity immediately below the condensed inequality:
`h_r^(w) / C(n+r-2,r) ≤ h_{r-1}^(w) / C(n+r-3,r-1)`, in cross-multiplied
integer form. -/
theorem normalized_degree_mono (S : NS) (hq : 2 ≤ S.q) {w r : ℕ}
    (hw : 1 ≤ w) (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    hQ S r w * (S.Pleft.card + (r - 1) - 2).choose (r - 1) ≤
      hQ S (r - 1) w * (S.Pleft.card + r - 2).choose r := by
  set n := S.Pleft.card
  set Br : ℕ := (n + r - 2).choose r
  set Br1 : ℕ := (n + r - 3).choose (r - 1)
  have hcond := condensed_band_inequality S hq hw hr2 hrq
  have h1le := h_one_le_Pleft_card S hq hw
  have hm := mult_mem_Pleft_gen S hq
  have hn1 : 1 ≤ n := Finset.card_pos.mpr ⟨S.mult, hm⟩
  have hcoeff : (∑ j ∈ Finset.Icc 1 (min w (S.q - 1)), S.p j) - 1 + r - 1 ≤
      n + r - 2 := by omega
  have hineq : r * hQ S r w ≤ (n + r - 2) * hQ S (r - 1) w :=
    (hcond.trans (Nat.mul_le_mul_right (hQ S (r - 1) w) hcoeff))
  have hchoose : (n + r - 2) * Br1 = Br * r := by
    have h := Nat.add_one_mul_choose_eq (n + r - 3) (r - 1)
    have h1 : n + r - 3 + 1 = n + r - 2 := by omega
    have h2 : r - 1 + 1 = r := by omega
    rw [h1, h2] at h
    simpa [Br, Br1] using h
  have hmul := Nat.mul_le_mul_right Br1 hineq
  have hfin : r * (hQ S r w * Br1) ≤ r * (hQ S (r - 1) w * Br) := by
    calc r * (hQ S r w * Br1)
        = (r * hQ S r w) * Br1 := by ring
      _ ≤ ((n + r - 2) * hQ S (r - 1) w) * Br1 := hmul
      _ = hQ S (r - 1) w * ((n + r - 2) * Br1) := by ring
      _ = hQ S (r - 1) w * (Br * r) := by rw [hchoose]
      _ = r * (hQ S (r - 1) w * Br) := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hfin (by omega : 0 < r)
  have harg : n + (r - 1) - 2 = n + r - 3 := by omega
  simpa [Br, Br1, harg] using hcancel




/-- The exact-length strata are unchanged when `m` is removed from `Pleft`:
for Apéry elements no representation can use `m` as a summand. Thus `β_{j,r}`
counts sums of exactly `r` elements of `B = Pleft \ {m}` with no shorter
representation, exactly as in the paper. -/
theorem gStratum_eq_erase_mult (S : NS) (j r : ℕ) :
    gStratum S S.Pleft j r = gStratum S (S.Pleft.erase S.mult) j r := by
  classical
  have hsub : S.Pleft.erase S.mult ⊆ S.Pleft :=
    fun a ha => Finset.mem_of_mem_erase ha
  ext x
  constructor
  · intro hx
    rcases mem_gStratum.mp hx with ⟨hxa, hxexact, hshort⟩
    have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
    have hap := Xlevel_isApery hxX
    have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
      intro hbad
      rcases hap.2 with hlt | hnot
      · omega
      · exact hnot hbad.2
    have hxer := sumExact_erase_mult (Pleft_subset_S S) hxexact hnotap
    refine mem_gStratum.mpr ⟨hxa, hxer, ?_⟩
    rcases hshort with hr0 | hs
    · exact Or.inl hr0
    · right
      intro hle_er
      apply hs
      rw [mem_sumLe] at hle_er ⊢
      rcases hle_er with ⟨s, hsle, hxs⟩
      exact ⟨s, hsle, sumExact_mono_subset hsub hxs⟩
  · intro hx
    rcases mem_gStratum.mp hx with ⟨hxa, hxer, hshort⟩
    have hxexact := sumExact_mono_subset hsub hxer
    refine mem_gStratum.mpr ⟨hxa, hxexact, ?_⟩
    rcases hshort with hr0 | hs
    · exact Or.inl hr0
    · right
      intro hle
      apply hs
      rw [mem_sumLe] at hle ⊢
      rcases hle with ⟨s, hsle, hxs⟩
      have hxX := Depth5Bands.aperyLevel_subset_Xlevel S j hxa
      have hap := Xlevel_isApery hxX
      have hnotap : ¬ (S.mult ≤ x ∧ x - S.mult ∈ S) := by
        intro hbad
        rcases hap.2 with hlt | hnot
        · omega
        · exact hnot hbad.2
      exact ⟨s, hsle, sumExact_erase_mult (Pleft_subset_S S) hxs hnotap⟩

/-- Compatibility with the earlier concentrated-profile band count `bandH`:
when `Pleft = firstLevelPrims S`, the general `hQ` is `BandIdentity.bandH`. -/
theorem hQ_eq_bandH_of_concentrated (S : NS) (hq : 2 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) {w r : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w) (hrq : r ≤ S.q) :
    hQ S r w = BandIdentity.bandH S r w := by
  calc hQ S r w = (bandSurv S S.Pleft w r).card :=
        (card_bandSurv_eq_hQ_gen S hq hr hw hrq).symm
    _ = (bandSurv S (firstLevelPrims S) w r).card := by rw [hconc]
    _ = BandIdentity.bandH S r w := KeyLemmaGeneral.card_bandSurv_eq_bandH hq hr hw


end

end GeneralBandTable
end NumericalSemigroup


#print axioms NumericalSemigroup.GeneralBandTable.gStratum_eq_erase_mult
#print axioms NumericalSemigroup.GeneralBandTable.betaQ_one_one
#print axioms NumericalSemigroup.GeneralBandTable.betaQ_one_level
#print axioms NumericalSemigroup.GeneralBandTable.alpha_eq_sum_betaQ_gen
#print axioms NumericalSemigroup.GeneralBandTable.W0_sub_rho_eq_beta_expansion
#print axioms NumericalSemigroup.GeneralBandTable.bandSurv_eq_biUnion_gStratum_gen
#print axioms NumericalSemigroup.GeneralBandTable.card_bandSurv_eq_hQ_gen
#print axioms NumericalSemigroup.GeneralBandTable.bandSurv_one_card_eq_sum_p
#print axioms NumericalSemigroup.GeneralBandTable.condensed_band_inequality
#print axioms NumericalSemigroup.GeneralBandTable.hQ_le_choose
#print axioms NumericalSemigroup.GeneralBandTable.normalized_degree_mono
#print axioms NumericalSemigroup.GeneralBandTable.hQ_eq_bandH_of_concentrated
