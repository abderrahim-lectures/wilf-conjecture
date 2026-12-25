import NumericalSemigroup.Paper29Core
import NumericalSemigroup.Paper29Positioned
import NumericalSemigroup.Paper29Ap
import NumericalSemigroup.Paper29Affine
import NumericalSemigroup.Paper29Families
import NumericalSemigroup.Paper29Windows

/-!
# Paper 29 (`wilf-positioned-semigroups.tex`): canonical statement package

One canonical declaration per paper definition/lemma/theorem/proposition/
corollary, on the project `NumericalSemigroup.NS` base with the `Paper29Core`
names.  It also proves the two small affine windows of `cor:affine-windows`
(iii)-(iv) structurally via `Paper29Windows`, so those become unconditional.
The recalled inputs `rec:lemma38`(2) and `rec:svoray` are retained as explicit
named hypotheses (`NS.Lemma38e23`, `NS.SvorayBound`).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

open Paper29Windows

/-! ## Definitions `def:notation` and `def:source-positioned` -/

theorem def_source_positioned (S : NS) :
    S.IsPositioned ↔ S.IsKPositioned (S.frob + S.mult) := Iff.rfl

theorem def_source_positioned_ap (S : NS) :
    S.IsAlmostPositioned ↔ S.IsKPositioned (S.frob + S.mult + 1) := Iff.rfl

/-! ## Recalled inputs -/

/-- `rec:lemma2`. -/
theorem paper_rec_lemma2 (S : NS) (h : S.IsAlmostPositioned) : S.mult + 1 ∈ S :=
  S.rec_lemma2 h

/-- `rec:lemma34`. -/
theorem paper_rec_lemma34 (S : NS) : S.genus = (S.conductor + S.d) / 2 :=
  S.rec_lemma34

/-- `rec:prop37` (source Proposition 37). -/
theorem rec_prop37 (S : NS) (hap : S.IsAlmostPositioned) (x : ℕ) :
    x ∈ S.secondTypeGaps ↔
      x + (S.mult + 1) ∈ S.Ap (S.mult + 1) ∧
        S.frob - x + (S.mult + 1) ∈ S.Ap (S.mult + 1) := by
  constructor
  · intro hx
    have hx' := (S.mem_secondTypeGaps).1 hx
    have hxF : x ≤ S.frob := S.le_frob hx'.1
    have hFx_gap : S.frob - x ∉ S := hx'.2
    have h1 : S.frob + S.mult + 1 - x ∈ S := hap x hx'.1
    have h2 : S.frob + S.mult + 1 - (S.frob - x) ∈ S := hap (S.frob - x) hFx_gap
    constructor
    · rw [S.mem_Ap]
      refine ⟨?_, Or.inr ?_⟩
      · rw [show x + (S.mult + 1) = S.frob + S.mult + 1 - (S.frob - x) by omega]
        exact h2
      · rw [show x + (S.mult + 1) - (S.mult + 1) = x by omega]
        exact hx'.1
    · rw [S.mem_Ap]
      refine ⟨?_, Or.inr ?_⟩
      · rw [show S.frob - x + (S.mult + 1) = S.frob + S.mult + 1 - x by omega]
        exact h1
      · rw [show S.frob - x + (S.mult + 1) - (S.mult + 1) = S.frob - x by omega]
        exact hFx_gap
  · rintro ⟨h1, h2⟩
    rw [S.mem_Ap] at h1 h2
    have hxnot : x ∉ S := by
      rcases h1.2 with hlt | hnot
      · omega
      · rwa [show x + (S.mult + 1) - (S.mult + 1) = x by omega] at hnot
    have hFxnot : S.frob - x ∉ S := by
      rcases h2.2 with hlt | hnot
      · omega
      · rwa [show S.frob - x + (S.mult + 1) - (S.mult + 1) = S.frob - x by omega] at hnot
    exact (S.mem_secondTypeGaps).2 ⟨hxnot, hFxnot⟩

/-- `rec:lemma38`(1), proved unconditionally. -/
theorem paper_rec_lemma38_elementary (S : NS) (h : S.frob < 2 * S.mult) : 0 ≤ S.W :=
  S.rec_lemma38_elementary h

/-- `rec:lemma38`(2) is the named recalled hypothesis `S.Lemma38e23`. -/
theorem paper_rec_lemma38_e23 (S : NS) (h38 : S.Lemma38e23)
    (he : S.embeddingDim ≤ 3) : 0 ≤ S.W :=
  h38 he

/-- `rec:svoray` is the named recalled hypothesis `S.SvorayBound`. -/
theorem paper_rec_svoray (S : NS) (hsv : S.SvorayBound)
    (hn : S.Pleft.card ≤ 4) : 0 ≤ S.W :=
  hsv hn

/-! ## Section 4: `prop:ap-criterion` and `prop:d2ell-wilf` -/

/-- `prop:ap-criterion`(i). -/
theorem paper_prop_ap_criterion_i (S : NS) (hm1 : S.mult + 1 ∈ S) (x : ℕ)
    (hx : ({x + (S.mult + 1), S.frob - x + (S.mult + 1)} : Finset ℕ) ⊆
      S.Ap (S.mult + 1)) :
    x ∈ S.secondTypeGaps :=
  NumericalSemigroup.Paper29Ap.prop_ap_criterion_i S hm1 x hx

/-- `prop:ap-criterion`(ii). -/
theorem paper_prop_ap_criterion_ii (S : NS) (hm1 : S.mult + 1 ∈ S) :
    ((∀ x : ℕ, x ∈ S.secondTypeGaps →
        ({x + (S.mult + 1), S.frob - x + (S.mult + 1)} : Finset ℕ) ⊆
          S.Ap (S.mult + 1))) ↔ S.IsAlmostPositioned :=
  NumericalSemigroup.Paper29Ap.prop_ap_criterion_ii S hm1

/-- The map `f(x) = min{x+m+1, F-x+m+1}` of `prop:ap-criterion`(iii). -/
noncomputable def apMap (S : NS) (x : ℕ) : ℕ :=
  min (x + (S.mult + 1)) (S.frob - x + (S.mult + 1))

/-- `prop:ap-criterion`(iii). -/
theorem paper_prop_ap_criterion_iii (S : NS) (hm1 : S.mult + 1 ∈ S)
    (hap : S.IsAlmostPositioned) (hF : 2 * S.mult < S.frob) :
    (∀ x ∈ S.secondTypeGaps, apMap S x ∈ S.L) ∧
      (∀ y : ℕ, ((S.secondTypeGaps.filter (fun x => apMap S x = y)).card ≤ 2)) ∧
        S.d ≤ 2 * S.ell := by
  have h := NumericalSemigroup.Paper29Ap.prop_ap_criterion_iii S hm1 hap hF
  have hmap : ∀ x, NumericalSemigroup.Paper29Ap.apMap S x = apMap S x := fun x => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hmem := h.1 x hx
    simpa [hmap x] using hmem
  · intro y
    have hset : S.secondTypeGaps.filter (fun x => apMap S x = y) =
        S.secondTypeGaps.filter (fun x => NumericalSemigroup.Paper29Ap.apMap S x = y) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxy⟩
        exact ⟨hx, by rw [hmap x]; exact hxy⟩
      · rintro ⟨hx, hxy⟩
        exact ⟨hx, by rw [← hmap x]; exact hxy⟩
    rw [hset]
    exact h.2.1 y
  · exact h.2.2

/-- `prop:d2ell-wilf`(i): `d ≤ 2ℓ ↔ 3c ≥ 4g`. -/
theorem paper_prop_d2ell_wilf_i (S : NS) :
    S.d ≤ 2 * S.ell ↔ 3 * S.conductor ≥ 4 * S.genus := by
  have h := NumericalSemigroup.Paper29Ap.prop_d2ell_wilf_i S
  constructor
  · intro hd
    exact h.1 (by simpa [ell] using hd)
  · intro hge
    exact h.2 hge

/-- `prop:d2ell-wilf`(ii), unconditional for `e ≥ 4`. -/
theorem paper_prop_d2ell_wilf_ii_ge4 (S : NS) (he : 4 ≤ S.embeddingDim)
    (hd : S.d ≤ 2 * S.ell) : 0 ≤ S.W :=
  NumericalSemigroup.Paper29Ap.prop_d2ell_wilf_ii_ge4 S he (by simpa [ell] using hd)

/-- `prop:d2ell-wilf`(ii): `d ≤ 2ℓ ⇒ W ≥ 0`, conditional on the recalled
Svoray bound as an explicit hypothesis. -/
theorem paper_prop_d2ell_wilf_ii (S : NS)
    (hsv : ∀ T : NS, T.Pleft.card ≤ 4 → 0 ≤ T.W)
    (hd : S.d ≤ 2 * S.ell) : 0 ≤ S.W :=
  NumericalSemigroup.Paper29Ap.prop_d2ell_wilf_ii S hsv (by simpa [ell] using hd)

/-- `prop:d2ell-wilf`(iii): `O_5` is the unique smallest counterexample to
`d ≤ 2ℓ` in the ordering by genus and then conductor. -/
abbrev O5NS : NS := ordinaryNS 5 (by norm_num)

theorem paper_prop_d2ell_wilf_iii :
    (∀ S : NS, S.genus ≤ 3 → S.d ≤ 2 * S.ell) ∧
      (∀ S : NS, ¬ S.d ≤ 2 * S.ell → 4 ≤ S.genus ∧
        (S.genus = 4 → S.conductor = 5 ∧
          ∀ x : ℕ, x ∈ S ↔ x = 0 ∨ 5 ≤ x)) ∧
      (O5NS.genus = 4 ∧ O5NS.conductor = 5 ∧ O5NS.mult = 5 ∧
         O5NS.embeddingDim = 5 ∧ O5NS.ell = 1 ∧ O5NS.d = 3 ∧
         O5NS.W0 = 0 ∧ O5NS.W = 0 ∧ ¬ O5NS.d ≤ 2 * O5NS.ell) := by
  have hlow : ∀ S : NS, S.genus ≤ 3 → S.d ≤ 2 * S.ell := by
    intro S hg
    have h := NumericalSemigroup.Paper29Ap.d_le_two_L_of_genus_le_three S hg
    simpa [ell] using h
  have hO : O5NS.genus = 4 ∧ O5NS.conductor = 5 ∧ O5NS.mult = 5 ∧
      O5NS.embeddingDim = 5 ∧ O5NS.ell = 1 ∧ O5NS.d = 3 ∧
      O5NS.W0 = 0 ∧ O5NS.W = 0 ∧ ¬ O5NS.d ≤ 2 * O5NS.ell := by
    have h := ordinaryNS_invariants 5 (by norm_num)
    dsimp only at h
    obtain ⟨hm, hF, hc, hell, hd, hW, hq, hrho, he, hP, hn⟩ := h
    have hgen : O5NS.genus = 4 := by
      have h1 := O5NS.genus_eq_ell_add_d
      rw [hell, hd] at h1
      exact h1
    have hW0 : O5NS.W0 = 0 := by
      have hq1 : O5NS.q = 1 := hq
      have hr : O5NS.rho = 0 := hrho
      have hP0 : O5NS.Pleft.card = 0 := hn
      have hLcard : O5NS.L.card = 1 := hell
      have hpq := O5NS.p_q_add_dq
      rw [hq1, hm] at hpq
      have hp5 : O5NS.p 1 = 5 := by
        have heq := O5NS.embeddingDim_eq_Pleft_add_pq
        rw [hq1, he, hP0] at heq
        omega
      have hdq0 : O5NS.dq = 0 := by omega
      unfold W0
      rw [hP0, hLcard, hq1, hdq0, hr]
      norm_num
    have hfail : ¬ O5NS.d ≤ 2 * O5NS.ell := by
      rw [hd, hell]
      norm_num
    exact ⟨hgen, hc, hm, he, hell, hd, hW0, hW, hfail⟩
  refine ⟨hlow, ?_, hO⟩
  intro S hfail
  have hd : S.d ≤ 2 * S.L.card → S.d ≤ 2 * S.ell := fun h => by simpa [ell] using h
  have hfail' : ¬ S.d ≤ 2 * S.L.card := fun h => hfail (hd h)
  have hmin := NumericalSemigroup.Paper29Ap.d2ell_counterexample_minimal S hfail'
  have hellpos : 1 ≤ S.ell := by
    unfold ell
    exact Finset.card_pos.mpr ⟨0, mem_L_zero S⟩
  refine ⟨hmin.1, ?_⟩
  intro hg_eq
  have hell1 : S.ell = 1 := by
    have hg := S.genus_eq_ell_add_d
    have hlt : 2 * S.ell < S.d := by omega
    omega
  have hc5 : S.conductor = 5 := by
    have h := hmin.2 hg_eq
    exact h.2
  have hLset : S.L = {0} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_L_zero S, ?_⟩
    intro x hx
    have hcard : S.L.card = 1 := by
      unfold ell at hell1
      exact hell1
    by_contra hne
    have hsub : ({0, x} : Finset ℕ) ⊆ S.L := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_L_zero S
      · exact hx
    have hcard2 : ({0, x} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair]
      exact fun h => hne h.symm
    have := Finset.card_le_card hsub
    rw [hcard2, hcard] at this
    omega
  refine ⟨hc5, ?_⟩
  intro x
  constructor
  · intro hxS
    by_cases hlt : x < S.conductor
    · have hxL : x ∈ S.L := (S.mem_L).2 ⟨hxS, hlt⟩
      rw [hLset] at hxL
      exact Or.inl (Finset.mem_singleton.mp hxL)
    · right
      omega
  · intro hx
    rcases hx with rfl | h5
    · exact S.zero_mem
    · exact S.mem_of_conductor_le (by omega)

/-! ## Section 5: `cor:affine-windows` (iii) and (iv), now unconditional -/

/-- The genus-13 tuple of `cor:affine-windows`(iii) is excluded structurally. -/
theorem genus13_tuple_excluded :
    ¬ ∃ T : NS, T.embeddingDim = 5 ∧ T.ell = 3 ∧ T.d = 10 ∧ T.q = 2 ∧
      T.genus = 13 ∧ T.conductor = 16 := by
  rintro ⟨T, he, hell, hd, hq, hg, hc⟩
  have h7 := NumericalSemigroup.Paper29Windows.q2_ell3_conductor_ge16_edim_ge_seven T hq hell (by omega)
  omega

/-- `cor:affine-windows`(iii): `e ≥ 5`, `e < m`, `d ≤ 2ℓ + 4` implies `W ≥ 0`. -/
theorem paper_cor_affine_windows_iii (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 4) : 0 ≤ S.W := by
  by_contra hnot
  have hneg : S.W < 0 := lt_of_not_ge hnot
  obtain ⟨he, hell, hd, hq, hg, hc⟩ :=
    S.affine_windows_iii_reduce he5 hem hbd hneg
  exact genus13_tuple_excluded ⟨S, he, hell, hd, hq, hg, hc⟩

/-- Helper: a genus/conductor pair forces `ell = c - g`. -/
lemma ell_eq_conductor_sub_genus (S : NS) :
    S.ell = S.conductor - S.genus := by
  have h := S.L_card_add_genus_eq_conductor
  omega

/-- `cor:affine-windows`(iv), `e = 5` exclusion of the three windows. -/
theorem affine_windows_iv_exclusion (S : NS) (he : S.embeddingDim = 5)
    (hem : S.embeddingDim < S.mult) (_hWneg : S.W < 0)
    (hpairs : (S.genus = 13 ∧ S.conductor = 16) ∨
      (S.genus = 14 ∧ S.conductor = 17) ∨
      (S.genus = 17 ∧ S.conductor = 21)) : False := by
  have hq2 := S.q_ge_two_of_embeddingDim_lt_mult hem
  have hqlt := S.q_lt_ell_of_embeddingDim_lt_mult hem
  have hnoeq : S.ell ≠ S.q := by
    intro h
    have heq := S.left_equals_m hq2 h
    omega
  have hqle : S.q < S.ell := hqlt
  rcases hpairs with ⟨hg, hc⟩ | ⟨hg, hc⟩ | ⟨hg, hc⟩
  · have hell : S.ell = 3 := by
      have h := ell_eq_conductor_sub_genus S
      omega
    have hqeq : S.q = 2 := by omega
    have h7 := NumericalSemigroup.Paper29Windows.q2_ell3_conductor_ge16_edim_ge_seven S hqeq hell (by omega)
    omega
  · have hell : S.ell = 3 := by
      have h := ell_eq_conductor_sub_genus S
      omega
    have hqeq : S.q = 2 := by omega
    have h7 := NumericalSemigroup.Paper29Windows.q2_ell3_conductor_ge16_edim_ge_seven S hqeq hell (by omega)
    omega
  · have hell : S.ell = 4 := by
      have h := ell_eq_conductor_sub_genus S
      omega
    have hqcases : S.q = 2 ∨ S.q = 3 := by omega
    rcases hqcases with hqeq | hqeq
    · have h8 := NumericalSemigroup.Paper29Windows.q3_ell4_c21_edim_ge_eight_of_q_two S hqeq hell hc
      omega
    · have h6 := NumericalSemigroup.Paper29Windows.q3_ell4_c21_edim_ge_six S hqeq hell hc
      omega

/-- `cor:affine-windows`(iv): `e ≥ 5`, `e < m`, `d ≤ 2ℓ + 5` implies `W ≥ 0`. -/
theorem paper_cor_affine_windows_iv (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult)
    (hbd : (S.d : ℤ) ≤ 2 * (S.ell : ℤ) + 5) : 0 ≤ S.W := by
  by_contra hnot
  have hneg : S.W < 0 := lt_of_not_ge hnot
  obtain ⟨he, hpairs⟩ := S.affine_windows_iv_reduce he5 hem hbd hneg
  exact affine_windows_iv_exclusion S he hem hneg hpairs

/-- The `c₁ = 6` scalar tuple of `cor:affine-windows`(iv). -/
theorem paper_affine_windows_c1eq6_tuple :
    (5 : ℕ) ≤ 5 ∧ (5 : ℕ) < 10 ∧ (26 + 10 - 1) / 10 = 3 ∧
      (2 * 5 + 16 = 26) ∧ (5 + 16 = 21) ∧
      ((16 : ℤ) ≤ 2 * (5 : ℤ) + 6) ∧
      ((5 : ℤ) * (5 : ℤ) - (26 : ℤ) = -1) := by
  decide

/-! ## Direct aliases for the remaining paper labels -/

theorem lem_shift_criterion (S : NS) {s : ℕ} (hs : s ∈ S) (hspos : s ≠ 0)
    (hpos : S.IsKPositioned (S.frob + s)) (x : ℕ) :
    x ∈ S.secondTypeGaps ↔
      x + s ∈ S.Ap s ∧ S.frob - x + s ∈ S.Ap s :=
  S.shift_criterion hs hspos hpos x

theorem thm_positioned_wilf (S : NS) (hpos : S.IsPositioned)
    (h38 : S.Lemma38e23) :
    (2 * S.mult ≤ S.frob → S.d ≤ 2 * S.ell ∧ 0 ≤ S.W) ∧ 0 ≤ S.W :=
  S.positioned_wilf hpos h38

theorem cor_positioned_bound (S : NS) (hpos : S.IsPositioned)
    (h38 : S.Lemma38e23) (hF : 2 * S.mult ≤ S.frob) :
    S.d ≤ 2 * S.ell ∧ 0 ≤ S.W :=
  S.positioned_bound hpos h38 hF

theorem lem_left_equals_m (S : NS) (hq : 2 ≤ S.q) (hL : S.ell = S.q) :
    S.embeddingDim = S.mult :=
  S.left_equals_m hq hL

theorem thm_no_affine_bound (c0 c1 : ℕ) :
    ∃ S : NS, c0 * S.ell + c1 < S.d :=
  no_affine_bound c0 c1

theorem thm_no_affine_bound_int (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) :
    ∃ S : NS, c0 * (S.ell : ℤ) + c1 < (S.d : ℤ) :=
  no_affine_bound_int c0 c1 hc0 hc1

abbrev paper_prop_affine_families := NumericalSemigroup.NS.prop_affine_families

theorem prop_affine_threshold (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hbd : (S.d : ℤ) ≤ c0 * (S.ell : ℤ) + c1) :
    3 ≤ S.ell ∧
      ((S.embeddingDim : ℤ) - 2 - c0) * (S.ell : ℤ) - c1 ≤ S.W :=
  S.affine_threshold he5 hem c0 c1 hc0 hc1 hbd

theorem cor_affine_windows_i (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hbd : (S.d : ℤ) ≤ 3 * (S.ell : ℤ)) :
    0 ≤ S.W :=
  S.affine_windows_i he5 hem hbd

theorem cor_affine_windows_ii (S : NS) (he5 : 5 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (c0 c1 : ℤ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hc0le : c0 ≤ 2) (hc1le : c1 ≤ 3 * (3 - c0))
    (hbd : (S.d : ℤ) ≤ c0 * (S.ell : ℤ) + c1) :
    0 ≤ S.W :=
  S.affine_windows_ii he5 hem c0 c1 hc0 hc1 hc0le hc1le hbd

abbrev cor_affine_windows_iii := paper_cor_affine_windows_iii
abbrev cor_affine_windows_iv := paper_cor_affine_windows_iv

end NS
end NumericalSemigroup
