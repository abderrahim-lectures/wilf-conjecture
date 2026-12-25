import NumericalSemigroup.Paper33Base
set_option linter.all false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SimplexVol

noncomputable section

def stdSimplex (k : ℕ) (d : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d}

lemma stdSimplex_measurable (k : ℕ) (d : ℝ) : MeasurableSet (stdSimplex k d) := by
  have h1 : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 ≤ x i} := by
    have h := MeasurableSet.iInter (fun i : Fin k =>
      measurableSet_le (measurable_const : Measurable fun _ : Fin k → ℝ => (0 : ℝ))
        (measurable_pi_apply i))
    convert h using 1
    ext x
    simp
  have h2 : MeasurableSet {x : Fin k → ℝ | (∑ i, x i) ≤ d} := by
    have hsum : Measurable fun x : Fin k → ℝ => ∑ i, x i :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
    exact measurableSet_le hsum measurable_const
  exact h1.inter h2

lemma measure_image_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (h : MeasurePreserving e μ ν) {s : Set α} (hs : MeasurableSet s) :
    ν (e '' s) = μ s := by
  have himg : MeasurableSet (e '' s) := (e.measurableSet_image).mpr hs
  rw [← h.map_eq, Measure.map_apply e.measurable himg]
  rw [Set.preimage_image_eq s e.injective]

lemma integral_stdSimplex_pow (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (∫ t in Icc (0 : ℝ) d, (d - t) ^ k / ((Nat.factorial k : ℕ) : ℝ))
      = d ^ (k + 1) / (((Nat.factorial (k + 1)) : ℕ) : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hd]
  have h1 : (fun x : ℝ => (d - x) ^ k / ((Nat.factorial k : ℕ) : ℝ))
      = fun x : ℝ => (1 / ((Nat.factorial k : ℕ) : ℝ)) * (d - x) ^ k := by
    ext x; ring
  rw [h1, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) d]
  have hsub : d - d = (0 : ℝ) := by ring
  have hsub2 : d - 0 = d := by ring
  rw [hsub, hsub2, integral_pow]
  rw [Nat.factorial_succ]
  push_cast
  have hfac : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hk1]
  ring

lemma fin_tail_succ {k : ℕ} (x : Fin (k+1) → ℝ) (j : Fin k) : Fin.tail x j = x j.succ := rfl

lemma stdSimplex_volume (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    volume (stdSimplex k d) = ENNReal.ofReal (d ^ k / ((Nat.factorial k : ℕ) : ℝ)) := by
  induction k generalizing d with
  | zero =>
      have hset : stdSimplex 0 d = univ := by
        apply Set.eq_univ_of_forall
        intro x
        simp only [stdSimplex, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨?_, ?_⟩
        · intro i; exact Fin.elim0 i
        · simpa using hd
      rw [hset]
      have huniv : volume (univ : Set (Fin 0 → ℝ)) = (1 : ℝ≥0∞) := by
        have h := volume_pi_pi (fun _ : Fin 0 => (univ : Set ℝ))
        simpa using h
      rw [huniv]
      simp
  | succ k ih =>
      let α : Fin (k + 1) → Type := fun _ => ℝ
      let e := MeasurableEquiv.piFinSuccAbove α 0
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove α 0
      have hs := stdSimplex_measurable (k + 1) d
      rw [← measure_image_measurableEquiv e hmp hs]
      let S' : Set (ℝ × (Fin k → ℝ)) :=
        {p | 0 ≤ p.1 ∧ p.1 ≤ d ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, p.2 j) ≤ d - p.1}
      have he1 : ∀ x : Fin (k+1) → ℝ, (e x).1 = x 0 := by
        intro x
        rw [MeasurableEquiv.piFinSuccAbove_apply]
        rfl
      have he2 : ∀ (x : Fin (k+1) → ℝ) (j : Fin k), (e x).2 j = x j.succ := by
        intro x j
        rw [MeasurableEquiv.piFinSuccAbove_apply]
        rfl
      have himg : e '' stdSimplex (k + 1) d = S' := by
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨hxnn, hxle⟩ := hx
          change 0 ≤ (e x).1 ∧ (e x).1 ≤ d ∧ (∀ j, 0 ≤ (e x).2 j) ∧
            (∑ j, (e x).2 j) ≤ d - (e x).1
          constructor
          · rw [he1]; exact hxnn 0
          constructor
          · have hsum : ∑ i : Fin (k + 1), x i = x 0 + ∑ i : Fin k, x i.succ :=
              Fin.sum_univ_succ x
            have hle0 : x 0 ≤ ∑ i : Fin (k + 1), x i := by
              rw [hsum]
              have hnn : 0 ≤ ∑ i : Fin k, x i.succ :=
                Finset.sum_nonneg fun i _ => hxnn i.succ
              linarith
            rw [he1]
            exact le_trans hle0 hxle
          constructor
          · intro j
            rw [he2]
            exact hxnn j.succ
          · have hsum : ∑ i : Fin (k + 1), x i = x 0 + ∑ i : Fin k, x i.succ :=
              Fin.sum_univ_succ x
            have hsum2 : (∑ j : Fin k, (e x).2 j) = ∑ j : Fin k, x j.succ := by
              exact Finset.sum_congr rfl fun j _ => he2 x j
            rw [hsum2, he1]
            have : x 0 + ∑ j : Fin k, x j.succ ≤ d := by rw [← hsum]; exact hxle
            linarith
        · intro hp
          obtain ⟨hp0, hpd, hpnn, hple⟩ := hp
          let x : Fin (k + 1) → ℝ := e.symm p
          refine ⟨x, ?_, e.apply_symm_apply p⟩
          have hx0 : x 0 = p.1 := by
            simp only [x, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
          have hxs : ∀ j : Fin k, x j.succ = p.2 j := by
            intro j
            simp only [x, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv_apply]
            change Fin.insertNth (0 : Fin (k + 1)) p.1 p.2 ((0 : Fin (k + 1)).succAbove j) = p.2 j
            rw [Fin.insertNth_apply_succAbove]
          constructor
          · intro i
            cases i using Fin.cases with
            | zero => rw [hx0]; exact hp0
            | succ j => rw [hxs]; exact hpnn j
          · have hxsum : (∑ i : Fin (k + 1), x i) = p.1 + ∑ j : Fin k, p.2 j := by
              rw [Fin.sum_univ_succ, hx0]
              have hsum_eq : (∑ j : Fin k, x j.succ) = ∑ j : Fin k, p.2 j :=
                Finset.sum_congr rfl fun j _ => hxs j
              rw [hsum_eq]
            rw [hxsum]
            linarith
      rw [himg]
      have hS'meas : MeasurableSet S' := by
        have h1 : MeasurableSet {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1} :=
          measurableSet_le measurable_const measurable_fst
        have h2 : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ≤ d} :=
          measurableSet_le measurable_fst measurable_const
        have h3 : MeasurableSet {p : ℝ × (Fin k → ℝ) | ∀ j, 0 ≤ p.2 j} := by
          have h := MeasurableSet.iInter (fun j : Fin k =>
            measurableSet_le (measurable_const : Measurable fun _ : ℝ × (Fin k → ℝ) => (0 : ℝ))
              ((measurable_pi_apply j).comp measurable_snd))
          convert h using 1
          ext p
          simp
        have h4 : MeasurableSet {p : ℝ × (Fin k → ℝ) | (∑ j, p.2 j) ≤ d - p.1} := by
          have hsum : Measurable fun p : ℝ × (Fin k → ℝ) => ∑ j, p.2 j :=
            Finset.measurable_sum Finset.univ
              (fun j _ => (measurable_pi_apply j).comp measurable_snd)
          exact measurableSet_le hsum (measurable_const.sub measurable_fst)
        exact h1.inter (h2.inter (h3.inter h4))
      rw [Measure.volume_eq_prod ℝ (Fin k → ℝ)]
      rw [Measure.prod_apply hS'meas]
      have hcross : ∀ t : ℝ, Prod.mk t ⁻¹' S' =
          (if t ∈ Icc (0 : ℝ) d then stdSimplex k (d - t) else ∅) := by
        intro t
        by_cases ht : t ∈ Icc (0 : ℝ) d
        · rw [if_pos ht]
          ext y
          change (0 ≤ t ∧ t ≤ d ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ d - t) ↔
            ((∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ d - t)
          constructor
          · intro h; exact ⟨h.2.2.1, h.2.2.2⟩
          · intro h; exact ⟨ht.1, ht.2, h.1, h.2⟩
        · rw [if_neg ht]
          ext y
          change (0 ≤ t ∧ t ≤ d ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ d - t) ↔
            y ∈ (∅ : Set (Fin k → ℝ))
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨h0, hd', _⟩
          exact ht ⟨h0, hd'⟩
      have hstep : (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S') ∂volume)
          = ∫⁻ t in Icc (0 : ℝ) d, volume (stdSimplex k (d - t)) := by
        simp_rw [hcross]
        have hfun : (fun t : ℝ => volume (if t ∈ Icc (0 : ℝ) d then stdSimplex k (d - t) else ∅))
            = (Icc (0 : ℝ) d).indicator (fun t : ℝ => volume (stdSimplex k (d - t))) := by
          ext t
          by_cases ht : t ∈ Icc (0 : ℝ) d <;> simp [ht]
        rw [hfun, lintegral_indicator measurableSet_Icc]
      rw [hstep]
      have hcongr : (∫⁻ t in Icc (0 : ℝ) d, volume (stdSimplex k (d - t)))
          = ∫⁻ t in Icc (0 : ℝ) d,
              ENNReal.ofReal ((d - t) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro t ht
        exact ih (by linarith [ht.2])
      rw [hcongr]
      rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Icc (0 : ℝ) d))]
      · rw [integral_stdSimplex_pow k hd]
      · have hcont : ContinuousOn (fun t : ℝ => (d - t) ^ k / ((Nat.factorial k : ℕ) : ℝ))
            (Icc (0 : ℝ) d) := by
          apply ContinuousOn.div_const
          apply ContinuousOn.pow
          exact continuousOn_const.sub continuousOn_id
        exact hcont.integrableOn_Icc
      · apply ae_restrict_of_forall_mem measurableSet_Icc
        intro t ht
        apply div_nonneg
        · exact pow_nonneg (by linarith [ht.2]) k
        · positivity

end

end SimplexVol

/-! ### Volume of the saturated difference body B_D -/

namespace SimplexVol

noncomputable section

abbrev E3 := Fin 3 → ℝ

lemma stdSimplex_measurable_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℝ) :
    MeasurableSet {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d} := by
  have h1 : MeasurableSet {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
    have h := MeasurableSet.iInter (fun i : ι =>
      measurableSet_le (measurable_const : Measurable fun _ : ι → ℝ => (0 : ℝ))
        (measurable_pi_apply i))
    convert h using 1
    ext x; simp
  have h2 : MeasurableSet {x : ι → ℝ | (∑ i, x i) ≤ d} := by
    have hsum : Measurable fun x : ι → ℝ => ∑ i, x i :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
    exact measurableSet_le hsum measurable_const
  exact h1.inter h2

lemma stdSimplex_volume_fintype {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 ≤ d) :
    volume {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d}
      = ENNReal.ofReal (d ^ (Fintype.card ι) / ((Nat.factorial (Fintype.card ι)) : ℝ)) := by
  classical
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let me := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hmp : MeasurePreserving me volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e
  have hmeas : MeasurableSet {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d} :=
    stdSimplex_measurable_fintype d
  have himg : me '' {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d}
      = stdSimplex n d := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxnn, hxsum⟩ := hx
      change (∀ j : Fin n, 0 ≤ (me x) j) ∧ (∑ j : Fin n, (me x) j) ≤ d
      constructor
      · intro j
        have : (me x) j = x (e.symm j) := by
          rw [MeasurableEquiv.coe_piCongrLeft]
          simpa [e.apply_symm_apply] using
            (Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => ℝ) e x (e.symm j))
        rw [this]
        exact hxnn _
      · have hsum : (∑ j : Fin n, (me x) j) = ∑ i : ι, x i := by
          have h1 : ∀ j : Fin n, (me x) j = x (e.symm j) := by
            intro j
            rw [MeasurableEquiv.coe_piCongrLeft]
            simpa [e.apply_symm_apply] using
              (Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n => ℝ) e x (e.symm j))
          calc (∑ j : Fin n, (me x) j) = ∑ j : Fin n, x (e.symm j) := by
                exact Finset.sum_congr rfl fun j _ => h1 j
            _ = ∑ i : ι, x i := Equiv.sum_comp e.symm x
        rw [hsum]; exact hxsum
    · intro hy
      refine ⟨me.symm y, ?_, me.apply_symm_apply y⟩
      obtain ⟨hynn, hysum⟩ := hy
      constructor
      · intro i
        have h : (me.symm y) i = y (e i) := by
          change ((Equiv.piCongrLeft (fun _ : Fin n => ℝ) e).symm y) i = y (e i)
          simp
        rw [h]
        exact hynn _
      · have hsum : (∑ i : ι, (me.symm y) i) = ∑ j : Fin n, y j := by
          have h1 : ∀ i : ι, (me.symm y) i = y (e i) := by
            intro i
            change ((Equiv.piCongrLeft (fun _ : Fin n => ℝ) e).symm y) i = y (e i)
            simp
          calc (∑ i : ι, (me.symm y) i) = ∑ i : ι, y (e i) := by
                exact Finset.sum_congr rfl fun i _ => h1 i
            _ = ∑ j : Fin n, y j := Equiv.sum_comp e y
        rw [hsum]; exact hysum
  have himgvol : volume {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d}
      = volume (stdSimplex n d) := by
    rw [← himg]
    exact (measure_image_measurableEquiv me hmp hmeas).symm
  rw [himgvol, stdSimplex_volume n hd]

lemma magP_measurable (P : Finset (Fin 3)) (D : ℝ) :
    MeasurableSet {x : E3 | (∀ i, 0 ≤ x i) ∧ (∑ i ∈ P, x i) ≤ D ∧ (∑ i ∈ Pᶜ, x i) ≤ D} := by
  classical
  have h1 : MeasurableSet {x : E3 | ∀ i, 0 ≤ x i} := by
    have h := MeasurableSet.iInter (fun i : Fin 3 =>
      measurableSet_le (measurable_const : Measurable fun _ : E3 => (0 : ℝ))
        (measurable_pi_apply i))
    convert h using 1
    ext x; simp
  have hsumP : Measurable fun x : E3 => ∑ i ∈ P, x i :=
    Finset.measurable_sum P fun i _ => measurable_pi_apply i
  have hsumC : Measurable fun x : E3 => ∑ i ∈ Pᶜ, x i :=
    Finset.measurable_sum Pᶜ fun i _ => measurable_pi_apply i
  exact h1.inter ((measurableSet_le hsumP measurable_const).inter
    (measurableSet_le hsumC measurable_const))

lemma magP_volume (P : Finset (Fin 3)) {D : ℝ} (hD : 0 ≤ D) :
    volume {x : E3 | (∀ i, 0 ≤ x i) ∧ (∑ i ∈ P, x i) ≤ D ∧ (∑ i ∈ Pᶜ, x i) ≤ D}
      = ENNReal.ofReal ((D ^ P.card / ((Nat.factorial P.card : ℕ) : ℝ)) *
          (D ^ (3 - P.card) / ((Nat.factorial (3 - P.card) : ℕ) : ℝ))) := by
  classical
  let eP : Fin P.card ≃ {i : Fin 3 // i ∈ P} := (P.orderIsoOfFin rfl).toEquiv
  let eQ : Fin Pᶜ.card ≃ {i : Fin 3 // i ∈ Pᶜ} := (Pᶜ.orderIsoOfFin rfl).toEquiv
  let toSum : Fin P.card ⊕ Fin Pᶜ.card → Fin 3 :=
    Sum.elim (fun a => (eP a).val) (fun b => (eQ b).val)
  have hinj : Function.Injective toSum := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl a' =>
        have h : (eP a).val = (eP a').val := hxy
        exact congrArg Sum.inl (eP.injective (Subtype.ext h))
      | inr b =>
        exfalso
        have hP : toSum (Sum.inl a) ∈ P := (eP a).property
        have hQ : toSum (Sum.inr b) ∈ Pᶜ := (eQ b).property
        rw [hxy] at hP
        exact (Finset.mem_compl.mp hQ) hP
    | inr b =>
      cases y with
      | inl a' =>
        exfalso
        have hP : toSum (Sum.inl a') ∈ P := (eP a').property
        have hQ : toSum (Sum.inr b) ∈ Pᶜ := (eQ b).property
        rw [← hxy] at hP
        exact (Finset.mem_compl.mp hQ) hP
      | inr b' =>
        have h : (eQ b).val = (eQ b').val := hxy
        exact congrArg Sum.inr (eQ.injective (Subtype.ext h))
  have hcard : Fintype.card (Fin P.card ⊕ Fin Pᶜ.card) = Fintype.card (Fin 3) := by
    rw [Fintype.card_sum, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hle : P.card ≤ 3 := by
      have h := Finset.card_le_card (Finset.subset_univ P)
      simpa using h
    omega
  have hbij : Function.Bijective toSum :=
    (Fintype.bijective_iff_injective_and_card toSum).mpr ⟨hinj, hcard⟩
  let sumEquiv : Fin P.card ⊕ Fin Pᶜ.card ≃ Fin 3 := Equiv.ofBijective toSum hbij
  let splitEquiv : Fin 3 ≃ Fin P.card ⊕ Fin Pᶜ.card := sumEquiv.symm
  let me1 := MeasurableEquiv.piCongrLeft (fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ) splitEquiv
  let me2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ)
  let me := me1.trans me2
  have hmp : MeasurePreserving me volume volume := by
    have h1 : MeasurePreserving me1 volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ) splitEquiv
    have h2 : MeasurePreserving me2 volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ)
    exact h1.trans h2
  have hmeas := magP_measurable P D
  let A : Set (Fin P.card → ℝ) := {f | (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ D}
  let B : Set (Fin Pᶜ.card → ℝ) := {g | (∀ i, 0 ≤ g i) ∧ (∑ i, g i) ≤ D}
  have hme1_val : ∀ (x : E3) (a : Fin P.card ⊕ Fin Pᶜ.card),
      me1 x a = x (splitEquiv.symm a) := by
    intro x a
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa [splitEquiv.apply_symm_apply] using
      (Equiv.piCongrLeft_apply_apply (P := fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ)
        splitEquiv x (splitEquiv.symm a))
  have hme2_1 : ∀ (g : Fin P.card ⊕ Fin Pᶜ.card → ℝ) (a : Fin P.card),
      (me2 g).1 a = g (Sum.inl a) := by
    intro g a
    change (Equiv.sumPiEquivProdPi (fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ) g).1 a = _
    rfl
  have hme2_2 : ∀ (g : Fin P.card ⊕ Fin Pᶜ.card → ℝ) (b : Fin Pᶜ.card),
      (me2 g).2 b = g (Sum.inr b) := by
    intro g b
    change (Equiv.sumPiEquivProdPi (fun _ : Fin P.card ⊕ Fin Pᶜ.card => ℝ) g).2 b = _
    rfl
  have hme_apply : ∀ x : E3, me x = (fun a : Fin P.card => x (eP a).val,
      fun b : Fin Pᶜ.card => x (eQ b).val) := by
    intro x
    ext a
    · change (me2 (me1 x)).1 a = x (eP a).val
      rw [hme2_1, hme1_val]
      rfl
    · change (me2 (me1 x)).2 a = x (eQ a).val
      rw [hme2_2, hme1_val]
      rfl
  have himg : me '' {x : E3 | (∀ i, 0 ≤ x i) ∧ (∑ i ∈ P, x i) ≤ D ∧ (∑ i ∈ Pᶜ, x i) ≤ D}
      = A ×ˢ B := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxnn, hxP, hxC⟩ := hx
      rw [hme_apply x]
      constructor
      · constructor
        · intro a; exact hxnn (eP a).val
        · have hsum : (∑ a : Fin P.card, x (eP a).val) = ∑ i ∈ P, x i := by
            symm
            calc (∑ i ∈ P, x i) = ∑ i : {i : Fin 3 // i ∈ P}, x i.val :=
                  Finset.sum_subtype P (fun i => Iff.rfl) (fun i => x i)
              _ = ∑ a : Fin P.card, x (eP a).val :=
                  (Equiv.sum_comp eP (fun i : {i : Fin 3 // i ∈ P} => x i.val)).symm
          rw [hsum]; exact hxP
      · constructor
        · intro b; exact hxnn (eQ b).val
        · have hsum : (∑ b : Fin Pᶜ.card, x (eQ b).val) = ∑ i ∈ Pᶜ, x i := by
            symm
            calc (∑ i ∈ Pᶜ, x i) = ∑ i : {i : Fin 3 // i ∈ Pᶜ}, x i.val :=
                  Finset.sum_subtype Pᶜ (fun i => Iff.rfl) (fun i => x i)
              _ = ∑ b : Fin Pᶜ.card, x (eQ b).val :=
                  (Equiv.sum_comp eQ (fun i : {i : Fin 3 // i ∈ Pᶜ} => x i.val)).symm
          rw [hsum]; exact hxC
    · rintro ⟨hA, hB⟩
      let x : E3 := me.symm q
      refine ⟨x, ?_, me.apply_symm_apply q⟩
      have hme_x : me x = q := me.apply_symm_apply q
      rw [hme_apply x] at hme_x
      have hxPval : ∀ a : Fin P.card, x (eP a).val = q.1 a := by
        intro a
        have := congrArg (fun p : (Fin P.card → ℝ) × (Fin Pᶜ.card → ℝ) => p.1 a) hme_x
        simpa using this
      have hxQval : ∀ b : Fin Pᶜ.card, x (eQ b).val = q.2 b := by
        intro b
        have := congrArg (fun p : (Fin P.card → ℝ) × (Fin Pᶜ.card → ℝ) => p.2 b) hme_x
        simpa using this
      constructor
      · intro i
        by_cases hi : i ∈ P
        · have hmem : (eP (eP.symm ⟨i, hi⟩)).val = i := by simp
          rw [← hmem, hxPval]
          exact hA.1 _
        · have hi' : i ∈ Pᶜ := Finset.mem_compl.mpr hi
          have hmem : (eQ (eQ.symm ⟨i, hi'⟩)).val = i := by simp
          rw [← hmem, hxQval]
          exact hB.1 _
      constructor
      · have hsum : (∑ i ∈ P, x i) = ∑ a : Fin P.card, x (eP a).val := by
          calc (∑ i ∈ P, x i) = ∑ i : {i : Fin 3 // i ∈ P}, x i.val :=
                Finset.sum_subtype P (fun i => Iff.rfl) (fun i => x i)
            _ = ∑ a : Fin P.card, x (eP a).val :=
                (Equiv.sum_comp eP (fun i : {i : Fin 3 // i ∈ P} => x i.val)).symm
        rw [hsum]
        rw [Finset.sum_congr rfl (fun a _ => hxPval a)]
        exact hA.2
      · have hsum : (∑ i ∈ Pᶜ, x i) = ∑ b : Fin Pᶜ.card, x (eQ b).val := by
          calc (∑ i ∈ Pᶜ, x i) = ∑ i : {i : Fin 3 // i ∈ Pᶜ}, x i.val :=
                Finset.sum_subtype Pᶜ (fun i => Iff.rfl) (fun i => x i)
            _ = ∑ b : Fin Pᶜ.card, x (eQ b).val :=
                (Equiv.sum_comp eQ (fun i : {i : Fin 3 // i ∈ Pᶜ} => x i.val)).symm
        rw [hsum]
        rw [Finset.sum_congr rfl (fun b _ => hxQval b)]
        exact hB.2
  rw [← measure_image_measurableEquiv me hmp hmeas, himg]
  rw [Measure.volume_eq_prod (Fin P.card → ℝ) (Fin Pᶜ.card → ℝ), Measure.prod_prod]
  have hAvol : volume A = ENNReal.ofReal (D ^ P.card / ((Nat.factorial P.card : ℕ) : ℝ)) := by
    simpa using stdSimplex_volume_fintype (ι := Fin P.card) hD
  have hBvol : volume B = ENNReal.ofReal (D ^ Pᶜ.card / ((Nat.factorial Pᶜ.card : ℕ) : ℝ)) := by
    simpa using stdSimplex_volume_fintype (ι := Fin Pᶜ.card) hD
  rw [hAvol, hBvol, ← ENNReal.ofReal_mul (by positivity), Finset.card_compl]
  norm_num

end

end SimplexVol

namespace SimplexVol

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

def magP (P : Finset (Fin 3)) (D : ℝ) : Set E3 :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i ∈ P, x i) ≤ D ∧ (∑ i ∈ Pᶜ, x i) ≤ D}

def bdP (P : Finset (Fin 3)) (D : ℝ) : Set E3 :=
  {z | (∀ i ∈ P, 0 ≤ z i) ∧ (∀ i ∈ Pᶜ, z i ≤ 0) ∧
    (∑ i ∈ P, z i) ≤ D ∧ (∑ i ∈ Pᶜ, -z i) ≤ D}

def bdD (D : ℝ) : Set E3 :=
  {z | (∑ i, max (z i) 0) ≤ D ∧ (∑ i, max (-z i) 0) ≤ D}

def signMap (P : Finset (Fin 3)) (x : E3) : E3 :=
  fun i => if i ∈ P then x i else -x i

lemma signMap_invol (P : Finset (Fin 3)) (x : E3) : signMap P (signMap P x) = x := by
  ext i
  by_cases hi : i ∈ P <;> simp [signMap, hi]

lemma signMap_measurable (P : Finset (Fin 3)) : Measurable (signMap P) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i ∈ P
  · simp only [signMap, hi, if_true]
    exact measurable_pi_apply i
  · simp only [signMap, hi, if_false]
    exact (measurable_pi_apply i).neg

def signME (P : Finset (Fin 3)) : E3 ≃ᵐ E3 :=
  MeasurableEquiv.ofInvolutive (signMap P) (signMap_invol P) (signMap_measurable P)

lemma signME_apply (P : Finset (Fin 3)) (x : E3) : signME P x = signMap P x := rfl

lemma signME_measurePreserving (P : Finset (Fin 3)) :
    MeasurePreserving (signME P) volume volume := by
  have hmap : Measure.map (signMap P) volume = volume := by
    haveI hμ : ∀ i : Fin 3,
        SigmaFinite ((volume : Measure ℝ).map (fun x : ℝ => if i ∈ P then x else -x)) := by
      intro i
      by_cases hi : i ∈ P
      · have hfun : (fun x : ℝ => if i ∈ P then x else -x) = id := by
          funext x; simp [hi]
        rw [hfun, Measure.map_id]
        infer_instance
      · have hfun : (fun x : ℝ => if i ∈ P then x else -x) = Neg.neg := by
          funext x; simp [hi]
        rw [hfun, Measure.map_neg_eq_self]
        infer_instance
    have h := Measure.pi_map_pi (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun i : Fin 3 => fun x : ℝ => if i ∈ P then x else -x)
      (by intro i; measurability)
    have hright : (fun i : Fin 3 =>
        (volume : Measure ℝ).map (fun x : ℝ => if i ∈ P then x else -x))
        = fun _ : Fin 3 => (volume : Measure ℝ) := by
      funext i
      by_cases hi : i ∈ P
      · simp [hi]
      · simp [hi, Measure.map_neg_eq_self]
    rw [hright] at h
    have hvol : (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) = volume := rfl
    rw [hvol] at h
    exact h
  refine ⟨(signME P).measurable, ?_⟩
  change Measure.map (signMap P) volume = volume
  exact hmap

lemma bdP_eq_image (P : Finset (Fin 3)) (D : ℝ) :
    bdP P D = signME P '' magP P D := by
  ext z
  constructor
  · intro hz
    obtain ⟨hPnn, hCnp, hPsum, hCsum⟩ := hz
    refine ⟨signME P z, ?_, ?_⟩
    · change signMap P z ∈ magP P D
      constructor
      · intro i
        by_cases hi : i ∈ P
        · simp [signMap, hi]
          exact hPnn i hi
        · have hi' : i ∈ Pᶜ := Finset.mem_compl.mpr hi
          simp [signMap, hi]
          linarith [hCnp i hi']
      constructor
      · rw [show (∑ i ∈ P, signMap P z i) = ∑ i ∈ P, z i from
          Finset.sum_congr rfl fun i hi => by simp [signMap, hi]]
        exact hPsum
      · rw [show (∑ i ∈ Pᶜ, signMap P z i) = ∑ i ∈ Pᶜ, -z i from
          Finset.sum_congr rfl fun i hi => by
            have hi' : i ∉ P := Finset.mem_compl.mp hi
            simp [signMap, hi']]
        exact hCsum
    · change signMap P (signMap P z) = z
      exact signMap_invol P z
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxnn, hxP, hxC⟩ := hx
    change signMap P x ∈ bdP P D
    constructor
    · intro i hi
      simp [signMap, hi]
      exact hxnn i
    constructor
    · intro i hi
      have hi' : i ∉ P := Finset.mem_compl.mp hi
      simp [signMap, hi']
      linarith [hxnn i]
    constructor
    · rw [show (∑ i ∈ P, signMap P x i) = ∑ i ∈ P, x i from
        Finset.sum_congr rfl fun i hi => by simp [signMap, hi]]
      exact hxP
    · rw [show (∑ i ∈ Pᶜ, -(signMap P x i)) = ∑ i ∈ Pᶜ, x i from
        Finset.sum_congr rfl fun i hi => by
          have hi' : i ∉ P := Finset.mem_compl.mp hi
          simp [signMap, hi']]
      exact hxC

lemma bdP_measurable (P : Finset (Fin 3)) (D : ℝ) : MeasurableSet (bdP P D) := by
  rw [bdP_eq_image]
  exact (signME P).measurableSet_image.mpr (magP_measurable P D)

lemma bdP_volume (P : Finset (Fin 3)) {D : ℝ} (hD : 0 ≤ D) :
    volume (bdP P D) = ENNReal.ofReal ((D ^ P.card / ((Nat.factorial P.card : ℕ) : ℝ)) *
          (D ^ (3 - P.card) / ((Nat.factorial (3 - P.card) : ℕ) : ℝ))) := by
  have hmeasP : MeasurableSet (magP P D) := magP_measurable P D
  have hvolP : volume (magP P D) = ENNReal.ofReal ((D ^ P.card /
      ((Nat.factorial P.card : ℕ) : ℝ)) *
      (D ^ (3 - P.card) / ((Nat.factorial (3 - P.card) : ℕ) : ℝ))) := magP_volume P hD
  rw [bdP_eq_image, measure_image_measurableEquiv (signME P) (signME_measurePreserving P) hmeasP]
  exact hvolP

lemma sum_max_eq_sum_of_sign {S : Finset (Fin 3)} {z : E3}
    (hS : ∀ i ∈ S, 0 ≤ z i) (hSc : ∀ i ∈ Sᶜ, z i ≤ 0) :
    (∑ i, max (z i) 0) = ∑ i ∈ S, z i := by
  classical
  calc (∑ i, max (z i) 0) = ∑ i ∈ S, max (z i) 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro i _ hi
        have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr (fun h => hi h)
        exact max_eq_right (hSc i hi')
    _ = ∑ i ∈ S, z i := Finset.sum_congr rfl fun i hi => max_eq_left (hS i hi)

lemma bdD_eq_iUnion (D : ℝ) : bdD D = ⋃ P : Finset (Fin 3), bdP P D := by
  classical
  ext z
  constructor
  · intro hz
    rw [Set.mem_iUnion]
    let P : Finset (Fin 3) := Finset.univ.filter (fun i => 0 ≤ z i)
    have hPnn : ∀ i ∈ P, 0 ≤ z i := fun i hi => (Finset.mem_filter.mp hi).2
    have hCnp : ∀ i ∈ Pᶜ, z i ≤ 0 := by
      intro i hi
      have hnot : ¬ 0 ≤ z i := by
        intro h
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact le_of_not_ge hnot
    refine ⟨P, hPnn, hCnp, ?_, ?_⟩
    · rw [← sum_max_eq_sum_of_sign hPnn hCnp]
      exact hz.1
    · have h := sum_max_eq_sum_of_sign (S := Pᶜ) (z := fun i => -z i)
          (by intro i hi; linarith [hCnp i hi])
          (by
            intro i hi
            have hiP : i ∈ P := by simpa using hi
            linarith [hPnn i hiP])
      rw [← h]; exact hz.2
  · intro hz
    rw [Set.mem_iUnion] at hz
    obtain ⟨P, hPnn, hCnp, hPsum, hCsum⟩ := hz
    constructor
    · rw [sum_max_eq_sum_of_sign hPnn hCnp]
      exact hPsum
    · have h := sum_max_eq_sum_of_sign (S := Pᶜ) (z := fun i => -z i)
          (by intro i hi; linarith [hCnp i hi])
          (by
            intro i hi
            have hiP : i ∈ P := by simpa using hi
            linarith [hPnn i hiP])
      rw [h]; exact hCsum

lemma volume_coord_zero (i : Fin 3) : volume {z : E3 | z i = 0} = 0 := by
  classical
  have hset : {z : E3 | z i = 0} =
      Set.univ.pi (fun j : Fin 3 => if j = i then ({0} : Set ℝ) else univ) := by
    ext z
    constructor
    · intro hz j
      by_cases hj : j = i
      · subst hj; simpa using hz
      · simp [hj]
    · intro h
      have := h i
      simpa using this
  rw [hset, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma bdD_volume_eq_sum (D : ℝ) :
    volume (bdD D) = ∑ P : Finset (Fin 3), volume (bdP P D) := by
  classical
  rw [bdD_eq_iUnion]
  have h : volume (⋃ P ∈ (Finset.univ : Finset (Finset (Fin 3))), bdP P D)
      = ∑ P ∈ (Finset.univ : Finset (Finset (Fin 3))), volume (bdP P D) := by
    apply measure_biUnion_finset₀
    · intro P _ Q _ hPQ
      have hexi : ∃ i : Fin 3, (i ∈ P ∧ i ∉ Q) ∨ (i ∈ Q ∧ i ∉ P) := by
        by_contra h
        apply hPQ
        ext i
        constructor
        · intro hiP
          by_contra hiQ
          exact h ⟨i, Or.inl ⟨hiP, hiQ⟩⟩
        · intro hiQ
          by_contra hiP
          exact h ⟨i, Or.inr ⟨hiQ, hiP⟩⟩
      obtain ⟨i, hi | hi⟩ := hexi
      · have hsub : bdP P D ∩ bdP Q D ⊆ {z : E3 | z i = 0} := by
          intro z hz
          obtain ⟨hzP, hzQ⟩ := hz
          have h1 : 0 ≤ z i := hzP.1 i hi.1
          have h2 : z i ≤ 0 := hzQ.2.1 i (Finset.mem_compl.mpr hi.2)
          exact le_antisymm h2 h1
        show volume (bdP P D ∩ bdP Q D) = 0
        exact measure_mono_null hsub (volume_coord_zero i)
      · have hsub : bdP P D ∩ bdP Q D ⊆ {z : E3 | z i = 0} := by
          intro z hz
          obtain ⟨hzP, hzQ⟩ := hz
          have h1 : 0 ≤ z i := hzQ.1 i hi.1
          have h2 : z i ≤ 0 := hzP.2.1 i (Finset.mem_compl.mpr hi.2)
          exact le_antisymm h2 h1
        show volume (bdP P D ∩ bdP Q D) = 0
        exact measure_mono_null hsub (volume_coord_zero i)
    · intro P _
      exact (bdP_measurable P D).nullMeasurableSet
  have hset : (⋃ P : Finset (Fin 3), bdP P D)
      = ⋃ P ∈ (Finset.univ : Finset (Finset (Fin 3))), bdP P D := by simp
  rw [hset, h]

lemma sum_bdP_volume (D : ℝ) (hD : 0 ≤ D) :
    (∑ P : Finset (Fin 3), volume (bdP P D)) = ENNReal.ofReal (10 / 3 * D ^ 3) := by
  classical
  let f : ℕ → ℝ := fun k => (D ^ k / ((Nat.factorial k : ℕ) : ℝ)) *
      (D ^ (3 - k) / ((Nat.factorial (3 - k) : ℕ) : ℝ))
  have hnonneg : ∀ P : Finset (Fin 3), 0 ≤ f P.card := by
    intro P; apply mul_nonneg <;> positivity
  have hsum : (∑ P : Finset (Fin 3), volume (bdP P D))
      = ∑ P : Finset (Fin 3), ENNReal.ofReal (f P.card) := by
    apply Finset.sum_congr rfl
    intro P _
    simpa [f] using bdP_volume P hD
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun P _ => hnonneg P)]
  congr 1
  have hmap : ∀ P ∈ (Finset.univ : Finset (Finset (Fin 3))), P.card ∈ Finset.range 4 := by
    intro P _
    rw [Finset.mem_range]
    have hle : P.card ≤ 3 := by
      have h := Finset.card_le_card (Finset.subset_univ P)
      simpa using h
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Finset (Fin 3))))
    (t := Finset.range 4) (g := fun P : Finset (Fin 3) => P.card) (f := f) hmap
  rw [← hfib]
  have hfiber : ∀ j ∈ Finset.range 4,
      (∑ P ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun P => P.card = j), f j)
        = (Nat.choose 3 j : ℝ) * f j := by
    intro j hj
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardf : ((Finset.univ : Finset (Finset (Fin 3))).filter
        (fun P => P.card = j)).card = Nat.choose 3 j := by
      have hset : (Finset.univ : Finset (Finset (Fin 3))).filter (fun P => P.card = j)
          = Finset.powersetCard j (Finset.univ : Finset (Fin 3)) := by
        ext P; simp [Finset.mem_powersetCard]
      rw [hset, Finset.card_powersetCard]
      simp
    rw [hcardf]
  rw [Finset.sum_congr rfl hfiber]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [f, Nat.choose, Nat.factorial]
  ring

lemma bdD_volume (D : ℝ) (hD : 0 ≤ D) :
    volume (bdD D) = ENNReal.ofReal (10 / 3 * D ^ 3) := by
  rw [bdD_volume_eq_sum]
  exact sum_bdP_volume D hD

end

end SimplexVol
