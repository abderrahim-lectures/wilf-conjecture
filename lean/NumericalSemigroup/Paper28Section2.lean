import NumericalSemigroup.Basic

/-!
# Paper 28, Section 2 foundation layer (direct `NS` proofs)

Self-contained development on `NumericalSemigroup.Basic` of the recalled
identities of Paper 28, Section 2.
-/

namespace Paper28Section2

open NumericalSemigroup

/-- Level index `⌊(x + ρ) / m⌋` of an integer `x`. -/
noncomputable def levelOf (S : NumericalSemigroup.NS) (x : ℕ) : ℕ :=
  (x + S.rho) / S.mult

/-- `inLevel j x` is exactly `levelOf S x = j`. -/
lemma inLevel_iff_levelOf (S : NumericalSemigroup.NS) (j x : ℕ) :
    S.inLevel j x ↔ levelOf S x = j := by
  unfold NumericalSemigroup.NS.inLevel levelOf
  have hm : 0 < S.mult := S.mult_pos
  have hlo : j * S.mult - S.rho ≤ x ↔ j * S.mult ≤ x + S.rho :=
    Nat.sub_le_iff_le_add
  have hhi : x < (j + 1) * S.mult - S.rho ↔ x + S.rho < (j + 1) * S.mult :=
    Nat.lt_sub_iff_add_lt
  rw [hlo, hhi]
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : j ≤ (x + S.rho) / S.mult := (Nat.le_div_iff_mul_le hm).2 h1
    have a2 : (x + S.rho) / S.mult < j + 1 := (Nat.div_lt_iff_lt_mul hm).2 h2
    omega
  · intro heq
    constructor
    · exact (Nat.le_div_iff_mul_le hm).1 (by omega)
    · exact (Nat.div_lt_iff_lt_mul hm).1 (by omega)

lemma levelOf_eq_of_inLevel (S : NumericalSemigroup.NS) {j x : ℕ}
    (h : S.inLevel j x) : levelOf S x = j :=
  (inLevel_iff_levelOf S j x).mp h

/-- Every Apéry element lies in a unique level `j ≤ q`. -/
lemma exists_level_of_apery {S : NumericalSemigroup.NS} {x : ℕ}
    (hx : x ∈ S.apery) : ∃ j ≤ S.q, S.inLevel j x := by
  refine ⟨levelOf S x, ?_, (inLevel_iff_levelOf S (levelOf S x) x).mpr rfl⟩
  unfold levelOf
  have hxle : x ≤ S.frob + S.mult := S.apery_le_frob_add_mult hx
  have hm := S.mult_pos
  have hq : S.q * S.mult = S.conductor + S.rho := S.conductor_add_rho.symm
  have hlt : x + S.rho < (S.q + 1) * S.mult := by
    have h1 : x + S.rho ≤ S.frob + S.mult + S.rho := by omega
    have h2 : S.frob + S.mult + S.rho = (S.q + 1) * S.mult - 1 := by
      have h3 : S.q * S.mult = (S.frob + 1) + S.rho := by
        simpa [NumericalSemigroup.NS.conductor] using hq
      have h4 : (S.q + 1) * S.mult = S.frob + 1 + S.rho + S.mult := by
        rw [Nat.succ_mul, h3]
      omega
    omega
  have := (Nat.div_lt_iff_lt_mul hm).2 hlt
  omega

lemma Xlevel_disjoint (S : NumericalSemigroup.NS) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (S.Xlevel i) (S.Xlevel j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have h1 : levelOf S x = i :=
    (inLevel_iff_levelOf S i x).mp ((S.mem_Xlevel).mp hxi).2
  have h2 : levelOf S x = j :=
    (inLevel_iff_levelOf S j x).mp ((S.mem_Xlevel).mp hxj).2
  exact hij (h1.symm.trans h2)

/-- The Apéry set is the disjoint union of the level pieces `X_0, ..., X_q`. -/
lemma apery_eq_biUnion_Xlevel (S : NumericalSemigroup.NS) :
    S.apery = (Finset.range (S.q + 1)).biUnion (fun j => S.Xlevel j) := by
  classical
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    obtain ⟨j, hjq, hlev⟩ := exists_level_of_apery hx
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjq),
      (S.mem_Xlevel).mpr ⟨hx, hlev⟩⟩
  · rintro ⟨j, -, hxj⟩
    exact ((S.mem_Xlevel).mp hxj).1

lemma card_apery_eq_sum_Xlevel (S : NumericalSemigroup.NS) :
    S.apery.card = ∑ j ∈ Finset.range (S.q + 1), (S.Xlevel j).card := by
  classical
  rw [apery_eq_biUnion_Xlevel]
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact Xlevel_disjoint S hij

/-- The level-zero Apéry piece consists only of `0`. -/
lemma Xlevel_zero_eq_singleton (S : NumericalSemigroup.NS) :
    S.Xlevel 0 = {0} := by
  classical
  ext x
  rw [Finset.mem_singleton, S.mem_Xlevel]
  constructor
  · rintro ⟨hxap, hxlev⟩
    have hxS : x ∈ S := ((S.mem_apery).mp hxap).1
    have hxlt : x < S.mult - S.rho := by
      have := hxlev.2
      simpa using this
    have hrho := S.rho_lt_mult
    have hxm : x < S.mult := by omega
    exact S.eq_zero_of_mem_lt_mult hxS hxm
  · rintro rfl
    refine ⟨(S.mem_apery).mpr (S.isApery_zero), ?_⟩
    unfold NumericalSemigroup.NS.inLevel
    have hrho := S.rho_lt_mult
    omega

/-- `α_0 = 1`. -/
lemma alpha_zero (S : NumericalSemigroup.NS) (hq : 1 ≤ S.q) : S.alpha 0 = 1 := by
  unfold NumericalSemigroup.NS.alpha
  rw [if_pos (by omega : 0 < S.q)]
  rw [Xlevel_zero_eq_singleton, Finset.card_singleton]

/-- Uniqueness of the Apéry decomposition `a + k m`. -/
lemma apery_decomp_eq {S : NumericalSemigroup.NS} {a a' k k' : ℕ}
    (ha : a ∈ S.apery) (ha' : a' ∈ S.apery)
    (h : a + k * S.mult = a' + k' * S.mult) : a = a' ∧ k = k' := by
  have hmod : a % S.mult = a' % S.mult := by
    have h1 : (a + k * S.mult) % S.mult = a % S.mult := by
      rw [Nat.add_mul_mod_self_right]
    have h2 : (a' + k' * S.mult) % S.mult = a' % S.mult := by
      rw [Nat.add_mul_mod_self_right]
    rw [h] at h1
    exact h1.symm.trans h2
  have haeq : a = a' := by
    have h1 := S.eq_aperyRep_of_mem_apery ha
    have h2 := S.eq_aperyRep_of_mem_apery ha'
    have hres : (⟨a % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
        ⟨a' % S.mult, Nat.mod_lt _ S.mult_pos⟩ := Fin.ext hmod
    calc a = S.aperyRep ⟨a % S.mult, Nat.mod_lt _ S.mult_pos⟩ := h1
      _ = S.aperyRep ⟨a' % S.mult, Nat.mod_lt _ S.mult_pos⟩ := by rw [hres]
      _ = a' := h2.symm
  have hkeq : k = k' := by
    subst haeq
    have h2 : a + k * S.mult = a + k' * S.mult := h
    have h3 : k * S.mult = k' * S.mult := Nat.add_left_cancel h2
    exact Nat.eq_of_mul_eq_mul_right S.mult_pos h3
  exact ⟨haeq, hkeq⟩

/-- Existence of the Apéry decomposition `x = a + k m` for `x ∈ S`. -/
lemma exists_apery_decomp {S : NumericalSemigroup.NS} {x : ℕ}
    (hx : x ∈ S) : ∃ a k : ℕ, a ∈ S.apery ∧ x = a + k * S.mult := by
  classical
  let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  let a := S.aperyRep r
  have haap : a ∈ S.apery := (S.mem_apery).mpr (S.aperyRep_apery r)
  have hle : a ≤ x := S.aperyRep_le r hx (by rfl)
  have hmod : a % S.mult = x % S.mult := by
    simpa [a, r] using S.aperyRep_mod r
  have hdvd : S.mult ∣ x - a :=
    (Nat.modEq_iff_dvd' hle).1 (show a ≡ x [MOD S.mult] from hmod)
  let k := (x - a) / S.mult
  have hk : k * S.mult = x - a := Nat.div_mul_cancel hdvd
  have hxeq : x = a + k * S.mult := by
    calc x = (x - a) + a := (Nat.sub_add_cancel hle).symm
      _ = k * S.mult + a := by rw [hk]
      _ = a + k * S.mult := Nat.add_comm _ _
  exact ⟨a, k, haap, hxeq⟩

lemma levelOf_add_mul (S : NumericalSemigroup.NS) (a k : ℕ) :
    levelOf S (a + k * S.mult) = levelOf S a + k := by
  unfold levelOf
  have hm := S.mult_pos
  have h1 : a + k * S.mult + S.rho = (a + S.rho) + S.mult * k := by
    rw [Nat.mul_comm]; ring
  rw [h1]
  exact Nat.add_mul_div_left (a + S.rho) k hm

/-- The weighted counting identity `|L| = ∑_{a∈Ap} (q - level a)`. -/
lemma card_L_eq_sum_apery_weights (S : NumericalSemigroup.NS) :
    S.L.card = ∑ a ∈ S.apery, (S.q - levelOf S a) := by
  classical
  let P : Finset (Σ _ : ℕ, ℕ) :=
    Finset.sigma S.apery (fun a => Finset.range (S.q - levelOf S a))
  have hPcard : P.card = ∑ a ∈ S.apery, (S.q - levelOf S a) := by
    simp [P]
  rw [← hPcard]
  have hmaps : ∀ p ∈ P, p.2 < S.q - levelOf S p.1 := by
    intro p hp
    exact Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
  have hmemL : ∀ p ∈ P, p.1 + p.2 * S.mult ∈ S.L := by
    intro p hp
    have hpa : p.1 ∈ S.apery := (Finset.mem_sigma.mp hp).1
    have hk : p.2 < S.q - levelOf S p.1 := hmaps p hp
    have hpS : p.1 ∈ S := ((S.mem_apery).mp hpa).1
    have hmemS : p.1 + p.2 * S.mult ∈ S :=
      S.add_mem hpS (S.mul_mult_mem p.2)
    have hlev : levelOf S (p.1 + p.2 * S.mult) = levelOf S p.1 + p.2 :=
      levelOf_add_mul S p.1 p.2
    have hltlev : levelOf S (p.1 + p.2 * S.mult) < S.q := by omega
    have hltc : p.1 + p.2 * S.mult < S.conductor := by
      have hcons := S.conductor_eq_q_mul_sub_rho
      have hin := (inLevel_iff_levelOf S (levelOf S (p.1 + p.2 * S.mult))
        (p.1 + p.2 * S.mult)).mpr rfl
      have hup := hin.2
      have hle : (levelOf S (p.1 + p.2 * S.mult) + 1) * S.mult - S.rho ≤
          S.q * S.mult - S.rho :=
        Nat.sub_le_sub_right
          (Nat.mul_le_mul_right S.mult (Nat.succ_le_of_lt hltlev)) S.rho
      exact lt_of_lt_of_le hup (by rw [hcons]; exact hle)
    exact (S.mem_L).mpr ⟨hmemS, hltc⟩
  symm
  refine Finset.card_bij (s := P) (t := S.L)
    (fun p _ => p.1 + p.2 * S.mult) ?_ ?_ ?_
  · intro p hp
    exact hmemL p hp
  · intro p hp q hq heq
    rcases p with ⟨a, k⟩
    rcases q with ⟨a', k'⟩
    simp only at hp hq heq
    have hpa : a ∈ S.apery := (Finset.mem_sigma.mp hp).1
    have hqa : a' ∈ S.apery := (Finset.mem_sigma.mp hq).1
    obtain ⟨haeq, hkeq⟩ := apery_decomp_eq (S := S) hpa hqa heq
    subst haeq
    subst hkeq
    rfl
  · intro x hx
    have hxS : x ∈ S := ((S.mem_L).mp hx).1
    obtain ⟨a, k, haap, hxeq⟩ := exists_apery_decomp (S := S) hxS
    refine ⟨⟨a, k⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨haap, Finset.mem_range.mpr ?_⟩
      have hxlt : x < S.conductor := ((S.mem_L).mp hx).2
      have hlevelx : levelOf S x = levelOf S a + k := by
        rw [hxeq]; exact levelOf_add_mul S a k
      have hlevelx_lt : levelOf S x < S.q := by
        have hcons := S.conductor_eq_q_mul_sub_rho
        have hlow : levelOf S x * S.mult - S.rho ≤ x :=
          ((inLevel_iff_levelOf S (levelOf S x) x).mpr rfl).1
        by_contra hge
        have hqle : S.q ≤ levelOf S x := Nat.le_of_not_gt hge
        have hle : S.q * S.mult - S.rho ≤ levelOf S x * S.mult - S.rho :=
          Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult hqle) S.rho
        omega
      change k < S.q - levelOf S a
      omega
    · exact hxeq.symm

end Paper28Section2

namespace Paper28Section2

open NumericalSemigroup

/-- `|L| = ∑_{i=0}^{q-1} (q - i) α_i` (valid for every numerical semigroup). -/
lemma card_L_eq_sum_alpha (S : NumericalSemigroup.NS) :
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
  classical
  have h1 : S.L.card = ∑ a ∈ S.apery, (S.q - levelOf S a) :=
    card_L_eq_sum_apery_weights S
  have h2 : ∑ a ∈ S.apery, (S.q - levelOf S a) =
      ∑ a ∈ (Finset.range (S.q + 1)).biUnion (fun j => S.Xlevel j),
        (S.q - levelOf S a) := by rw [apery_eq_biUnion_Xlevel]
  have h3 : ∑ a ∈ (Finset.range (S.q + 1)).biUnion (fun j => S.Xlevel j),
        (S.q - levelOf S a) =
      ∑ i ∈ Finset.range (S.q + 1), ∑ a ∈ S.Xlevel i, (S.q - levelOf S a) := by
    rw [Finset.sum_biUnion]
    intro i _ j _ hij
    exact Xlevel_disjoint S hij
  have h4 : ∀ i ∈ Finset.range (S.q + 1),
      ∑ a ∈ S.Xlevel i, (S.q - levelOf S a) =
        (S.q - i) * (S.Xlevel i).card := by
    intro i hi
    have hlev : ∀ a ∈ S.Xlevel i, levelOf S a = i := by
      intro a ha
      exact (inLevel_iff_levelOf S i a).mp ((S.mem_Xlevel).mp ha).2
    have : ∑ a ∈ S.Xlevel i, (S.q - levelOf S a) =
        ∑ a ∈ S.Xlevel i, (S.q - i) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hlev a ha]
    rw [this, Finset.sum_const]
    simp [Nat.mul_comm]
  have h5 : ∑ i ∈ Finset.range (S.q + 1), (S.q - i) * (S.Xlevel i).card =
      ∑ i ∈ Finset.range S.q, (S.q - i) * (S.Xlevel i).card := by
    rw [Finset.sum_range_succ]
    simp
  have h6 : ∑ i ∈ Finset.range S.q, (S.q - i) * (S.Xlevel i).card =
      ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i < S.q := Finset.mem_range.mp hi
    unfold NumericalSemigroup.NS.alpha
    rw [if_pos hiq]
  exact h1.trans (h2.trans (h3.trans (by rw [Finset.sum_congr rfl h4, h5, h6])))

/-- Under `q ≥ 2`, every primitive in level `q` is an Apéry element. -/
lemma Plevel_q_subset_apery (S : NumericalSemigroup.NS) (hq : 2 ≤ S.q) :
    S.Plevel S.q ⊆ S.apery := by
  intro x hx
  obtain ⟨hxS, hxlev, hxprim⟩ := (S.mem_Plevel).mp hx
  have hlow : S.q * S.mult - S.rho ≤ x := hxlev.1
  have hc_eq : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
  have hlt1 : S.mult + S.rho < 2 * S.mult := by
    have := S.rho_lt_mult; omega
  have hle2 : 2 * S.mult ≤ S.q * S.mult := by
    have := Nat.mul_le_mul_right S.mult hq
    simpa [two_mul] using this
  have hlt : S.mult < S.conductor := by
    rw [hc_eq, Nat.lt_sub_iff_add_lt]
    omega
  have hxgt : S.mult < x := by omega
  refine (S.mem_apery).mpr ⟨hxS, Or.inr ?_⟩
  intro hsub
  have hposxm : 0 < x - S.mult := by omega
  have heq : x = S.mult + (x - S.mult) := by omega
  have hxprim' : S.IsPrimitive x := (S.mem_primitives).mp hxprim
  exact hxprim'.2.2 S.mult (x - S.mult) S.mult_mem hsub S.mult_pos hposxm heq

/-- Under `q ≥ 2`, the primitive part of `X_q` is `P_q`. -/
lemma Plevel_q_eq_Xlevel_q_filter (S : NumericalSemigroup.NS) (hq : 2 ≤ S.q) :
    S.Plevel S.q = (S.Xlevel S.q).filter (fun x => x ∈ S.primitives) := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Plevel).mp hx
    rw [Finset.mem_filter]
    exact ⟨(S.mem_Xlevel).mpr
      ⟨Plevel_q_subset_apery S hq (S.mem_Plevel.mpr hx'), hx'.2.1⟩, hx'.2.2⟩
  · intro hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxX, hxprim⟩ := hx
    have hxX' := (S.mem_Xlevel).mp hxX
    exact (S.mem_Plevel).mpr
      ⟨((S.mem_apery).mp hxX'.1).1, hxX'.2, hxprim⟩

lemma card_Xlevel_q_eq_p_add_XqMinusP (S : NumericalSemigroup.NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card = S.p S.q + S.XqMinusP.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel S.q) (p := fun x => x ∈ S.primitives)
  rw [← Plevel_q_eq_Xlevel_q_filter S hq] at h
  have hnot : (S.Xlevel S.q).filter (fun x => ¬ x ∈ S.primitives) =
      S.XqMinusP := rfl
  rw [hnot] at h
  exact h.symm

/-- Proposition 4.5(4) (`q ≥ 2`): `d_q = ∑_{i=0}^q α_i`. -/
lemma dq_eq_sum_alpha (S : NumericalSemigroup.NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i := by
  have hpart := card_apery_eq_sum_Xlevel S
  rw [S.apery_card] at hpart
  rw [Finset.sum_range_succ] at hpart
  have hXq := card_Xlevel_q_eq_p_add_XqMinusP S hq
  have hsum_lt : (∑ i ∈ Finset.range S.q, (S.Xlevel i).card) =
      ∑ i ∈ Finset.range S.q, S.alpha i := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold NumericalSemigroup.NS.alpha
    rw [if_pos (Finset.mem_range.mp hi)]
  rw [hsum_lt] at hpart
  have halphaq : S.alpha S.q = S.XqMinusP.card := by
    unfold NumericalSemigroup.NS.alpha
    rw [if_neg (lt_irrefl _), if_pos rfl]
  rw [Finset.sum_range_succ, halphaq]
  have hpq := S.p_q_add_dq
  omega

/-- `q ≤ |L|`, from `|L| = ∑ (q-i) α_i` and `α_0 = 1`. -/
lemma q_le_L_card (S : NumericalSemigroup.NS) : S.q ≤ S.L.card := by
  have hqpos := S.q_pos
  have h := card_L_eq_sum_alpha S
  have h0 := alpha_zero S (by omega)
  rw [h]
  have hmem : 0 ∈ Finset.range S.q := Finset.mem_range.mpr hqpos
  have hnonneg : ∀ i ∈ Finset.range S.q, 0 ≤ (S.q - i) * S.alpha i :=
    fun _ _ => Nat.zero_le _
  have hle := Finset.single_le_sum
    (f := fun i => (S.q - i) * S.alpha i) hnonneg hmem
  simpa [h0] using hle

/-- Proposition 22 (`W = W₀ + p_q(|L| - q)`), already `NS.wilf_eq_pq_add_W0`. -/
lemma prop22 (S : NumericalSemigroup.NS) :
    S.W = (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) + S.W0 :=
  S.wilf_eq_pq_add_W0

/-- The completion identity `q W = |L| W₀ - (|L| - q)(n |L| - c)`. -/
theorem completion_identity (S : NumericalSemigroup.NS) :
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have hW := S.wilf_eq_pq_add_W0
  have hpq : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
    exact_mod_cast S.p_q_add_dq
  have hrho : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  have hrho' : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.p S.q : ℤ) + (S.q : ℤ) * (S.dq : ℤ) := by
    calc
      (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := hrho
      _ = (S.q : ℤ) * ((S.p S.q : ℤ) + (S.dq : ℤ)) := by rw [← hpq]
      _ = (S.q : ℤ) * (S.p S.q : ℤ) + (S.q : ℤ) * (S.dq : ℤ) := by ring
  have hc : (S.conductor : ℤ) =
      (S.q : ℤ) * (S.p S.q : ℤ) + (S.q : ℤ) * (S.dq : ℤ) - (S.rho : ℤ) := by
    linarith
  unfold NumericalSemigroup.NS.W0 at hW ⊢
  rw [hW, hc]
  ring

/-- The completion inequality is equivalent to `W ≥ 0`. -/
theorem completion_inequality_iff (S : NumericalSemigroup.NS) :
    ((S.L.card : ℤ) * S.W0 ≥
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ))) ↔
      0 ≤ S.W := by
  have hid := completion_identity S
  have hqpos : (0 : ℤ) < (S.q : ℤ) := by exact_mod_cast S.q_pos
  constructor
  · intro hle
    have hnonneg : 0 ≤ (S.q : ℤ) * S.W := by linarith
    by_contra hneg
    have hWneg : S.W < 0 := lt_of_not_ge hneg
    have hprod : (S.q : ℤ) * S.W < 0 := mul_neg_of_pos_of_neg hqpos hWneg
    linarith
  · intro hW
    have hprod : 0 ≤ (S.q : ℤ) * S.W := mul_nonneg (le_of_lt hqpos) hW
    linarith

end Paper28Section2

namespace Paper28Section2

open NumericalSemigroup

/-- The multiplicity never exceeds the conductor. -/
lemma mult_le_conductor (S : NumericalSemigroup.NS) : S.mult ≤ S.conductor := by
  by_contra h
  have hlt : S.conductor < S.mult := Nat.lt_of_not_ge h
  have hmem : S.conductor ∈ S := S.conductor_mem
  have hpos : 0 < S.conductor := S.conductor_pos
  have := S.mult_le hmem hpos
  omega

/-- If `q = 1`, then `c = m` and `ρ = 0`. -/
lemma q_eq_one_characterization (S : NumericalSemigroup.NS) (hq : S.q = 1) :
    S.conductor = S.mult ∧ S.rho = 0 := by
  have hcon := S.conductor_eq_q_mul_sub_rho
  rw [hq] at hcon
  simp only [one_mul] at hcon
  have hcge := mult_le_conductor S
  have hrho := S.rho_lt_mult
  constructor <;> omega

/-- When `q = 1`, every element of the last level is primitive. -/
lemma primitive_of_mem_level_one (S : NumericalSemigroup.NS) (hq : S.q = 1)
    {x : ℕ} (hx : x ∈ S.levelFinset 1) : x ∈ S.primitives := by
  obtain ⟨hc, hrho⟩ := q_eq_one_characterization S hq
  have hmem := (S.mem_levelFinset).mp hx
  obtain ⟨hxS, hxlev⟩ := hmem
  have hxlt : x < 2 * S.mult := by
    have h2 := hxlev.2
    rw [hrho] at h2
    have : (1 + 1) * S.mult = 2 * S.mult := by ring
    simpa [this, Nat.sub_zero] using h2
  have hxge : S.mult ≤ x := by
    have hlow := hxlev.1
    rw [hrho] at hlow
    simpa using hlow
  rw [S.mem_primitives]
  refine ⟨hxS, by omega, ?_⟩
  intro y z hy hz hyp hzp heq
  have hyge : S.mult ≤ y := S.mult_le hy hyp
  have hzge : S.mult ≤ z := S.mult_le hz hzp
  omega

lemma dq_eq_zero_of_q_eq_one (S : NumericalSemigroup.NS) (hq : S.q = 1) :
    S.dq = 0 := by
  unfold NumericalSemigroup.NS.dq NumericalSemigroup.NS.Dq
  rw [Finset.card_eq_zero]
  ext x
  constructor
  · intro hx
    obtain ⟨hxlev, hxnot⟩ := Finset.mem_filter.mp hx
    rw [hq] at hxlev
    exact absurd (primitive_of_mem_level_one S hq hxlev) hxnot
  · intro hx
    exact absurd hx (Finset.notMem_empty x)

lemma XqMinusP_eq_empty_of_q_eq_one (S : NumericalSemigroup.NS) (hq : S.q = 1) :
    S.XqMinusP = ∅ := by
  unfold NumericalSemigroup.NS.XqMinusP
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, hxnot⟩ := Finset.mem_filter.mp hx
    have hxX' := (S.mem_Xlevel).mp hxX
    have hxS : x ∈ S := ((S.mem_apery).mp hxX'.1).1
    have hlev1 : S.inLevel 1 x := by simpa [hq] using hxX'.2
    have hlev : x ∈ S.levelFinset 1 :=
      (S.mem_levelFinset).mpr ⟨hxS, hlev1⟩
    exact absurd (primitive_of_mem_level_one S hq hlev) hxnot
  · intro hx
    exact absurd hx (Finset.notMem_empty x)

/-- **Counterexample to Proposition 4.5(4) at `q = 1`.**
For any numerical semigroup with `q = 1` (e.g. `S = {0} ∪ [m,∞)` with `m ≥ 2`),
`d_q = 0` while `∑_{i=0}^q α_i = 1`.  Hence the identity
`d_q = ∑_{i=0}^q α_i` requires `q ≥ 2`. -/
theorem prop45_dq_fails_q1 (S : NumericalSemigroup.NS) (hq : S.q = 1) :
    S.dq ≠ ∑ i ∈ Finset.range (S.q + 1), S.alpha i := by
  have hdq := dq_eq_zero_of_q_eq_one S hq
  have hα0 := alpha_zero S (by omega)
  have hα1 : S.alpha 1 = 0 := by
    unfold NumericalSemigroup.NS.alpha
    rw [if_neg (by omega : ¬ (1 < S.q))]
    rw [if_pos (by omega : 1 = S.q)]
    rw [XqMinusP_eq_empty_of_q_eq_one S hq, Finset.card_empty]
  have hsum : ∑ i ∈ Finset.range (S.q + 1), S.alpha i = 1 := by
    have h2 : S.q + 1 = 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_one, hα0, hα1]
  rw [hdq, hsum]
  norm_num

end Paper28Section2

/-! ## Axiom audit -/

#print axioms Paper28Section2.inLevel_iff_levelOf
#print axioms Paper28Section2.card_L_eq_sum_alpha
#print axioms Paper28Section2.dq_eq_sum_alpha
#print axioms Paper28Section2.q_le_L_card
#print axioms Paper28Section2.prop22
#print axioms Paper28Section2.completion_identity
#print axioms Paper28Section2.completion_inequality_iff
#print axioms Paper28Section2.prop45_dq_fails_q1
