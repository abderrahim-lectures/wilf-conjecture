import NumericalSemigroup.Depth5Bands
import NumericalSemigroup.NSBridge
import NumericalSemigroup.N2Semigroup
import NumericalSemigroup.N2PathTheorem

/-!
# Assembly of the concentrated `n = 2` Key Lemma

This file closes the formalization gap recorded in the previous swarm report:
the semigroup-to-path reduction and the path arithmetic are combined into a
single theorem over the project `NS` base.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace N2Assembly

open Section5 Depth5Bands N2Semigroup

variable {S : NS}

/-- The level of an Apéry element, as an explicit quotient. -/
noncomputable def levelOf (S : NS) (y : ℕ) : ℕ := (y + S.rho) / S.mult

lemma inLevel_levelOf {S : NS} {y : ℕ} (hy : y ∈ S.apery) :
    S.inLevel (levelOf S y) y := by
  have hm := S.mult_pos
  have hdiv := Nat.div_add_mod (y + S.rho) S.mult
  have hmod := Nat.mod_lt (y + S.rho) hm
  have hdiv' : levelOf S y * S.mult + (y + S.rho) % S.mult = y + S.rho := by
    simpa [levelOf, Nat.mul_comm] using hdiv
  have hlt : y < S.conductor + S.mult :=
    S.apery_lt_conductor_add_mult ((S.mem_apery).1 hy)
  have hjlt : levelOf S y < S.q + 1 := by
    unfold levelOf
    rw [Nat.div_lt_iff_lt_mul hm]
    have hup : S.conductor + S.mult + S.rho = (S.q + 1) * S.mult := by
      have h := S.q_succ_mul_sub_rho
      omega
    omega
  unfold NS.inLevel
  constructor
  · apply Nat.sub_le_iff_le_add.mpr
    omega
  · apply Nat.lt_sub_iff_add_lt.mpr
    have hmul : (levelOf S y + 1) * S.mult = levelOf S y * S.mult + S.mult := by
      ring
    omega

lemma inLevel_iff_levelOf {S : NS} {y j : ℕ} (hy : y ∈ S.apery) :
    S.inLevel j y ↔ j = levelOf S y := by
  constructor
  · intro h
    exact inLevel_unique h (inLevel_levelOf hy)
  · rintro rfl
    exact inLevel_levelOf hy

lemma mult_lt_of_mem_Xlevel_one {S : NS} {x : ℕ} (hx : x ∈ S.Xlevel 1) :
    S.mult < x := by
  have hge := Xlevel_ge_mult (by norm_num : 1 ≤ 1) hx
  have hne : x ≠ S.mult := by
    intro h
    exact mult_not_mem_Xlevel_one S (h ▸ hx)
  omega

lemma Xlevel_one_eq_singleton_of_card_two {S : NS}
    (hconc : S.Pleft = firstLevelPrims S) (hn : S.Pleft.card = 2) :
    ∃ x, S.Xlevel 1 = {x} := by
  have hcard := Pleft_card_eq hconc
  have hX1 : (S.Xlevel 1).card = 1 := by omega
  exact Finset.card_eq_one.mp hX1

/-- Multiples of the unique first-level Apéry element that remain Apéry. -/
noncomputable def apMultiples (S : NS) (x : ℕ) : Finset ℕ :=
  (Finset.range (S.q + 1)).filter (fun r => 1 ≤ r ∧ r * x ∈ S.apery)

lemma mem_apMultiples {S : NS} {x r : ℕ} :
    r ∈ apMultiples S x ↔ 1 ≤ r ∧ r ≤ S.q ∧ r * x ∈ S.apery := by
  unfold apMultiples
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩

lemma apMultiples_down {S : NS} {x : ℕ} (hxS : x ∈ S) {r : ℕ}
    (h : (r + 1) * x ∈ S.apery) : r * x ∈ S.apery := by
  rw [S.mem_apery] at h ⊢
  exact isApery_of_succ_mul hxS r h

lemma one_mem_apMultiples {S : NS} {x : ℕ} (hX1 : S.Xlevel 1 = {x})
    (hq : 1 ≤ S.q) : 1 ∈ apMultiples S x := by
  rw [mem_apMultiples]
  refine ⟨le_rfl, by omega, ?_⟩
  have hxX1 : x ∈ S.Xlevel 1 := by rw [hX1]; simp
  simpa [S.mem_apery] using Xlevel_isApery hxX1

lemma mem_apMultiples_iff_le {S : NS} {x K : ℕ} (hxS : x ∈ S)
    (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K) :
    ∀ r, r ∈ apMultiples S x ↔ 1 ≤ r ∧ r ≤ K := by
  intro r
  constructor
  · intro hr
    exact ⟨(mem_apMultiples.mp hr).1, hKmax r hr⟩
  · rintro ⟨hr1, hrK⟩
    have hstep : ∀ d, ∀ r, K - r = d → 1 ≤ r → r ≤ K → r ∈ apMultiples S x := by
      intro d
      induction d with
      | zero =>
        intro r hd hr1 hrK
        have hrK' : r = K := by omega
        subst hrK'
        exact hKmem
      | succ d ih =>
        intro r hd hr1 hrK
        have hlt : r < K := by omega
        have hd' : K - (r + 1) = d := by omega
        have hmem_succ : (r + 1) ∈ apMultiples S x :=
          ih (r + 1) hd' (by omega) (by omega)
        have hsuccApery : (r + 1) * x ∈ S.apery :=
          (mem_apMultiples.mp hmem_succ).2.2
        have hrApery : r * x ∈ S.apery := apMultiples_down hxS hsuccApery
        have hbound := (mem_apMultiples.mp hmem_succ).2.1
        rw [mem_apMultiples]
        exact ⟨hr1, by omega, hrApery⟩
    exact hstep (K - r) r rfl hr1 hrK

/-- The level function on the Apéry multiples `r*x`, extended by `0`. -/
noncomputable def pathLevel (S : NS) (x K r : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ K then levelOf S (r * x) else 0

lemma inLevel_pathLevel {S : NS} {x K : ℕ} (hxS : x ∈ S)
    (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    S.inLevel (pathLevel S x K r) (r * x) := by
  have hmem : r ∈ apMultiples S x :=
    (mem_apMultiples_iff_le hxS hKmem hKmax r).2 ⟨hr1, hrK⟩
  have hA : r * x ∈ S.apery := (mem_apMultiples.mp hmem).2.2
  unfold pathLevel
  rw [if_pos ⟨hr1, hrK⟩]
  exact inLevel_levelOf hA

lemma one_le_pathLevel {S : NS} {x K : ℕ} (hxS : x ∈ S)
    (hmx : S.mult ≤ x)
    (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    1 ≤ pathLevel S x K r := by
  have hm := S.mult_pos
  unfold pathLevel
  rw [if_pos ⟨hr1, hrK⟩]
  unfold levelOf
  rw [Nat.le_div_iff_mul_le hm]
  have hxle : x ≤ r * x := by
    have : 1 * x ≤ r * x := Nat.mul_le_mul_right x hr1
    simpa using this
  omega

lemma pathLevel_one {S : NS} {x K : ℕ} (hX1 : S.Xlevel 1 = {x})
    (hK1 : 1 ≤ K) : pathLevel S x K 1 = 1 := by
  unfold pathLevel
  rw [if_pos ⟨le_rfl, hK1⟩]
  have hxX1 : x ∈ S.Xlevel 1 := by rw [hX1]; simp
  have hlev : S.inLevel 1 x := ((S.mem_Xlevel).1 hxX1).2
  have hAp : x ∈ S.apery := ((S.mem_Xlevel).1 hxX1).1
  have h1 : (1 : ℕ) * x = x := Nat.one_mul x
  rw [h1]
  exact ((inLevel_iff_levelOf hAp).1 hlev).symm

lemma pathLevel_succ_ge {S : NS} {x K : ℕ} (hX1 : S.Xlevel 1 = {x})
    (hxS : x ∈ S) (hmx : S.mult ≤ x)
    (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r < K) :
    pathLevel S x K r + 1 ≤ pathLevel S x K (r + 1) := by
  have hxX1 : x ∈ S.Xlevel 1 := by rw [hX1]; simp
  have hxlev : S.inLevel 1 x := ((S.mem_Xlevel).1 hxX1).2
  have hmxlt : S.mult < x := mult_lt_of_mem_Xlevel_one hxX1
  have hz : S.inLevel (pathLevel S x K r) (r * x) :=
    inLevel_pathLevel hxS hKmem hKmax hr1 (le_of_lt hrK)
  have ht : S.inLevel (pathLevel S x K (r + 1)) ((r + 1) * x) :=
    inLevel_pathLevel hxS hKmem hKmax (by omega) (by omega)
  have hu : 1 ≤ pathLevel S x K r :=
    one_le_pathLevel hxS hmx hKmem hKmax hr1 (le_of_lt hrK)
  have ht1 : 1 ≤ pathLevel S x K (r + 1) :=
    one_le_pathLevel hxS hmx hKmem hKmax (by omega) (by omega)
  have hsum : S.inLevel (pathLevel S x K (r + 1)) (r * x + x) := by
    have heq : r * x + x = (r + 1) * x := by ring
    rwa [heq]
  exact (level_add_first_step hu ht1 hz hxlev hmxlt hsum).1

lemma pathLevel_super {S : NS} {x K : ℕ}
    (hxS : x ∈ S) (hmx : S.mult ≤ x)
    (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {r s : ℕ} (hr1 : 1 ≤ r) (hs1 : 1 ≤ s) (hrsK : r + s ≤ K) :
    pathLevel S x K r + pathLevel S x K s ≤
      pathLevel S x K (r + s) + 1 := by
  have hrK : r ≤ K := by omega
  have hsK : s ≤ K := by omega
  have hz : S.inLevel (pathLevel S x K r) (r * x) :=
    inLevel_pathLevel hxS hKmem hKmax hr1 hrK
  have hy : S.inLevel (pathLevel S x K s) (s * x) :=
    inLevel_pathLevel hxS hKmem hKmax hs1 hsK
  have hu : 1 ≤ pathLevel S x K r :=
    one_le_pathLevel hxS hmx hKmem hKmax hr1 hrK
  have hv : 1 ≤ pathLevel S x K s :=
    one_le_pathLevel hxS hmx hKmem hKmax hs1 hsK
  have ht : 1 ≤ pathLevel S x K (r + s) :=
    one_le_pathLevel hxS hmx hKmem hKmax (by omega) hrsK
  have hsum : S.inLevel (pathLevel S x K (r + s)) (r * x + s * x) := by
    have heq : r * x + s * x = (r + s) * x := by ring
    rw [heq]
    exact inLevel_pathLevel hxS hKmem hKmax (by omega) hrsK
  exact (level_add_bounds hu hv ht hz hy hsum).1

lemma pathLevel_le_q {S : NS} {x K : ℕ}
    (hKmem : K ∈ apMultiples S x) :
    pathLevel S x K K ≤ S.q := by
  have hK1 : 1 ≤ K := (mem_apMultiples.mp hKmem).1
  have hKA : K * x ∈ S.apery := (mem_apMultiples.mp hKmem).2.2
  obtain ⟨j, hjq, hjl⟩ := exists_level_of_apery hKA
  have hjeq : j = levelOf S (K * x) := (inLevel_iff_levelOf hKA).1 hjl
  have hpath : pathLevel S x K K = levelOf S (K * x) := by
    unfold pathLevel
    rw [if_pos ⟨hK1, le_rfl⟩]
  omega

lemma pathLevel_mem_Icc {S : NS} {x K : ℕ} (hX1 : S.Xlevel 1 = {x})
    (hxS : x ∈ S) (hmx : S.mult ≤ x)
    (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {r : ℕ} (hr2 : 2 ≤ r) (hrK : r ≤ K) :
    2 ≤ pathLevel S x K r ∧ pathLevel S x K r ≤ S.q := by
  have hr1 : 1 ≤ r := by omega
  have hK1 : 1 ≤ K := (mem_apMultiples.mp hKmem).1
  have h1 : pathLevel S x K 1 = 1 := pathLevel_one hX1 hK1
  have hlo : ∀ t, 1 ≤ t → t < K → pathLevel S x K t + 1 ≤ pathLevel S x K (t + 1) :=
    fun t ht1 htK => pathLevel_succ_ge hX1 hxS hmx hKmem hKmax ht1 htK
  have hge : r ≤ pathLevel S x K r :=
    N2PathTheorem.level_ge (pathLevel S x K) K h1 hlo r hr1 hrK
  constructor
  · omega
  · have hA : r * x ∈ S.apery :=
      (mem_apMultiples.mp
        ((mem_apMultiples_iff_le hxS hKmem hKmax r).2 ⟨hr1, hrK⟩)).2.2
    obtain ⟨j, hjq, hjl⟩ := exists_level_of_apery hA
    have hjeq : j = levelOf S (r * x) := (inLevel_iff_levelOf hA).1 hjl
    have hpath : pathLevel S x K r = levelOf S (r * x) := by
      unfold pathLevel
      rw [if_pos ⟨hr1, hrK⟩]
    rw [hpath]
    omega


/-! ## Transport of Proposition 4.5 from the TauCeti base -/

lemma dq_eq_sum_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i := by
  have hq' : 2 ≤ TauCetiPath.q S.toAddSubmonoid := by
    rwa [NS.q_toAddSubmonoid]
  have h := TauCetiPath.proposition_4_5_dq S.toAddSubmonoid
    (NS.isNumericalSemigroup_toAddSubmonoid S) hq'
  rw [TauCetiPath.dqT_eq_dq, NS.dq_toAddSubmonoid S, NS.q_toAddSubmonoid] at h
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => NS.alpha_toAddSubmonoid S i)

lemma L_card_eq_sum_alpha (S : NS) (hq : 2 ≤ S.q) :
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
  have hq' : 2 ≤ TauCetiPath.q S.toAddSubmonoid := by
    rwa [NS.q_toAddSubmonoid]
  have h := TauCetiPath.proposition_4_5_L_card S.toAddSubmonoid
    (NS.isNumericalSemigroup_toAddSubmonoid S) hq'
  rw [NS.L_toAddSubmonoid S, NS.q_toAddSubmonoid] at h
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => by rw [NS.alpha_toAddSubmonoid S i])

lemma alpha_zero_NS (S : NS) (hq : 1 ≤ S.q) : S.alpha 0 = 1 := by
  have hq' : 1 ≤ TauCetiPath.q S.toAddSubmonoid := by
    rwa [NS.q_toAddSubmonoid]
  have h := TauCetiPath.alpha_zero S.toAddSubmonoid
    (NS.isNumericalSemigroup_toAddSubmonoid S) hq'
  rwa [NS.alpha_toAddSubmonoid S 0] at h

lemma alpha_one_eq (S : NS) (hconc : S.Pleft = firstLevelPrims S) (hq : 2 ≤ S.q) :
    S.alpha 1 = S.Pleft.card - 1 := by
  have hP := Pleft_card_eq hconc
  unfold NS.alpha
  rw [if_pos (by omega : 1 < S.q)]
  omega

/-- General concentrated `W₀ - ρ` expansion in the Apéry counts `α_j`. -/
theorem concentrated_W0_sub_rho (S : NS) (hq : 2 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) :
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      + ∑ j ∈ Finset.Icc 2 (S.q - 1),
          ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
            (S.alpha j : ℤ)
      - (S.q : ℤ) * (S.alpha S.q : ℤ) := by
  have hL := L_card_eq_sum_alpha S hq
  have hdq := dq_eq_sum_alpha S hq
  have h0 := alpha_zero_NS S (by omega)
  have h1 := alpha_one_eq S hconc hq
  have hP := Pleft_card_eq hconc
  have hP1 : 1 ≤ S.Pleft.card := by omega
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
  have hW : S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.q : ℤ) * (S.dq : ℤ) := by
    unfold NS.W0
    ring
  rw [hW, hLZ, hdqZ]
  let f : ℕ → ℤ := fun i =>
    ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) * (S.alpha i : ℤ)
  have hsplit_range : Finset.range S.q = Finset.range 2 ∪ Finset.Icc 2 (S.q - 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [Finset.mem_range, Finset.mem_Icc] at hi hi2
    omega
  have hsplit : (∑ i ∈ Finset.range S.q, f i)
      = f 0 + f 1 + ∑ j ∈ Finset.Icc 2 (S.q - 1), f j := by
    rw [hsplit_range, Finset.sum_union hdisj]
    have h2 : (∑ i ∈ Finset.range 2, f i) = f 0 + f 1 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ,
        Finset.sum_range_one]
    rw [h2]
  have h01 : f 0 + f 1 =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) := by
    dsimp [f]
    rw [h0, h1, Nat.cast_sub hP1]
    push_cast
    ring
  have hf_sum : (∑ i ∈ Finset.range S.q, f i) =
      (S.Pleft.card : ℤ) * (∑ i ∈ Finset.range S.q,
          ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
      - (S.q : ℤ) * (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    ring
  have hA := hf_sum
  have hB := hsplit
  have hC := h01
  simp only [f] at hA hB hC ⊢
  linarith


/-! ## Exact-stratum counts along the path -/

lemma not_primitive_of_mem_aperyLevel {S : NS} {j z : ℕ}
    (hconc : S.Pleft = firstLevelPrims S)
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q) (hz : z ∈ aperyLevel S j) :
    z ∉ S.primitives := by
  by_cases hjeq : j = S.q
  · subst j
    rw [mem_aperyLevel_q] at hz
    exact (Finset.mem_filter.mp hz).2
  · have hjlt : j < S.q := by omega
    have hzX : z ∈ S.Xlevel j := by rwa [mem_aperyLevel_of_lt hjlt] at hz
    intro hprim
    have hzlev : S.inLevel j z := ((S.mem_Xlevel).1 hzX).2
    have hzlt : z < S.conductor := by
      have hzu := Xlevel_lt_upper hzX
      have hcle : (j + 1) * S.mult - S.rho ≤ S.q * S.mult - S.rho :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right S.mult (by omega)) S.rho
      rw [S.conductor_eq_q_mul_sub_rho]
      omega
    have hzP : z ∈ S.Pleft := (S.mem_Pleft).2 ⟨hprim, hzlt⟩
    rw [hconc, firstLevelPrims, Finset.mem_insert] at hzP
    rcases hzP with hzm | hzX1
    · subst hzm
      exact not_isApery_mult S (Xlevel_isApery hzX)
    · have hlev1 : S.inLevel 1 z := ((S.mem_Xlevel).1 hzX1).2
      exact absurd (inLevel_unique hzlev hlev1) (by omega)

lemma mul_not_primitive {S : NS} {x r : ℕ} (hX1 : S.Xlevel 1 = {x})
    (hr : 2 ≤ r) : r * x ∉ S.primitives := by
  rw [S.mem_primitives]
  apply not_isPrimitive_of_sumExact (A := S.Xlevel 1)
  · intro a ha
    exact Xlevel_pos (by norm_num : 1 ≤ 1) ha
  · intro a ha
    exact Xlevel_mem_S ha
  · exact hr
  · rw [hX1]
    exact (mem_sumExact_singleton (x := x) (r := r) (ν := r * x)).2 rfl

lemma aperyLevel_eq_image_pathLevel {S : NS} {x K : ℕ}
    (hconc : S.Pleft = firstLevelPrims S) (hX1 : S.Xlevel 1 = {x})
    (hxS : x ∈ S) (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    aperyLevel S j =
      ((Finset.Icc 2 K).filter (fun r => pathLevel S x K r = j)).image
        (fun r => r * x) := by
  ext z
  constructor
  · intro hz
    have hzX : z ∈ S.Xlevel j := aperyLevel_subset_Xlevel S j hz
    have hzAp : z ∈ S.apery := ((S.mem_Xlevel).1 hzX).1
    have hnon : z ∉ S.primitives :=
      not_primitive_of_mem_aperyLevel hconc hj2 hjq hz
    obtain ⟨r, hr2, hrj, hzr⟩ :=
      exists_mul_of_Xlevel_one_singleton hconc hX1 hj2 hzX hnon
    have hrq : r ≤ S.q := le_trans hrj hjq
    have hrApery : r * x ∈ S.apery := by rw [← hzr]; exact hzAp
    have hrR : r ∈ apMultiples S x := by
      rw [mem_apMultiples]
      exact ⟨by omega, hrq, hrApery⟩
    have hrK : r ≤ K := hKmax r hrR
    refine Finset.mem_image.mpr ⟨r, ?_, hzr.symm⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨hr2, hrK⟩, ?_⟩
    have hpath : pathLevel S x K r = levelOf S (r * x) := by
      unfold pathLevel
      rw [if_pos ⟨by omega, hrK⟩]
    rw [hpath]
    have hzlev' : S.inLevel j (r * x) := by rw [← hzr]; exact ((S.mem_Xlevel).1 hzX).2
    exact ((inLevel_iff_levelOf hrApery).1 hzlev').symm
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    obtain ⟨⟨hr2, hrK⟩, hpathj⟩ := hr
    have hrR : r ∈ apMultiples S x :=
      (mem_apMultiples_iff_le hxS hKmem hKmax r).2 ⟨by omega, hrK⟩
    have hrA : r * x ∈ S.apery := (mem_apMultiples.mp hrR).2.2
    have hlev : S.inLevel j (r * x) := by
      have hin := inLevel_pathLevel hxS hKmem hKmax (by omega : 1 ≤ r) hrK
      rwa [hpathj] at hin
    have hXlevel : r * x ∈ S.Xlevel j := (S.mem_Xlevel).2 ⟨hrA, hlev⟩
    by_cases hjq' : j = S.q
    · rw [hjq', mem_aperyLevel_q]
      have hXlevel' : r * x ∈ S.Xlevel S.q := by rwa [← hjq']
      exact Finset.mem_filter.mpr ⟨hXlevel', mul_not_primitive hX1 hr2⟩
    · have hjlt : j < S.q := by omega
      rwa [mem_aperyLevel_of_lt hjlt]

lemma alpha_eq_card_pathLevel {S : NS} {x K : ℕ}
    (hconc : S.Pleft = firstLevelPrims S) (hX1 : S.Xlevel 1 = {x})
    (hxS : x ∈ S) (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K)
    {j : ℕ} (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    S.alpha j = ((Finset.Icc 2 K).filter
      (fun r => pathLevel S x K r = j)).card := by
  have hcard : S.alpha j = (aperyLevel S j).card := by
    unfold NS.alpha
    rcases Nat.lt_or_ge j S.q with hlt | hge
    · rw [if_pos hlt]
      have hne : j ≠ S.q := by omega
      unfold aperyLevel
      rw [ite_eq_right hne]
    · have hjeq : j = S.q := by omega
      subst j
      rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
      simp [aperyLevel]
  rw [hcard, aperyLevel_eq_image_pathLevel hconc hX1 hxS hKmem hKmax hj2 hjq]
  rw [Finset.card_image_of_injective]
  intro r s hrs
  have hxX1 : x ∈ S.Xlevel 1 := by rw [hX1]; simp
  have hxpos : 0 < x := Xlevel_pos (by norm_num : 1 ≤ 1) hxX1
  have h' : x * r = x * s := by
    rw [Nat.mul_comm x r, Nat.mul_comm x s]
    exact hrs
  exact Nat.mul_left_cancel hxpos h'

lemma sum_card_fiber (A B : Finset ℕ) (φ : ℕ → ℕ) (c : ℕ → ℤ)
    (hφ : ∀ r ∈ B, φ r ∈ A) :
    (∑ j ∈ A, c j * ((B.filter (fun r => φ r = j)).card : ℤ))
      = ∑ r ∈ B, c (φ r) := by
  have h1 : ∀ j ∈ A, ((B.filter (fun r => φ r = j)).card : ℤ)
      = ∑ r ∈ B, (if φ r = j then (1 : ℤ) else 0) := by
    intro j hj
    have hnat : (B.filter (fun r => φ r = j)).card =
        ∑ r ∈ B, (if φ r = j then (1 : ℕ) else 0) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hnat]
    push_cast
    rfl
  calc
    (∑ j ∈ A, c j * ((B.filter (fun r => φ r = j)).card : ℤ))
        = ∑ j ∈ A, c j * (∑ r ∈ B, (if φ r = j then (1 : ℤ) else 0)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [h1 j hj]
    _ = ∑ j ∈ A, ∑ r ∈ B, c j * (if φ r = j then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
    _ = ∑ r ∈ B, ∑ j ∈ A, c j * (if φ r = j then (1 : ℤ) else 0) :=
          Finset.sum_comm
    _ = ∑ r ∈ B, c (φ r) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hmem : φ r ∈ A := hφ r hr
          rw [Finset.sum_eq_single (φ r)]
          · simp
          · intro j hj hjne
            have hne : ¬ (φ r = j) := fun h => hjne h.symm
            simp [hne]
          · intro hnot
            exact absurd hmem hnot

/-- The concentrated `W₀ - ρ` identity at `n = 2`, in path form. -/
theorem concentrated_n_two_W0_sub_rho {S : NS} {x K : ℕ}
    (hq : 4 ≤ S.q) (hconc : S.Pleft = firstLevelPrims S)
    (hn : S.Pleft.card = 2) (hX1 : S.Xlevel 1 = {x})
    (hxS : x ∈ S) (hKmem : K ∈ apMultiples S x)
    (hKmax : ∀ r ∈ apMultiples S x, r ≤ K) :
    S.W0 - (S.rho : ℤ) =
      2 * ((S.q : ℤ) - 1) +
        ∑ r ∈ Finset.Icc 2 K,
          ((S.q : ℤ) - 2 * (pathLevel S x K r : ℤ)) := by
  have hq2 : 2 ≤ S.q := by omega
  have hmain := concentrated_W0_sub_rho S hq2 hconc
  have hP := Pleft_card_eq hconc
  have hcardX1 : (S.Xlevel 1).card = 1 := by omega
  have hxX1 : x ∈ S.Xlevel 1 := by rw [hX1]; simp
  have hxpos : 0 < x := Xlevel_pos (by norm_num : 1 ≤ 1) hxX1
  have halpha0 := alpha_zero_NS S (by omega : 1 ≤ S.q)
  have halpha1 := alpha_one_eq S hconc hq2
  have halpha_q : S.alpha S.q =
      ((Finset.Icc 2 K).filter
        (fun r => pathLevel S x K r = S.q)).card :=
    alpha_eq_card_pathLevel hconc hX1 hxS hKmem hKmax (by omega) le_rfl
  -- rewrite the `Icc 2 (q-1)` sum plus the `q` term as an `Icc 2 q` sum
  have hIcc_split : Finset.Icc 2 S.q =
      Finset.Icc 2 (S.q - 1) ∪ {S.q} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (S.q - 1)) ({S.q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hi hj
    omega
  have hsum_q : (∑ j ∈ Finset.Icc 2 (S.q - 1),
        ((S.Pleft.card : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) *
          (S.alpha j : ℤ)) - (S.q : ℤ) * (S.alpha S.q : ℤ) =
      ∑ j ∈ Finset.Icc 2 S.q,
        (((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ)) := by
    have hnZ : (S.Pleft.card : ℤ) = 2 := by exact_mod_cast hn
    rw [hnZ]
    rw [hIcc_split, Finset.sum_union hdisj, Finset.sum_singleton]
    ring
  have hsum_path : (∑ j ∈ Finset.Icc 2 S.q,
        (((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ))) =
      ∑ r ∈ Finset.Icc 2 K,
        ((S.q : ℤ) - 2 * (pathLevel S x K r : ℤ)) := by
    have halpha : ∀ j ∈ Finset.Icc 2 S.q, S.alpha j =
        ((Finset.Icc 2 K).filter
          (fun r => pathLevel S x K r = j)).card := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact alpha_eq_card_pathLevel hconc hX1 hxS hKmem hKmax hj.1 hj.2
    have hstep : (∑ j ∈ Finset.Icc 2 S.q,
          (((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ))) =
        ∑ j ∈ Finset.Icc 2 S.q,
          ((S.q : ℤ) - 2 * (j : ℤ)) *
            (((Finset.Icc 2 K).filter
              (fun r => pathLevel S x K r = j)).card : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [halpha j hj]
      ring
    rw [hstep]
    have hφ : ∀ r ∈ Finset.Icc 2 K,
        pathLevel S x K r ∈ Finset.Icc 2 S.q := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have h := pathLevel_mem_Icc hX1 hxS (le_of_lt (mult_lt_of_mem_Xlevel_one hxX1))
        hKmem hKmax hr.1 hr.2
      exact Finset.mem_Icc.mpr h
    exact sum_card_fiber (Finset.Icc 2 S.q) (Finset.Icc 2 K)
      (fun r => pathLevel S x K r)
      (fun j => (S.q : ℤ) - 2 * (j : ℤ)) hφ
  have hnZ : (S.Pleft.card : ℤ) = 2 := by exact_mod_cast hn
  have hmain' := hmain
  rw [hnZ] at hmain'
  have hsum_q' := hsum_q
  rw [hnZ] at hsum_q'
  have hcombine : 2 * (2 - 1) * ((S.q : ℤ) - 1) +
        (∑ j ∈ Finset.Icc 2 (S.q - 1),
          ((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ))
        - (S.q : ℤ) * (S.alpha S.q : ℤ) =
      2 * ((S.q : ℤ) - 1) + ∑ r ∈ Finset.Icc 2 K,
          ((S.q : ℤ) - 2 * (pathLevel S x K r : ℤ)) := by
    calc 2 * (2 - 1) * ((S.q : ℤ) - 1) +
          (∑ j ∈ Finset.Icc 2 (S.q - 1),
            ((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ))
          - (S.q : ℤ) * (S.alpha S.q : ℤ)
        = 2 * ((S.q : ℤ) - 1) +
          ((∑ j ∈ Finset.Icc 2 (S.q - 1),
            ((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ))
            - (S.q : ℤ) * (S.alpha S.q : ℤ)) := by ring
      _ = 2 * ((S.q : ℤ) - 1) +
          (∑ j ∈ Finset.Icc 2 S.q,
            (((2 : ℤ) * ((S.q : ℤ) - (j : ℤ)) - (S.q : ℤ)) * (S.alpha j : ℤ))) := by
            rw [hsum_q']
      _ = 2 * ((S.q : ℤ) - 1) + ∑ r ∈ Finset.Icc 2 K,
          ((S.q : ℤ) - 2 * (pathLevel S x K r : ℤ)) := by
            rw [hsum_path]
  rw [hmain', hcombine]


/-- **Concentrated Key Lemma at `n = 2`, all depths `q ≥ 4`**, on the project
`NS` base. -/
theorem key_lemma_concentrated_n_two (S : NS) (hq : 4 ≤ S.q)
    (hconc : S.Pleft = firstLevelPrims S) (hn : S.Pleft.card = 2) :
    (4 : ℤ) - (S.q : ℤ) ≤ S.W0 - (S.rho : ℤ) := by
  obtain ⟨x, hX1⟩ := Xlevel_one_eq_singleton_of_card_two hconc hn
  have hxX1 : x ∈ S.Xlevel 1 := by rw [hX1]; simp
  have hxS : x ∈ S := Xlevel_mem_S hxX1
  have hmxlt : S.mult < x := mult_lt_of_mem_Xlevel_one hxX1
  have hmx : S.mult ≤ x := le_of_lt hmxlt
  have hne : (apMultiples S x).Nonempty :=
    ⟨1, one_mem_apMultiples hX1 (by omega)⟩
  set K := (apMultiples S x).max' hne with hKdef
  have hKmem : K ∈ apMultiples S x := Finset.max'_mem (apMultiples S x) hne
  have hKmax : ∀ r ∈ apMultiples S x, r ≤ K :=
    fun r hr => Finset.le_max' (apMultiples S x) r hr
  have hK1 : 1 ≤ K := (mem_apMultiples.mp hKmem).1
  have h1 : pathLevel S x K 1 = 1 := pathLevel_one hX1 hK1
  have hlo : ∀ r, 1 ≤ r → r < K →
      pathLevel S x K r + 1 ≤ pathLevel S x K (r + 1) :=
    fun r hr1 hrK => pathLevel_succ_ge hX1 hxS hmx hKmem hKmax hr1 hrK
  have hsuper : ∀ r s, 1 ≤ r → 1 ≤ s → r + s ≤ K →
      pathLevel S x K r + pathLevel S x K s ≤
        pathLevel S x K (r + s) + 1 :=
    fun r s hr1 hs1 hrs => pathLevel_super hxS hmx hKmem hKmax hr1 hs1 hrs
  have hlastq : pathLevel S x K K ≤ S.q := pathLevel_le_q hKmem
  have hpath := N2PathTheorem.concentrated_n_two_of_path
    (pathLevel S x K) S.q K hq hK1 h1 hlo hsuper hlastq
  rw [N2PathTheorem.phiGeneral_n_two S.q hq] at hpath
  have hW := concentrated_n_two_W0_sub_rho hq hconc hn hX1 hxS hKmem hKmax
  have hIcc : Finset.Icc 2 K = Finset.Ico 2 (K + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [N2PathTheorem.pathObjective] at hpath
  rw [hIcc] at hW
  linarith

/-- **Concentrated Key Lemma at `n = 2`, all depths `q ≥ 4`**, stated directly
on the TauCeti `AddSubmonoid ℕ` / `IsNumericalSemigroup` base. -/
theorem key_lemma_concentrated_n_two_tauCeti (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (hq : 4 ≤ TauCetiPath.q S)
    (hconc : TauCetiPath.Pleft S =
      insert (TauCetiPath.mult S) (TauCetiPath.Xlevel S 1))
    (hn : (TauCetiPath.Pleft S).card = 2) :
    (4 : ℤ) - (TauCetiPath.q S : ℤ) ≤
      TauCetiPath.W0 S - (TauCetiPath.rho S : ℤ) := by
  have hq2 : 2 ≤ TauCetiPath.q S := by omega
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq2
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hconcT : T.Pleft = firstLevelPrims T :=
    TauCetiPath.concentrated_toNS S hS hproper hconc
  have hnT : T.Pleft.card = 2 := by
    rw [TauCetiPath.Pleft_toNS, hn]
  have h := key_lemma_concentrated_n_two T (by rw [hqT]; exact hq) hconcT hnT
  rwa [TauCetiPath.W0_toNS, TauCetiPath.rho_toNS, hqT] at h

#print axioms dq_eq_sum_alpha
#print axioms L_card_eq_sum_alpha
#print axioms concentrated_W0_sub_rho
#print axioms alpha_eq_card_pathLevel
#print axioms sum_card_fiber
#print axioms concentrated_n_two_W0_sub_rho
#print axioms key_lemma_concentrated_n_two
#print axioms key_lemma_concentrated_n_two_tauCeti

end N2Assembly
end NumericalSemigroup
