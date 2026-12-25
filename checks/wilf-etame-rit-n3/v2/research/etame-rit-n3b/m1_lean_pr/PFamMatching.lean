import PFamily

/-!
# Matching lower bound for the unbalanced two-page family P_r

On top of `PFamily`, we construct an explicit loopy matching for `P_r` with
`(r²+r-2)/2` covered vertices, using the two page reflections

  page A:  (i,0,k) ↦ (i,0,r-2i-k),
  page B:  (0,j,k) ↦ (0,j,r-1-2j-k).

This gives `4·vm(P_r) - 2·Dcount(P_r) ≥ 2`, i.e. nonnegative RIT margin
for all `r ≥ 2` (in fact the margin is at least 2).
-/

set_option linter.all false

noncomputable section

/-- Auxiliary weighted triangle `{(i,k) : 2i+k ≤ r}`. -/
def TA (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (r / 2 + 1)).biUnion
    (fun i => (Finset.range (r - 2 * i + 1)).image (fun k => (i, k)))

/-- Auxiliary weighted triangle `{(j,k) : j ≥ 1, 2j+k ≤ r-1}`, indexed by `j-1`. -/
def TB (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (r / 2)).biUnion
    (fun j0 => (Finset.range (r - 2 * (j0 + 1))).image (fun k => (j0 + 1, k)))

lemma sum_even_aux (q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), (2 * q + 1 - 2 * i) = (q + 1) ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hcongr : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) + 1 - 2 * i) =
        ∑ i ∈ Finset.range (q + 1), ((2 * q + 1 - 2 * i) + 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      omega
    rw [hcongr, Finset.sum_add_distrib, ih]
    simp
    ring

lemma sum_odd_aux (q : ℕ) :
    ∑ i ∈ Finset.range (q + 1), (2 * q + 2 - 2 * i) = (q + 1) * (q + 2) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hcongr : ∑ i ∈ Finset.range (q + 1), (2 * (q + 1) + 2 - 2 * i) =
        ∑ i ∈ Finset.range (q + 1), ((2 * q + 2 - 2 * i) + 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      omega
    rw [hcongr, Finset.sum_add_distrib, ih]
    simp
    ring

lemma sum_TB_even_aux (q : ℕ) :
    ∑ i ∈ Finset.range q, (2 * q - 2 * (i + 1)) = q * (q - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hcongr : ∑ i ∈ Finset.range q, (2 * (q + 1) - 2 * (i + 1)) =
        ∑ i ∈ Finset.range q, ((2 * q - 2 * (i + 1)) + 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      omega
    rw [hcongr, Finset.sum_add_distrib, ih]
    cases q with
    | zero => simp
    | succ q' =>
      have hpred : q' + 1 - 1 = q' := by omega
      simp [hpred]
      ring

lemma sum_TB_odd_aux (q : ℕ) :
    ∑ i ∈ Finset.range q, (2 * q + 1 - 2 * (i + 1)) = q ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ]
    have hcongr : ∑ i ∈ Finset.range q, (2 * (q + 1) + 1 - 2 * (i + 1)) =
        ∑ i ∈ Finset.range q, ((2 * q + 1 - 2 * (i + 1)) + 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      omega
    rw [hcongr, Finset.sum_add_distrib, ih]
    simp
    ring

lemma TA_card_even (q : ℕ) : (TA (2 * q)).card = (q + 1) ^ 2 := by
  rw [TA]
  rw [Finset.card_biUnion]
  · have hterm : ∀ i ∈ Finset.range (2 * q / 2 + 1),
        ((Finset.range (2 * q - 2 * i + 1)).image (fun k => (i, k))).card =
          2 * q - 2 * i + 1 := by
      intro i hi
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h; exact congrArg Prod.snd h
    have hrange : 2 * q / 2 + 1 = q + 1 := by omega
    rw [hrange] at hterm ⊢
    rw [Finset.sum_congr rfl hterm]
    have hform : ∑ i ∈ Finset.range (q + 1), (2 * q - 2 * i + 1) =
        ∑ i ∈ Finset.range (q + 1), (2 * q + 1 - 2 * i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      omega
    rw [hform]
    exact sum_even_aux q
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rw [Finset.mem_image] at hp hq
    obtain ⟨k1, _, rfl⟩ := hp
    obtain ⟨k2, _, hEq⟩ := hq
    have hfirst := congrArg Prod.fst hEq
    simp at hfirst
    exact hij hfirst.symm

lemma TA_card_odd (q : ℕ) : (TA (2 * q + 1)).card = (q + 1) * (q + 2) := by
  rw [TA]
  rw [Finset.card_biUnion]
  · have hterm : ∀ i ∈ Finset.range ((2 * q + 1) / 2 + 1),
        ((Finset.range (2 * q + 1 - 2 * i + 1)).image (fun k => (i, k))).card =
          2 * q + 1 - 2 * i + 1 := by
      intro i hi
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h; exact congrArg Prod.snd h
    have hrange : (2 * q + 1) / 2 + 1 = q + 1 := by omega
    rw [hrange] at hterm ⊢
    rw [Finset.sum_congr rfl hterm]
    have hform : ∑ i ∈ Finset.range (q + 1), (2 * q + 1 - 2 * i + 1) =
        ∑ i ∈ Finset.range (q + 1), (2 * q + 2 - 2 * i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp at hi
      omega
    rw [hform]
    exact sum_odd_aux q
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rw [Finset.mem_image] at hp hq
    obtain ⟨k1, _, rfl⟩ := hp
    obtain ⟨k2, _, hEq⟩ := hq
    have hfirst := congrArg Prod.fst hEq
    simp at hfirst
    exact hij hfirst.symm

lemma TB_card_even (q : ℕ) : (TB (2 * q)).card = q * (q - 1) := by
  rw [TB]
  rw [Finset.card_biUnion]
  · have hterm : ∀ j0 ∈ Finset.range (2 * q / 2),
        ((Finset.range (2 * q - 2 * (j0 + 1))).image (fun k => (j0 + 1, k))).card =
          2 * q - 2 * (j0 + 1) := by
      intro j0 hj
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h; exact congrArg Prod.snd h
    have hrange : 2 * q / 2 = q := by omega
    rw [hrange] at hterm ⊢
    rw [Finset.sum_congr rfl hterm]
    exact sum_TB_even_aux q
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rw [Finset.mem_image] at hp hq
    obtain ⟨k1, _, rfl⟩ := hp
    obtain ⟨k2, _, hEq⟩ := hq
    have hfirst := congrArg Prod.fst hEq
    simp at hfirst
    exact hij hfirst.symm

lemma TB_card_odd (q : ℕ) : (TB (2 * q + 1)).card = q ^ 2 := by
  rw [TB]
  rw [Finset.card_biUnion]
  · have hterm : ∀ j0 ∈ Finset.range ((2 * q + 1) / 2),
        ((Finset.range (2 * q + 1 - 2 * (j0 + 1))).image (fun k => (j0 + 1, k))).card =
          2 * q + 1 - 2 * (j0 + 1) := by
      intro j0 hj
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h; exact congrArg Prod.snd h
    have hrange : (2 * q + 1) / 2 = q := by omega
    rw [hrange] at hterm ⊢
    rw [Finset.sum_congr rfl hterm]
    exact sum_TB_odd_aux q
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rw [Finset.mem_image] at hp hq
    obtain ⟨k1, _, rfl⟩ := hp
    obtain ⟨k2, _, hEq⟩ := hq
    have hfirst := congrArg Prod.fst hEq
    simp at hfirst
    exact hij hfirst.symm

lemma mem_TA {r : ℕ} {p : ℕ × ℕ} :
    p ∈ TA r ↔ 2 * p.1 + p.2 ≤ r := by
  rw [TA]
  constructor
  · intro hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, hi, hk⟩ := hp
    rw [Finset.mem_image] at hk
    obtain ⟨k, hk, hEq⟩ := hk
    have hik : p.1 = i ∧ p.2 = k := by
      have h := Prod.ext_iff.mp hEq.symm
      exact h
    simp at hi hk
    rw [hik.1, hik.2]
    have h2i : 2 * i ≤ r := by omega
    omega
  · intro hp
    rw [Finset.mem_biUnion]
    refine ⟨p.1, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · rw [Finset.mem_image]
      exact ⟨p.2, Finset.mem_range.mpr (by omega), rfl⟩

lemma mem_TB {r : ℕ} {p : ℕ × ℕ} :
    p ∈ TB r ↔ 1 ≤ p.1 ∧ 2 * p.1 + p.2 ≤ r - 1 := by
  rw [TB]
  constructor
  · intro hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨j0, hj0, hk⟩ := hp
    rw [Finset.mem_image] at hk
    obtain ⟨k, hk, hEq⟩ := hk
    have hjk : p.1 = j0 + 1 ∧ p.2 = k := by
      have h := Prod.ext_iff.mp hEq.symm
      exact h
    simp at hj0 hk
    rw [hjk.1, hjk.2]
    constructor
    · omega
    · have h2 : 2 * (j0 + 1) ≤ r := by omega
      omega
  · rintro ⟨hj1, hp⟩
    rw [Finset.mem_biUnion]
    refine ⟨p.1 - 1, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · rw [Finset.mem_image]
      refine ⟨p.2, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · have : p.1 - 1 + 1 = p.1 := by omega
        apply Prod.ext
        · simpa using this
        · rfl

def SA (r : ℕ) : Finset P3 :=
  (((TA r).erase (0, 0)).erase (0, r)).image (fun p => (⟨p.1, 0, p.2⟩ : P3))

def SB (r : ℕ) : Finset P3 :=
  (TB r).image (fun p => (⟨0, p.1, p.2⟩ : P3))

def SMatch (r : ℕ) : Finset P3 := SA r ∪ SB r

lemma mem_SA {r : ℕ} {u : P3} :
    u ∈ SA r ↔
      u.y = 0 ∧ 2 * u.x + u.z ≤ r ∧ 1 ≤ u.x + u.z ∧ u.x + u.z ≤ r - 1 := by
  rw [SA]
  constructor
  · intro hu
    rw [Finset.mem_image] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    rw [Finset.mem_erase, Finset.mem_erase] at hp
    obtain ⟨hne0r, hne00, hpTA⟩ := hp
    have hpTA' := (mem_TA.mp hpTA)
    have h1 : 1 ≤ p.1 + p.2 := by
      by_contra hnot
      have hzero : p.1 + p.2 = 0 := by omega
      have hpi : p.1 = 0 := by omega
      have hpk : p.2 = 0 := by omega
      apply hne00
      apply Prod.ext <;> simp [hpi, hpk]
    have h2 : p.1 + p.2 ≤ r - 1 := by
      by_contra hnot
      have hge : r ≤ p.1 + p.2 := by omega
      have hle : p.1 + p.2 ≤ r := by omega
      have heq : p.1 + p.2 = r := by omega
      have hpi : p.1 = 0 := by omega
      have hpk : p.2 = r := by omega
      apply hne0r
      apply Prod.ext <;> simp [hpi, hpk]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simpa using hpTA'
    · simpa using h1
    · simpa using h2
  · rintro ⟨hy, hle, h1, h2⟩
    rw [Finset.mem_image]
    refine ⟨(u.x, u.z), ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hx := (Prod.ext_iff.mp hEq).1
        have hz := (Prod.ext_iff.mp hEq).2
        simp at hx hz
        omega
      · intro hEq
        have hx := (Prod.ext_iff.mp hEq).1
        have hz := (Prod.ext_iff.mp hEq).2
        simp at hx hz
        omega
      · rw [mem_TA]
        simpa using hle
    · apply P3.ext' <;> simp [hy]

lemma mem_SB {r : ℕ} {u : P3} :
    u ∈ SB r ↔ u.x = 0 ∧ 1 ≤ u.y ∧ 2 * u.y + u.z ≤ r - 1 := by
  rw [SB]
  constructor
  · intro hu
    rw [Finset.mem_image] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    have hp' := mem_TB.mp hp
    refine ⟨rfl, ?_, ?_⟩
    · simpa using hp'.1
    · simpa using hp'.2
  · rintro ⟨hx, hy1, hle⟩
    rw [Finset.mem_image]
    refine ⟨(u.y, u.z), ?_, ?_⟩
    · rw [mem_TB]
      refine ⟨?_, ?_⟩
      · simpa using hy1
      · simpa using hle
    · apply P3.ext' <;> simp [hx]

lemma SA_card (r : ℕ) (hr : 1 ≤ r) : (SA r).card = (TA r).card - 2 := by
  rw [SA]
  rw [Finset.card_image_of_injective]
  · have h00 : ((0 : ℕ), (0 : ℕ)) ∈ TA r := by rw [mem_TA]; simp
    have h0r : ((0 : ℕ), (r : ℕ)) ∈ TA r := by rw [mem_TA]; simp
    have hmem0r : ((0 : ℕ), (r : ℕ)) ∈ (TA r).erase (0, 0) := by
      rw [Finset.mem_erase]
      refine ⟨?_, h0r⟩
      intro h
      have := congrArg Prod.snd h
      simp at this
      omega
    rw [Finset.card_erase_of_mem hmem0r, Finset.card_erase_of_mem h00]
    omega
  · intro p q h
    apply Prod.ext
    · have := congrArg P3.x h; simpa using this
    · have := congrArg P3.z h; simpa using this

lemma SB_card (r : ℕ) : (SB r).card = (TB r).card := by
  rw [SB]
  rw [Finset.card_image_of_injective]
  intro p q h
  apply Prod.ext
  · have := congrArg P3.y h; simpa using this
  · have := congrArg P3.z h; simpa using this

lemma SA_disjoint_SB (r : ℕ) : Disjoint (SA r) (SB r) := by
  rw [Finset.disjoint_left]
  intro u huA huB
  have hA := mem_SA.mp huA
  have hB := mem_SB.mp huB
  omega

lemma even_card_alg (q : ℕ) (hq : 1 ≤ q) :
    (q + 1) ^ 2 - 2 + q * (q - 1) = (2 * q * (2 * q) + 2 * q - 2) / 2 := by
  have hL : (q + 1) ^ 2 - 2 + q * (q - 1) = 2 * q * q + q - 1 := by
    have hsq : (q + 1) ^ 2 = q * q + 2 * q + 1 := by ring
    have hsub : q * (q - 1) = q * q - q := by
      rw [Nat.mul_sub_left_distrib]; simp
    have h2 : 2 * q * q = 2 * (q * q) := by ring
    have hqq : q ≤ q * q := by
      have := Nat.le_mul_self q
      simpa [pow_two] using this
    rw [hsq, hsub, h2]
    omega
  have hR : (2 * q * (2 * q) + 2 * q - 2) / 2 = 2 * q * q + q - 1 := by
    have hA : 2 * q * (2 * q) + 2 * q = 2 * (2 * q * q + q) := by ring
    have hN : 2 * (2 * q * q + q) - 2 = 2 * (2 * q * q + q - 1) := by
      rw [Nat.mul_sub_left_distrib]
    rw [hA, hN, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [hL, hR]

lemma odd_card_alg (q : ℕ) (hq : 1 ≤ q) :
    (q + 1) * (q + 2) - 2 + q ^ 2 =
      ((2 * q + 1) * (2 * q + 1) + (2 * q + 1) - 2) / 2 := by
  have hL : (q + 1) * (q + 2) - 2 + q ^ 2 = 2 * q * q + 3 * q := by
    have hsq : (q + 1) * (q + 2) = q * q + 3 * q + 2 := by ring
    have hpow : q ^ 2 = q * q := by ring
    have h2 : 2 * q * q = 2 * (q * q) := by ring
    rw [hsq, hpow, h2]
    omega
  have hR : ((2 * q + 1) * (2 * q + 1) + (2 * q + 1) - 2) / 2 = 2 * q * q + 3 * q := by
    have hA : (2 * q + 1) * (2 * q + 1) + (2 * q + 1) =
        2 * (2 * q * q + 3 * q) + 2 := by ring
    have hN : (2 * q + 1) * (2 * q + 1) + (2 * q + 1) - 2 =
        2 * (2 * q * q + 3 * q) := by
      rw [hA]; omega
    rw [hN, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  rw [hL, hR]

lemma SMatch_card (r : ℕ) (hr : 2 ≤ r) :
    (SMatch r).card = (r * r + r - 2) / 2 := by
  have hdisj := SA_disjoint_SB r
  rw [SMatch, Finset.card_union_of_disjoint hdisj, SA_card r (by omega), SB_card]
  have hmod := Nat.mod_two_eq_zero_or_one r
  rcases hmod with h0 | h1
  · have hr_eq : r = 2 * (r / 2) := by
      have := Nat.div_add_mod r 2
      omega
    set q := r / 2 with hq
    have hq1 : 1 ≤ q := by omega
    have hr_eq' : r = 2 * q := hr_eq
    rw [hr_eq', TA_card_even q, TB_card_even q]
    exact even_card_alg q hq1
  · have hr_eq : r = 2 * (r / 2) + 1 := by
      have := Nat.div_add_mod r 2
      omega
    set q := r / 2 with hq
    have hq1 : 1 ≤ q := by omega
    have hr_eq' : r = 2 * q + 1 := hr_eq
    rw [hr_eq', TA_card_odd q, TB_card_odd q]
    exact odd_card_alg q hq1

/-- The page reflections, packaged as a total function on `P3`. -/
def pPartner (r : ℕ) (u : P3) : P3 :=
  if u.y = 0 ∧ 2 * u.x + u.z ≤ r ∧ 1 ≤ u.x + u.z ∧ u.x + u.z ≤ r - 1 then
    ⟨u.x, 0, r - 2 * u.x - u.z⟩
  else
    ⟨0, u.y, r - 1 - 2 * u.y - u.z⟩

lemma pPartner_of_mem_SA {r : ℕ} {u : P3} (hu : u ∈ SA r) :
    pPartner r u = ⟨u.x, 0, r - 2 * u.x - u.z⟩ := by
  have h := mem_SA.mp hu
  simp only [pPartner]
  rw [if_pos]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

lemma pPartner_mem_SA {r : ℕ} {u : P3} (hu : u ∈ SA r) :
    pPartner r u ∈ SA r := by
  rw [pPartner_of_mem_SA hu, mem_SA]
  have h := mem_SA.mp hu
  rcases h with ⟨hy, hle, h1, h2⟩
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp <;> omega

lemma pPartner_invol_SA {r : ℕ} {u : P3} (hu : u ∈ SA r) :
    pPartner r (pPartner r u) = u := by
  have hv : pPartner r u ∈ SA r := pPartner_mem_SA hu
  rw [pPartner_of_mem_SA hv, pPartner_of_mem_SA hu]
  have h := mem_SA.mp hu
  apply P3.ext' <;> simp
  · omega
  · omega

lemma pPartner_of_mem_SB {r : ℕ} {u : P3} (hu : u ∈ SB r) :
    pPartner r u = ⟨0, u.y, r - 1 - 2 * u.y - u.z⟩ := by
  have h := mem_SB.mp hu
  have hy0 : u.y ≠ 0 := by omega
  simp only [pPartner]
  rw [if_neg (by intro hc; exact hy0 hc.1)]

lemma pPartner_mem_SB {r : ℕ} {u : P3} (hu : u ∈ SB r) :
    pPartner r u ∈ SB r := by
  rw [pPartner_of_mem_SB hu, mem_SB]
  have h := mem_SB.mp hu
  rcases h with ⟨hx, hy1, hle⟩
  refine ⟨rfl, ?_, ?_⟩ <;> simp <;> omega

lemma pPartner_invol_SB {r : ℕ} {u : P3} (hu : u ∈ SB r) :
    pPartner r (pPartner r u) = u := by
  have hv : pPartner r u ∈ SB r := pPartner_mem_SB hu
  rw [pPartner_of_mem_SB hv, pPartner_of_mem_SB hu]
  have h := mem_SB.mp hu
  apply P3.ext' <;> simp
  · omega
  · omega

lemma SMatch_partner_mem {r : ℕ} {u : P3} (hu : u ∈ SMatch r) :
    pPartner r u ∈ SMatch r := by
  rw [SMatch, Finset.mem_union] at hu ⊢
  rcases hu with huA | huB
  · left; exact pPartner_mem_SA huA
  · right; exact pPartner_mem_SB huB

lemma SMatch_partner_invol {r : ℕ} {u : P3} (hu : u ∈ SMatch r) :
    pPartner r (pPartner r u) = u := by
  rw [SMatch, Finset.mem_union] at hu
  rcases hu with huA | huB
  · exact pPartner_invol_SA huA
  · exact pPartner_invol_SB huB

lemma SMatch_subset_PFam {r : ℕ} (hr : 2 ≤ r) {u : P3} (hu : u ∈ SMatch r) :
    u ∈ PFam r := by
  have hr1 : 1 ≤ r := by omega
  rw [SMatch, Finset.mem_union] at hu
  rcases hu with huA | huB
  · have h := mem_SA.mp huA
    apply Finset.mem_union_left
    rw [mem_pagePa_iff]
    refine ⟨h.1, ?_⟩
    omega
  · have h := mem_SB.mp huB
    apply Finset.mem_union_right
    rw [mem_pagePb_iff hr1]
    refine ⟨h.1, ?_⟩
    omega

lemma SMatch_ne_zero {r : ℕ} {u : P3} (hu : u ∈ SMatch r) : u ≠ pzero := by
  rw [SMatch, Finset.mem_union] at hu
  rcases hu with huA | huB
  · have h := mem_SA.mp huA
    intro hz
    rw [hz] at h
    simp [pzero] at h
  · have h := mem_SB.mp huB
    intro hz
    rw [hz] at h
    simp [pzero] at h

lemma SMatch_sum_mem {r : ℕ} (hr : 2 ≤ r) {u : P3} (hu : u ∈ SMatch r) :
    padd u (pPartner r u) ∈ PFam r := by
  have hr1 : 1 ≤ r := by omega
  rw [SMatch, Finset.mem_union] at hu
  rcases hu with huA | huB
  · have h := mem_SA.mp huA
    rcases h with ⟨hy, hle, h1, h2⟩
    rw [pPartner_of_mem_SA huA]
    apply Finset.mem_union_left
    rw [mem_pagePa_iff]
    simp only [padd, P3.x, P3.y, P3.z]
    constructor
    · omega
    · omega
  · have h := mem_SB.mp huB
    rcases h with ⟨hx, hy1, hle⟩
    rw [pPartner_of_mem_SB huB]
    apply Finset.mem_union_right
    rw [mem_pagePb_iff hr1]
    simp only [padd, P3.x, P3.y, P3.z]
    constructor
    · omega
    · omega

theorem exists_PFam_matching (r : ℕ) (hr : 2 ≤ r) :
    ∃ M : LoopyMatching (PFam r), M.S.card = (r * r + r - 2) / 2 := by
  classical
  refine ⟨{
    S := SMatch r
    partner := pPartner r
    hS := fun u hu => SMatch_subset_PFam hr hu
    hS0 := fun u hu => SMatch_ne_zero hu
    hpartner := fun u hu => SMatch_partner_mem hu
    hinvol := fun u hu => SMatch_partner_invol hu
    hsum := fun u hu => SMatch_sum_mem hr hu }, ?_⟩
  exact SMatch_card r hr

lemma two_mul_half_N (r : ℕ) (hr : 2 ≤ r) :
    2 * ((r * r + r - 2) / 2) = r * r + r - 2 := by
  have hmod := Nat.mod_two_eq_zero_or_one r
  rcases hmod with h0 | h1
  · have hr_eq : r = 2 * (r / 2) := by
      have := Nat.div_add_mod r 2
      omega
    set q := r / 2
    have hq : 1 ≤ q := by omega
    have hN : r * r + r - 2 = 2 * (2 * q * q + q - 1) := by
      rw [hr_eq]
      have hA : 2 * q * (2 * q) + 2 * q = 2 * (2 * q * q + q) := by ring
      have hN2 : 2 * (2 * q * q + q) - 2 = 2 * (2 * q * q + q - 1) := by
        rw [Nat.mul_sub_left_distrib]
      rw [hA, hN2]
    rw [hN, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  · have hr_eq : r = 2 * (r / 2) + 1 := by
      have := Nat.div_add_mod r 2
      omega
    set q := r / 2
    have hq : 1 ≤ q := by omega
    have hN : r * r + r - 2 = 2 * (2 * q * q + 3 * q) := by
      rw [hr_eq]
      have hA : (2 * q + 1) * (2 * q + 1) + (2 * q + 1) =
          2 * (2 * q * q + 3 * q) + 2 := by ring
      have hN2 : (2 * q + 1) * (2 * q + 1) + (2 * q + 1) - 2 =
          2 * (2 * q * q + 3 * q) := by
        rw [hA]; omega
      exact hN2
    rw [hN, Nat.mul_div_right _ (by norm_num : 0 < 2)]

theorem PFam_vm_ge (r : ℕ) (hr : 2 ≤ r) :
    (r * r + r - 2) / 2 ≤ vm (PFam r) := by
  obtain ⟨M, hM⟩ := exists_PFam_matching r hr
  rw [← hM]
  exact le_vm M

theorem PFam_margin_ge_two (r : ℕ) (hr : 2 ≤ r) : 2 ≤ margin (PFam r) := by
  have hvm := PFam_vm_ge r hr
  have h2N := two_mul_half_N r hr
  have hkey : 2 * vm (PFam r) ≥ r * r + r - 2 := by
    have h := Nat.mul_le_mul_left 2 hvm
    omega
  have hkey2 : 4 * vm (PFam r) ≥ 2 * (r * r + r - 3) + 2 := by
    have hsq : 4 ≤ r * r := by
      have := Nat.mul_le_mul hr hr
      simpa using this
    have hA1 : 2 * (r * r + r - 3) + 2 = 2 * (r * r + r - 2) := by omega
    rw [hA1]
    have h := Nat.mul_le_mul_left 2 hkey
    omega
  have hD := PFam_Dcount r hr
  have hn1 := PFam_n1 r hr
  have hkeyZ : (4 : ℤ) * (vm (PFam r) : ℤ) ≥
      2 * ((r * r + r - 3 : ℕ) : ℤ) + 2 := by
    exact_mod_cast hkey2
  unfold margin
  rw [hn1, hD]
  push_cast
  omega

end

#print axioms SMatch_card
#print axioms exists_PFam_matching
#print axioms PFam_vm_ge
#print axioms PFam_margin_ge_two
