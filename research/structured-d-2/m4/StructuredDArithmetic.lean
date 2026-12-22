import Mathlib
open Nat

def B2term (q k : ℕ) : ℤ := ((q : ℤ) - (k : ℤ)) * (3 - (k : ℤ))
def L2term (q k : ℕ) : ℤ :=
  if k ≤ (q + 1) / 2 then
    ((k : ℤ) + 1) * ((q : ℤ) + 2 - 2 * (k : ℤ)) - 2
  else
    let a : ℤ := (q : ℤ) + 1 - (k : ℤ)
    a * (a + 1) + ((k : ℤ) - (q : ℤ)) * ((k : ℤ) + 1) - 2
def B2formula (q : ℕ) : ℤ := -((((q - 3) * (q - 3)) / 4 : ℕ) : ℤ)
def L2formula (q : ℕ) : ℤ := -((((q - 2) * (q - 2)) / 8 : ℕ) : ℤ)

lemma mul_le_sq_div_four (a b : ℕ) : a * b ≤ (a + b) * (a + b) / 4 := by
  have hZ : ((4 * (a * b) : ℕ) : ℤ) ≤ (((a + b) * (a + b) : ℕ) : ℤ) := by
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h4 : 4 * (a * b) ≤ (a + b) * (a + b) := by exact_mod_cast hZ
  have hdm := Nat.div_add_mod ((a + b) * (a + b)) 4
  have hlt := Nat.mod_lt ((a + b) * (a + b)) (by norm_num : 0 < 4)
  omega

lemma mul_eq_sq_div_four_half (m : ℕ) : (m / 2) * (m - m / 2) = m * m / 4 := by
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' m
  · subst ha
    have h1 : (2*a)/2 = a := by omega
    have h3 : 2*a - a = a := by omega
    rw [h1, h3]
    have h4 : (2*a)*(2*a) = 4*(a*a) := by ring
    rw [h4, Nat.mul_div_right (a*a) (by norm_num : 0 < 4)]
  · subst ha
    have hdiv : (2*a+1)/2 = a := by omega
    have h3 : 2*a + 1 - a = a + 1 := by omega
    rw [hdiv, h3]
    have hsq : (2*a+1)*(2*a+1) = 4*(a*(a+1)) + 1 := by ring
    rw [hsq, Nat.mul_add_div (by norm_num : 0 < 4) (a*(a+1)) 1]
    norm_num

lemma div8_poly (u r : ℕ) (hr : r < 4) (hu : 1 ≤ u) :
    ((4*u + r - 2) * (4*u + r - 2)) / 8 = u * (2*u + r - 2) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  interval_cases r
  · have e1 : 4*(v+1)+0-2 = 4*v+2 := by omega
    have e2 : 2*(v+1)+0-2 = 2*v := by omega
    rw [e1, e2]
    have h : (4*v+2)*(4*v+2) = 8*(2*v*v + 2*v) + 4 := by ring
    rw [h, Nat.mul_add_div (by norm_num : 0<8)]
    rw [Nat.div_eq_of_lt (by norm_num : 4 < 8)]
    ring
  · have e1 : 4*(v+1)+1-2 = 4*v+3 := by omega
    have e2 : 2*(v+1)+1-2 = 2*v+1 := by omega
    rw [e1, e2]
    have h : (4*v+3)*(4*v+3) = 8*(2*v*v + 3*v + 1) + 1 := by ring
    rw [h, Nat.mul_add_div (by norm_num : 0<8)]
    rw [Nat.div_eq_of_lt (by norm_num : 1 < 8)]
    ring
  · have e1 : 4*(v+1)+2-2 = 4*v+4 := by omega
    have e2 : 2*(v+1)+2-2 = 2*v+2 := by omega
    rw [e1, e2]
    have h : (4*v+4)*(4*v+4) = 8*(2*v*v + 4*v + 2) := by ring
    rw [h, Nat.mul_div_right _ (by norm_num : 0<8)]
    ring
  · have e1 : 4*(v+1)+3-2 = 4*v+5 := by omega
    have e2 : 2*(v+1)+3-2 = 2*v+3 := by omega
    rw [e1, e2]
    have h : (4*v+5)*(4*v+5) = 8*(2*v*v + 5*v + 3) + 1 := by ring
    rw [h, Nat.mul_add_div (by norm_num : 0<8)]
    rw [Nat.div_eq_of_lt (by norm_num : 1 < 8)]
    ring

theorem B2_isLeast (q : ℕ) (hq : 4 ≤ q) :
    IsLeast {v : ℤ | ∃ k, 1 ≤ k ∧ k ≤ q ∧ v = B2term q k} (B2formula q) := by
  constructor
  · refine ⟨3 + (q - 3) / 2, by omega, by omega, ?_⟩
    unfold B2term B2formula
    have hq3 : 3 ≤ q := by omega
    have h1 : ((q : ℤ) - ((3 + (q - 3) / 2 : ℕ) : ℤ)) = ((q - 3) - (q - 3) / 2 : ℕ) := by omega
    have h2 : (3 : ℤ) - ((3 + (q - 3) / 2 : ℕ) : ℤ) = -(((q - 3) / 2 : ℕ) : ℤ) := by omega
    rw [h1, h2]
    have hmul := mul_eq_sq_div_four_half (q - 3)
    have hneg : (((q - 3) - (q - 3) / 2 : ℕ) : ℤ) * (-(((q - 3) / 2 : ℕ) : ℤ))
        = -(((((q - 3) - (q - 3) / 2) * ((q - 3) / 2)) : ℕ) : ℤ) := by
      have hcast : (((q - 3) - (q - 3) / 2 : ℕ) : ℤ) * (((q - 3) / 2 : ℕ) : ℤ)
          = ((((q - 3) - (q - 3) / 2) * ((q - 3) / 2) : ℕ) : ℤ) := by push_cast; ring
      rw [← hcast]; ring
    rw [hneg]
    have hmul' : (((q - 3) - (q - 3) / 2) * ((q - 3) / 2)) = (q - 3) * (q - 3) / 4 := by
      rw [mul_comm]
      exact hmul
    rw [hmul']
  · rintro v ⟨k, hk1, hkq, rfl⟩
    unfold B2term B2formula
    by_cases hk3 : k ≤ 3
    · have h1 : (0 : ℤ) ≤ (q : ℤ) - k := by omega
      have h2 : (0 : ℤ) ≤ 3 - k := by omega
      have hprod : (0 : ℤ) ≤ ((q : ℤ) - k) * (3 - k) := mul_nonneg h1 h2
      have hnonneg : (0 : ℤ) ≤ ((((q - 3) * (q - 3)) / 4 : ℕ) : ℤ) := by positivity
      linarith
    · push_neg at hk3
      set a : ℕ := q - k
      set b : ℕ := k - 3
      have hab : a + b = q - 3 := by omega
      have hval : ((q : ℤ) - k) * (3 - k) = -((a * b : ℕ) : ℤ) := by
        have hk3' : (3 : ℤ) - k = -((b : ℕ) : ℤ) := by omega
        have hqk : (q : ℤ) - k = ((a : ℕ) : ℤ) := by omega
        rw [hqk, hk3']
        push_cast
        ring
      rw [hval]
      have hbound := mul_le_sq_div_four a b
      rw [hab] at hbound
      have hboundZ : ((a * b : ℕ) : ℤ) ≤ ((((q - 3) * (q - 3)) / 4 : ℕ) : ℤ) := by
        exact_mod_cast hbound
      linarith

lemma L2term_large_identity (q k : ℕ) (hkq : k ≤ q) (hk : ¬ k ≤ (q + 1) / 2) :
    8 * L2term q k
      = (4 * (((q + 1 - k : ℕ) : ℤ)) - ((q : ℤ) + 2)) ^ 2 - ((q : ℤ) - 2) ^ 2 := by
  unfold L2term
  rw [if_neg hk]
  have hcast : ((q + 1 - k : ℕ) : ℤ) = (q : ℤ) + 1 - k := by omega
  rw [hcast]
  ring

lemma L2term_small_pos (q k : ℕ) (hq : 4 ≤ q) (hk1 : 1 ≤ k) (hk : k ≤ (q + 1) / 2) :
    0 < L2term q k := by
  unfold L2term
  rw [if_pos hk]
  have h2k : 2 * k ≤ q + 1 := by omega
  have hfac : (q : ℤ) + 2 - 2 * (k : ℤ) ≥ 1 := by omega
  have hk1z : (k : ℤ) + 1 ≥ 1 := by omega
  nlinarith

lemma L2term_large_lower (q k : ℕ) (hq : 4 ≤ q) (hkq : k ≤ q) (hk : ¬ k ≤ (q + 1) / 2) :
    L2formula q ≤ L2term q k := by
  unfold L2formula
  set n : ℤ := L2term q k
  have h8eq := L2term_large_identity q k hkq hk
  set b : ℕ := q - 2
  have hb : ((b : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
  have hsq : 0 ≤ (4 * (((q + 1 - k : ℕ) : ℤ)) - ((q : ℤ) + 2)) ^ 2 := sq_nonneg _
  rw [← hb] at h8eq
  have h8 : 8 * n + (b : ℤ) ^ 2 ≥ 0 := by
    rw [h8eq]; nlinarith [hsq]
  have hdm := Nat.div_add_mod (b * b) 8
  have hlt := Nat.mod_lt (b * b) (by norm_num : 0 < 8)
  have hbb : (b : ℤ) ^ 2 = ((b * b : ℕ) : ℤ) := by push_cast; ring
  rw [hbb] at h8
  have hcastdm : ((b * b : ℕ) : ℤ) = 8 * (((b * b / 8 : ℕ) : ℤ)) + (((b * b % 8 : ℕ) : ℤ)) := by
    exact_mod_cast hdm.symm
  have hmodlt : (((b * b % 8 : ℕ) : ℤ)) < 8 := by exact_mod_cast hlt
  have hmodnn : (0 : ℤ) ≤ (((b * b % 8 : ℕ) : ℤ)) := by positivity
  have hfin : n + (((b * b / 8 : ℕ) : ℤ)) ≥ 0 := by omega
  linarith



lemma L2_attainment (q : ℕ) (hq : 4 ≤ q) :
    ∃ k, 1 ≤ k ∧ k ≤ q ∧ L2term q k = L2formula q := by
  set u := q / 4
  set r := q % 4
  have hqr : q = 4 * u + r := by omega
  have hrlt : r < 4 := by omega
  have hu : 1 ≤ u := by omega
  refine ⟨3 * u + r, by omega, by omega, ?_⟩
  have hlarge : ¬ (3 * u + r) ≤ (q + 1) / 2 := by omega
  unfold L2term L2formula
  rw [if_neg hlarge]
  have hsq2 : (q - 2) * (q - 2) / 8 = u * (2 * u + r - 2) := by
    rw [show q - 2 = 4*u + r - 2 by omega]
    exact div8_poly u r hrlt hu
  rw [hsq2]
  have hqcast : (q : ℤ) = 4 * (u : ℤ) + (r : ℤ) := by omega
  have hkcast : ((3 * u + r : ℕ) : ℤ) = 3 * (u : ℤ) + (r : ℤ) := by push_cast; ring
  rw [hqcast, hkcast]
  have hR : ((u * (2*u + r - 2) : ℕ) : ℤ) = (u:ℤ) * (2*(u:ℤ) + (r:ℤ) - 2) := by
    have hsub : ((2*u + r - 2 : ℕ) : ℤ) = 2*(u:ℤ) + (r:ℤ) - 2 := by omega
    rw [Nat.cast_mul, hsub]
  rw [hR]
  ring

theorem L2_isLeast (q : ℕ) (hq : 4 ≤ q) :
    IsLeast {v : ℤ | ∃ k, 1 ≤ k ∧ k ≤ q ∧ v = L2term q k} (L2formula q) := by
  constructor
  · obtain ⟨k, h1, h2, h3⟩ := L2_attainment q hq
    exact ⟨k, h1, h2, h3.symm⟩
  · rintro v ⟨k, hk1, hkq, rfl⟩
    by_cases hk : k ≤ (q + 1) / 2
    · have hpos := L2term_small_pos q k hq hk1 hk
      unfold L2formula
      have hnonpos : -((((q - 2) * (q - 2)) / 8 : ℕ) : ℤ) ≤ 0 := by
        have : (0 : ℤ) ≤ ((((q - 2) * (q - 2)) / 8 : ℕ) : ℤ) := by positivity
        linarith
      linarith
    · exact L2term_large_lower q k hq hkq hk

lemma Icc_one_nonempty {q : ℕ} (hq : 1 ≤ q) : (Finset.Icc 1 q).Nonempty := by
  refine ⟨1, ?_⟩
  simp [hq]

theorem Bq2_closed (q : ℕ) (hq : 4 ≤ q) :
    (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => B2term q k) = B2formula q := by
  have hleast := B2_isLeast q hq
  apply le_antisymm
  · obtain ⟨k, hk1, hkq, hkval⟩ := hleast.1
    have hmem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨hk1, hkq⟩
    have hle : (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => B2term q k) ≤ B2term q k :=
      Finset.inf'_le (f := fun k => B2term q k) hmem
    calc (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => B2term q k)
        ≤ B2term q k := hle
      _ = B2formula q := hkval.symm
  · apply Finset.le_inf'
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hleast.2 ⟨k, hk.1, hk.2, rfl⟩

theorem Lq2_closed (q : ℕ) (hq : 4 ≤ q) :
    (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => L2term q k) = L2formula q := by
  have hleast := L2_isLeast q hq
  apply le_antisymm
  · obtain ⟨k, hk1, hkq, hkval⟩ := hleast.1
    have hmem : k ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨hk1, hkq⟩
    have hle : (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => L2term q k) ≤ L2term q k :=
      Finset.inf'_le (f := fun k => L2term q k) hmem
    calc (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => L2term q k)
        ≤ L2term q k := hle
      _ = L2formula q := hkval.symm
  · apply Finset.le_inf'
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hleast.2 ⟨k, hk.1, hk.2, rfl⟩

/-- `f(q,D) = 2 ceil(q/(D+1)) - D - 3 + gcd(q,D+1)` from Theorem 3.4. -/
def fn2 (q D : ℕ) : ℤ :=
  2 * (((q + D) / (D + 1) : ℕ) : ℤ) - (D : ℤ) - 3 + (Nat.gcd q (D + 1) : ℤ)

lemma fn2_ge_neg_D (q D : ℕ) (hq : 1 ≤ q) : -(D : ℤ) ≤ fn2 q D := by
  unfold fn2
  have hceil : 1 ≤ (q + D) / (D + 1) := by
    apply Nat.le_div_iff_mul_le (by omega : 0 < D + 1) |>.2
    omega
  have hg : 1 ≤ Nat.gcd q (D + 1) := Nat.gcd_pos_of_pos_left (D + 1) (by omega)
  omega

lemma B2_le_L2 (q : ℕ) (hq : 4 ≤ q) : B2formula q ≤ L2formula q := by
  unfold B2formula L2formula
  have hq45 : q = 4 ∨ q = 5 ∨ 6 ≤ q := by omega
  rcases hq45 with rfl | rfl | hq6
  · norm_num
  · norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
    have hm : 3 ≤ m := by omega
    have h1 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
    have h2 : (m + 1) * (m + 1) / 8 ≤ (2 * (m * m)) / 8 :=
      Nat.div_le_div_right h1
    have h3 : (2 * (m * m)) / 8 = m * m / 4 := by
      have := Nat.mul_div_mul_left (m := 2) (m * m) 4 (by norm_num : 0 < 2)
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have h4 : (m + 1) * (m + 1) / 8 ≤ m * m / 4 := by omega
    have h4z : (((m + 1) * (m + 1) / 8 : ℕ) : ℤ) ≤ (((m * m / 4 : ℕ) : ℤ)) := by
      exact_mod_cast h4
    have e1 : m + 3 - 2 = m + 1 := by omega
    have e2 : m + 3 - 3 = m := by omega
    rw [e1, e2]
    exact neg_le_neg h4z

lemma L2formula_ge_neg_pred (q : ℕ) (hq : 13 ≤ q) :
    -((q - 1 : ℕ) : ℤ) ≥ L2formula q + 2 := by
  unfold L2formula
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 2 := ⟨q - 2, by omega⟩
  have hb : 11 ≤ b := by omega
  have hpoly : 8 * (b + 3) ≤ b * b := by nlinarith [sq_nonneg (b - 11)]
  have hdiv : b + 3 ≤ b * b / 8 := by
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 8)).2 (by omega)
  have hdivz : ((b + 3 : ℕ) : ℤ) ≤ (((b * b / 8 : ℕ) : ℤ)) := by exact_mod_cast hdiv
  have e1 : b + 2 - 2 = b := by omega
  have e2 : b + 2 - 1 = b + 1 := by omega
  rw [e1, e2]
  omega

lemma fn2_ge_L_plus_two (q D : ℕ) (hq : 13 ≤ q) (hD : D ≤ q - 1) :
    L2formula q + 2 ≤ fn2 q D := by
  have h1 := fn2_ge_neg_D q D (by omega)
  have h2 : -(D : ℤ) ≥ -((q - 1 : ℕ) : ℤ) := by omega
  have h3 := L2formula_ge_neg_pred q hq
  linarith

def hitB (q D : ℕ) : Prop :=
  (q = 4 ∧ (D = 2 ∨ D = 3)) ∨ (q = 5 ∧ D = 3) ∨ (q = 6 ∧ D = 4)

def hitB1 (q D : ℕ) : Prop :=
  (q = 5 ∧ (D = 2 ∨ D = 4)) ∨ (q = 7 ∧ D = 5)

def hitL (q D : ℕ) : Prop :=
  (q = 4 ∧ (D = 2 ∨ D = 3)) ∨ (q = 5 ∧ D = 3) ∨ (q = 6 ∧ D = 4) ∨
    (q = 7 ∧ D = 5) ∨ (q = 8 ∧ D = 6)

def hitL1 (q D : ℕ) : Prop :=
  (q = 5 ∧ (D = 2 ∨ D = 4)) ∨ (q = 7 ∧ D = 4) ∨ (q = 9 ∧ D = 7)

lemma near_attainment_finite :
    ∀ q : ℕ, 4 ≤ q → q ≤ 12 → ∀ D : ℕ, 1 ≤ D → D ≤ q - 1 →
      (fn2 q D = B2formula q ↔ hitB q D) ∧
      (fn2 q D = B2formula q + 1 ↔ hitB1 q D) ∧
      (fn2 q D = L2formula q ↔ hitL q D) ∧
      (fn2 q D = L2formula q + 1 ↔ hitL1 q D) := by
  intro q hq1 hq2 D hD1 hDq
  interval_cases q <;> interval_cases D <;>
    simp [fn2, B2formula, L2formula, hitB, hitB1, hitL, hitL1] <;> decide

theorem near_attainment_all_q (q D : ℕ) (hq : 4 ≤ q) (hD1 : 1 ≤ D) (hDq : D ≤ q - 1) :
    (fn2 q D = B2formula q ↔ hitB q D) ∧
    (fn2 q D = B2formula q + 1 ↔ hitB1 q D) ∧
    (fn2 q D = L2formula q ↔ hitL q D) ∧
    (fn2 q D = L2formula q + 1 ↔ hitL1 q D) := by
  by_cases h12 : q ≤ 12
  · exact near_attainment_finite q hq h12 D hD1 hDq
  · have hq13 : 13 ≤ q := by omega
    have hlow := fn2_ge_L_plus_two q D hq13 hDq
    have hBL := B2_le_L2 q hq
    have hqfalse : ¬ (q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9) := by omega
    constructor
    · constructor
      · intro h; rw [h] at hlow; linarith
      · intro h; unfold hitB at h; omega
    · constructor
      · constructor
        · intro h; rw [h] at hlow; linarith
        · intro h; unfold hitB1 at h; omega
      · constructor
        · constructor
          · intro h; rw [h] at hlow; linarith
          · intro h; unfold hitL at h; omega
        · constructor
          · intro h; rw [h] at hlow; linarith
          · intro h; unfold hitL1 at h; omega


/-- The near-attainment classification expressed directly with the two
band minima `B_q(2)` and `L_q(2)`. -/
theorem near_attainment_min_form (q D : ℕ) (hq : 4 ≤ q) (hD1 : 1 ≤ D) (hDq : D ≤ q - 1) :
    (fn2 q D = (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => B2term q k) ↔ hitB q D) ∧
    (fn2 q D = (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => B2term q k) + 1 ↔ hitB1 q D) ∧
    (fn2 q D = (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => L2term q k) ↔ hitL q D) ∧
    (fn2 q D = (Finset.Icc 1 q).inf' (Icc_one_nonempty (by omega)) (fun k => L2term q k) + 1 ↔ hitL1 q D) := by
  rw [Bq2_closed q hq, Lq2_closed q hq]
  exact near_attainment_all_q q D hq hD1 hDq

#print axioms Bq2_closed
#print axioms Lq2_closed
#print axioms near_attainment_all_q
#print axioms near_attainment_min_form
