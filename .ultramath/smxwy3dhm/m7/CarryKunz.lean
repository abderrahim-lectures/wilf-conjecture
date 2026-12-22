import Mathlib
import NumericalSemigroup.Basic

/-!
# Carry-form Kunz criterion for numerical semigroups

Formalisation of Theorem 1.1 (carry-form Kunz realisability criterion),
Theorem 1.2(1) (exact carry formula) and Lemma 2.1 (level-sumset
inclusion) of `results/realisability-additive.md`, together with the
Cauchy--Davenport consequence and the non-realisability of the formal
type-II signature at `q = 5, m = 71`.

All arithmetic is exact integer/natural arithmetic; no floating point.
-/

namespace CarryKunz

open scoped Pointwise

/-! ## Basic definitions -/

/-- The level carry indicator `ε_i = 1` iff `i + ρ ≥ m`. -/
def eps (m rho i : ℕ) : ℕ := if m ≤ i + rho then 1 else 0

/-- The top residue `r* = m - 1 - ρ`. -/
def rstar (m rho : ℕ) : ℕ := m - 1 - rho

/-- The Apéry element attached to residue `i` by Kunz coordinates `x`. -/
def wval (m : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := i + m * x i

/-- A candidate Kunz coordinate vector `x : ℕ → ℕ` is admissible for
multiplicity `m`, depth `q` and `ρ` if it satisfies the conditions of
Theorem 1.1 in `x`-form.  Only the values at `0 ≤ i < m` are constrained;
the values at `i ≥ m` are irrelevant (the hypotheses only access `i < m`,
`(i+j) % m < m` and `r* < m`). -/
def Admissible (m q rho : ℕ) (x : ℕ → ℕ) : Prop :=
  2 ≤ m ∧ 1 ≤ q ∧ rho < m ∧
  x 0 = 0 ∧
  (∀ i, 1 ≤ i → i < m → 1 ≤ x i) ∧
  (∀ i j, i < m → j < m →
    x ((i + j) % m) ≤ x i + x j + (if m ≤ i + j then 1 else 0)) ∧
  x (rstar m rho) = q ∧
  (∀ i, i < m → x i + eps m rho i ≤ q)

/-! ## Elementary lemmas on `eps`, `rstar`, `wval` -/

section Basic

variable {m q rho : ℕ} {x : ℕ → ℕ}

lemma two_le_of_admissible (h : Admissible m q rho x) : 2 ≤ m := h.1
lemma one_le_q_of_admissible (h : Admissible m q rho x) : 1 ≤ q := h.2.1
lemma rho_lt_of_admissible (h : Admissible m q rho x) : rho < m := h.2.2.1

lemma eps_zero (hrho : rho < m) : eps m rho 0 = 0 := by
  unfold eps
  rw [if_neg]
  omega

lemma rstar_lt (hrho : rho < m) : rstar m rho < m := by
  unfold rstar
  omega

lemma rstar_add_rho (hrho : rho < m) : rstar m rho + rho = m - 1 := by
  unfold rstar
  omega

lemma eps_rstar (hrho : rho < m) : eps m rho (rstar m rho) = 0 := by
  unfold eps
  rw [if_neg]
  have := rstar_add_rho (m := m) (rho := rho) hrho
  omega

lemma eps_eq_zero {i : ℕ} (h : i + rho < m) : eps m rho i = 0 := by
  unfold eps
  rw [if_neg]
  omega

lemma eps_eq_one {i : ℕ} (h : m ≤ i + rho) : eps m rho i = 1 := by
  unfold eps
  rw [if_pos h]

lemma wval_mod (m : ℕ) (x : ℕ → ℕ) {i : ℕ} (hi : i < m) :
    wval m x i % m = i := by
  unfold wval
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

lemma wval_zero {x : ℕ → ℕ} (hx0 : x 0 = 0) : wval m x 0 = 0 := by
  simp [wval, hx0]

lemma wval_pos {x : ℕ → ℕ} {i : ℕ} (hx : 1 ≤ x i) :
    m ≤ wval m x i := by
  unfold wval
  have hmul : m ≤ m * x i := by
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * x i := Nat.mul_le_mul_left m hx
  omega

/-- Decomposition of `i + j` modulo `m` for `i, j < m`. -/
lemma add_eq_mod_add_mul (hm : 2 ≤ m) {i j : ℕ} (hi : i < m) (hj : j < m) :
    i + j = (i + j) % m + m * (if m ≤ i + j then 1 else 0) := by
  by_cases h : m ≤ i + j
  · rw [if_pos h]
    have hmod : (i + j) % m = i + j - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]
      omega
    omega
  · rw [if_neg h]
    have hmod : (i + j) % m = i + j := Nat.mod_eq_of_lt (by omega)
    omega

/-- The Kunz inequality `w_{c0} ≤ w_i + w_j` in the form of an exact
difference. -/
lemma wval_add_eq (h : Admissible m q rho x) {i j : ℕ} (hi : i < m) (hj : j < m) :
    wval m x ((i + j) % m) +
        m * (x i + x j + (if m ≤ i + j then 1 else 0) - x ((i + j) % m)) =
      wval m x i + wval m x j := by
  rcases h with ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  set c0 := (i + j) % m with hc0def
  set δ := (if m ≤ i + j then 1 else 0) with hδdef
  have hk : x c0 ≤ x i + x j + δ := hkunz i j hi hj
  have hsum : i + j = c0 + m * δ := add_eq_mod_add_mul hm hi hj
  have hinner : x c0 + (x i + x j + δ - x c0) = x i + x j + δ := by omega
  calc
    wval m x c0 + m * (x i + x j + δ - x c0)
        = c0 + m * (x c0 + (x i + x j + δ - x c0)) := by
          unfold wval; ring
    _ = c0 + m * (x i + x j + δ) := by rw [hinner]
    _ = c0 + m * δ + m * (x i + x j) := by ring
    _ = i + j + m * (x i + x j) := by rw [← hsum]
    _ = wval m x i + wval m x j := by unfold wval; ring

/-- Consequence: the carrier defined by `x` is closed under addition. -/
lemma carrier_add (h : Admissible m q rho x) {a b : ℕ}
    (ha : ∃ i, i < m ∧ ∃ t : ℕ, a = wval m x i + t * m)
    (hb : ∃ j, j < m ∧ ∃ t : ℕ, b = wval m x j + t * m) :
    ∃ k, k < m ∧ ∃ t : ℕ, a + b = wval m x k + t * m := by
  rcases ha with ⟨i, hi, t1, rfl⟩
  rcases hb with ⟨j, hj, t2, rfl⟩
  refine ⟨(i + j) % m, Nat.mod_lt _ (by have := h.1; omega),
    (x i + x j + (if m ≤ i + j then 1 else 0) - x ((i + j) % m)) + t1 + t2, ?_⟩
  have hw := wval_add_eq h hi hj
  calc
    wval m x i + t1 * m + (wval m x j + t2 * m)
        = wval m x i + wval m x j + (t1 + t2) * m := by ring
    _ = wval m x ((i + j) % m) +
          m * (x i + x j + (if m ≤ i + j then 1 else 0) - x ((i + j) % m)) +
          (t1 + t2) * m := by rw [← hw]
    _ = wval m x ((i + j) % m) +
          ((x i + x j + (if m ≤ i + j then 1 else 0) - x ((i + j) % m)) + t1 + t2) * m := by
          ring

end Basic

/-! ## Forward direction: constructing a numerical semigroup -/

section Forward

variable {m q rho : ℕ} {x : ℕ → ℕ}

/-- The carrier of the constructed semigroup: Apéry elements plus multiples of `m`. -/
def carrierSet (m : ℕ) (x : ℕ → ℕ) : Set ℕ :=
  {n | ∃ i, i < m ∧ ∃ t : ℕ, n = wval m x i + t * m}

lemma mem_carrierSet_iff (m : ℕ) (x : ℕ → ℕ) {n : ℕ} :
    n ∈ carrierSet m x ↔ ∃ i, i < m ∧ ∃ t : ℕ, n = wval m x i + t * m := Iff.rfl

lemma carrierSet_zero (h : Admissible m q rho x) : 0 ∈ carrierSet m x := by
  rcases h with ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  exact ⟨0, by omega, 0, by simp [wval_zero hx0]⟩

lemma carrierSet_add (h : Admissible m q rho x) {a b : ℕ}
    (ha : a ∈ carrierSet m x) (hb : b ∈ carrierSet m x) :
    a + b ∈ carrierSet m x := carrier_add h ha hb

/-- The top Apéry element `w_{r*}` equals `c + m - 1`. -/
lemma wval_rstar_eq (h : Admissible m q rho x) :
    wval m x (rstar m rho) = q * m - rho + m - 1 := by
  rcases h with ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  unfold wval
  rw [hrstar]
  have hmq : m ≤ m * q := by nlinarith
  have hcomm : q * m = m * q := Nat.mul_comm q m
  unfold rstar
  omega

lemma wval_le_wtop (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    wval m x i ≤ m - 1 - rho + m * q := by
  rcases h with ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  have hxi := hxq i hi
  by_cases he : i + rho < m
  · have heps : eps m rho i = 0 := eps_eq_zero he
    rw [heps] at hxi
    have hxi' : x i ≤ q := by omega
    have hmul : m * x i ≤ m * q := Nat.mul_le_mul_left m hxi'
    have hi_le : i ≤ m - 1 - rho := by omega
    unfold wval
    omega
  · have heps : eps m rho i = 1 := eps_eq_one (by omega)
    rw [heps] at hxi
    have hxi' : x i ≤ q - 1 := by omega
    have hmul : m * x i ≤ m * (q - 1) := Nat.mul_le_mul_left m hxi'
    have hmul' : m * (q - 1) = m * q - m := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hmq : m ≤ m * q := by nlinarith
    have hi_le : i ≤ m - 1 := by omega
    have hr : rho ≤ m - 1 := by omega
    unfold wval
    omega

/-- Every integer at least the conductor `c = q m - ρ` lies in the carrier. -/
lemma carrierSet_mem_of_ge (h : Admissible m q rho x) {n : ℕ}
    (hn : q * m - rho ≤ n) : n ∈ carrierSet m x := by
  rcases h with ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  set c := q * m - rho with hc
  set i := n % m with hi_def
  have hi : i < m := by
    rw [hi_def]
    exact Nat.mod_lt _ (by omega)
  have hwtop : wval m x i ≤ m - 1 - rho + m * q :=
    wval_le_wtop ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩ hi
  have hn_decomp : n = i + m * (n / m) := by
    rw [hi_def]
    have hdm := Nat.div_add_mod n m
    omega
  have hwi_le_n : wval m x i ≤ n := by
    by_contra hnot
    have hlt : n < wval m x i := Nat.lt_of_not_ge hnot
    have hw_eq : wval m x i = i + m * x i := rfl
    have hdiv_lt : n / m < x i := by
      have h1 : i + m * (n / m) < i + m * x i := by
        rw [← hn_decomp, ← hw_eq]
        exact hlt
      have h2 : m * (n / m) < m * x i := Nat.lt_of_add_lt_add_left h1
      exact (Nat.mul_lt_mul_left (by omega : 0 < m)).mp h2
    have hge : wval m x i ≥ n + m := by
      have hxge : x i ≥ n / m + 1 := by omega
      have hmul : m * x i ≥ m * (n / m + 1) := Nat.mul_le_mul_left m hxge
      have hrew : m * (n / m + 1) = m * (n / m) + m := by ring
      rw [hw_eq]
      omega
    have hwc : q * m - rho + m - 1 = m - 1 - rho + m * q := by
      have hmq : m ≤ m * q := by nlinarith
      have hcomm : q * m = m * q := Nat.mul_comm q m
      omega
    omega
  have hdiff : n = wval m x i + (n / m - x i) * m := by
    have hxle : x i ≤ n / m := by
      have hw_eq : wval m x i = i + m * x i := rfl
      have h1 : i + m * x i ≤ i + m * (n / m) := by
        rw [← hw_eq, ← hn_decomp]
        exact hwi_le_n
      have h2 : m * x i ≤ m * (n / m) := Nat.le_of_add_le_add_left h1
      exact (Nat.mul_le_mul_left_iff (by omega : 0 < m)).mp h2
    have hw_eq : wval m x i = i + m * x i := rfl
    have hsub : (n / m - x i) * m = m * (n / m) - m * x i := by
      rw [Nat.mul_comm (n / m - x i) m, Nat.mul_sub_left_distrib]
    have h1 : wval m x i + (n / m - x i) * m = i + m * (n / m) := by
      rw [hsub, hw_eq]
      have hmul : m * x i ≤ m * (n / m) := Nat.mul_le_mul_left m hxle
      omega
    rw [h1, ← hn_decomp]
  exact ⟨i, hi, n / m - x i, hdiff⟩

/-- The complement of the carrier is finite (all integers `≥ c` are in). -/
lemma carrierSet_finite_compl (h : Admissible m q rho x) :
    {n : ℕ | n ∉ carrierSet m x}.Finite := by
  have hsub : {n : ℕ | n ∉ carrierSet m x} ⊆ ↑(Finset.range (q * m - rho)) := by
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hn (carrierSet_mem_of_ge h (by omega))
  exact (Finset.finite_toSet _).subset hsub

/-- The conductor `c = q m - ρ` is not in the carrier. -/
lemma carrierSet_gap_top (h : Admissible m q rho x) :
    q * m - rho - 1 ∉ carrierSet m x := by
  rcases h with ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  intro hmem
  rcases hmem with ⟨i, hi, t, heq⟩
  have hw_le : wval m x i ≤ q * m - rho - 1 := by
    rw [heq]
    omega
  have hmod_eq : i = (q * m - rho - 1) % m := by
    have h1 := congrArg (· % m) heq
    have h2 : (wval m x i + t * m) % m = i := by
      rw [Nat.mul_comm t m, Nat.add_mul_mod_self_left, wval_mod m x hi]
    rw [h2] at h1
    exact h1.symm
  have hmod_r : (q * m - rho - 1) % m = rstar m rho := by
    unfold rstar
    have hq1 : q = (q - 1) + 1 := by omega
    rw [hq1, Nat.add_mul, Nat.one_mul]
    have harith : (q - 1) * m + m - rho - 1 = m * (q - 1) + (m - 1 - rho) := by
      rw [Nat.mul_comm (q - 1) m]
      have : rho ≤ m - 1 := by omega
      omega
    rw [harith]
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hir : i = rstar m rho := by rw [hmod_eq, hmod_r]
  have hw_eq : wval m x i = q * m - rho + m - 1 := by
    rw [hir]
    exact wval_rstar_eq ⟨hm, hq, hrho, hx0, hx1, hkunz, hrstar, hxq⟩
  omega

section Projections

/-! Projection lemmas for `Admissible`. -/
variable {m q rho : ℕ} {x : ℕ → ℕ}

lemma adm_hm (h : Admissible m q rho x) : 2 ≤ m := h.1
lemma adm_hq (h : Admissible m q rho x) : 1 ≤ q := h.2.1
lemma adm_hrho (h : Admissible m q rho x) : rho < m := h.2.2.1
lemma adm_hx0 (h : Admissible m q rho x) : x 0 = 0 := h.2.2.2.1
lemma adm_hx1 (h : Admissible m q rho x) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    1 ≤ x i := h.2.2.2.2.1 i hi1 him
lemma adm_hkunz (h : Admissible m q rho x) {i j : ℕ} (hi : i < m) (hj : j < m) :
    x ((i + j) % m) ≤ x i + x j + (if m ≤ i + j then 1 else 0) :=
  h.2.2.2.2.2.1 i j hi hj
lemma adm_hrstar (h : Admissible m q rho x) : x (rstar m rho) = q := h.2.2.2.2.2.2.1
lemma adm_hxq (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    x i + eps m rho i ≤ q := h.2.2.2.2.2.2.2 i hi

end Projections

/-- The constructed carrier has no positive element below `m`. -/
lemma carrierSet_no_small_pos (h : Admissible m q rho x) {n : ℕ}
    (hn : n ∈ carrierSet m x) (hpos : 0 < n) (hlt : n < m) : False := by
  rcases hn with ⟨i, hi, t, rfl⟩
  have hm := adm_hm h
  have hx0 := adm_hx0 h
  by_cases hi0 : i = 0
  · subst hi0
    rw [wval_zero hx0, Nat.zero_add] at hpos hlt
    have ht : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      subst this
      simp at hpos
    have : m ≤ t * m := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ t * m := Nat.mul_le_mul_right m ht
    omega
  · have hxi : 1 ≤ x i := adm_hx1 h (by omega) hi
    have hw : m ≤ wval m x i := wval_pos hxi
    omega

/-- The numerical semigroup constructed from an admissible `x`. -/
def toNS (h : Admissible m q rho x) : NumericalSemigroup.NS where
  carrier := carrierSet m x
  zero_mem := carrierSet_zero h
  add_mem := fun ha hb => carrierSet_add h ha hb
  finite_compl := carrierSet_finite_compl h
  exists_gap := ⟨q * m - rho - 1, carrierSet_gap_top h⟩

lemma toNS_mult (h : Admissible m q rho x) : (toNS h).mult = m := by
  have hm := adm_hm h
  have hx0 := adm_hx0 h
  have hmem_m : m ∈ carrierSet m x := by
    refine ⟨0, by omega, 1, ?_⟩
    rw [wval_zero hx0]
    simp
  have hle : (toNS h).mult ≤ m := by
    apply NumericalSemigroup.NS.mult_le
    · exact hmem_m
    · omega
  have hpos : 0 < (toNS h).mult := (toNS h).mult_pos
  by_contra hne
  have hlt : (toNS h).mult < m := lt_of_le_of_ne hle hne
  exact carrierSet_no_small_pos h (toNS h).mult_mem hpos hlt

lemma toNS_conductor (h : Admissible m q rho x) :
    (toNS h).conductor = q * m - rho := by
  have hm := adm_hm h
  have hq := adm_hq h
  have hrho := adm_hrho h
  have hgap : q * m - rho - 1 ∉ (toNS h) := carrierSet_gap_top h
  have hfrob_le : (toNS h).frob ≤ q * m - rho - 1 := by
    have h1 : q * m - rho - 1 ≤ (toNS h).frob := (toNS h).le_frob hgap
    have h2 : (toNS h).frob < q * m - rho := by
      by_contra hnot
      have hge : q * m - rho ≤ (toNS h).frob := by omega
      exact (toNS h).frob_not_mem (carrierSet_mem_of_ge h hge)
    omega
  have hfrob_ge : q * m - rho - 1 ≤ (toNS h).frob := (toNS h).le_frob hgap
  have hcon : (toNS h).conductor = (toNS h).frob + 1 := rfl
  have hqm : m ≤ q * m := by nlinarith
  omega

lemma toNS_q (h : Admissible m q rho x) : (toNS h).q = q := by
  have hm := adm_hm h
  have hq := adm_hq h
  have hrho := adm_hrho h
  have hmult : (toNS h).mult = m := toNS_mult h
  have hcon : (toNS h).conductor = q * m - rho := toNS_conductor h
  unfold NumericalSemigroup.NS.q
  rw [hcon, hmult]
  have harith : q * m - rho + m - 1 = m * q + (m - 1 - rho) := by
    have hcomm : q * m = m * q := Nat.mul_comm q m
    have hmq : m ≤ m * q := by nlinarith
    omega
  rw [harith, Nat.mul_add_div (by omega : 0 < m)]
  have hlt : m - 1 - rho < m := by omega
  rw [Nat.div_eq_of_lt hlt]
  omega

lemma toNS_rho (h : Admissible m q rho x) : (toNS h).rho = rho := by
  have hm := adm_hm h
  have hq := adm_hq h
  have hrho := adm_hrho h
  have hmult : (toNS h).mult = m := toNS_mult h
  have hcon : (toNS h).conductor = q * m - rho := toNS_conductor h
  have hqq : (toNS h).q = q := toNS_q h
  unfold NumericalSemigroup.NS.rho
  rw [hmult, hqq, hcon]
  have hmq : m ≤ q * m := by nlinarith
  omega

/-- The Apéry representative of the constructed semigroup is `w_i`. -/
lemma toNS_aperyRep (h : Admissible m q rho x) (i : Fin m) :
    (toNS h).aperyRep (Fin.cast (toNS_mult h).symm i) = wval m x i.1 := by
  have hm := adm_hm h
  have hmult : (toNS h).mult = m := toNS_mult h
  have hi : i.1 < m := i.2
  let i' : Fin (toNS h).mult := Fin.cast hmult.symm i
  have hi' : i'.1 = i.1 := rfl
  have hmem : wval m x i.1 ∈ (toNS h) := ⟨i.1, hi, 0, by ring⟩
  have hmod : (wval m x i.1) % (toNS h).mult = i.1 := by
    have h1 : (wval m x i.1) % (toNS h).mult = (wval m x i.1) % m :=
      congrArg (fun t => (wval m x i.1) % t) hmult
    rw [h1, wval_mod m x hi]
  have hle : (toNS h).aperyRep i' ≤ wval m x i.1 :=
    (toNS h).aperyRep_le i' hmem hmod
  have hrep : (toNS h).aperyRep i' ∈ carrierSet m x := (toNS h).aperyRep_spec i' |>.1
  rcases hrep with ⟨j, hj, t, heq⟩
  have hapmod : (toNS h).aperyRep i' % m = i.1 := by
    have h1 := (toNS h).aperyRep_mod i'
    have h2 : (toNS h).aperyRep i' % (toNS h).mult = (toNS h).aperyRep i' % m :=
      congrArg (fun t => (toNS h).aperyRep i' % t) hmult
    rw [h2] at h1
    exact h1
  have hj_eq : j = i.1 := by
    have hmod2 : (wval m x j + t * m) % m = j := by
      rw [Nat.mul_comm t m, Nat.add_mul_mod_self_left, wval_mod m x hj]
    rw [← heq, hapmod] at hmod2
    exact hmod2.symm
  subst hj_eq
  have hge : wval m x i.1 ≤ (toNS h).aperyRep i' := by
    rw [heq]
    omega
  exact le_antisymm hle hge

end Forward

/-! ## Converse direction: from a numerical semigroup to admissible `x` -/

section Converse

open NumericalSemigroup

variable {m q rho : ℕ}

lemma sub_one_mod_eq_rstar (hm : 2 ≤ m) (hq : 1 ≤ q) (hrho : rho < m) :
    (q * m - rho - 1) % m = rstar m rho := by
  unfold rstar
  have hq1 : q = (q - 1) + 1 := by omega
  rw [hq1, Nat.add_mul, Nat.one_mul]
  have harith : (q - 1) * m + m - rho - 1 = m * (q - 1) + (m - 1 - rho) := by
    rw [Nat.mul_comm (q - 1) m]
    have : rho ≤ m - 1 := by omega
    omega
  rw [harith, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

lemma aperyRep_mod_m (S : NumericalSemigroup.NS) (hS : S.mult = m) (i : Fin m) :
    S.aperyRep (Fin.cast hS.symm i) % m = i.1 := by
  have h := S.aperyRep_mod (Fin.cast hS.symm i)
  have h2 : S.aperyRep (Fin.cast hS.symm i) % S.mult = S.aperyRep (Fin.cast hS.symm i) % m :=
    congrArg (fun t => S.aperyRep (Fin.cast hS.symm i) % t) hS
  rw [h2] at h
  simpa using h

/-- The Kunz coordinate vector extracted from a numerical semigroup `S`
whose multiplicity equals `m`. -/
noncomputable def xOf (S : NumericalSemigroup.NS) (m : ℕ) (hS : S.mult = m) (i : ℕ) : ℕ :=
  if h : i < m then S.aperyRep (Fin.cast hS.symm ⟨i, h⟩) / m else 0

lemma xOf_eq (S : NumericalSemigroup.NS) (hS : S.mult = m) {i : ℕ} (hi : i < m) :
    xOf S m hS i = S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) / m := by
  simp [xOf, hi]

lemma add_mul_xOf (S : NumericalSemigroup.NS) (hS : S.mult = m) {i : ℕ} (hi : i < m) :
    i + m * xOf S m hS i = S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) := by
  rw [xOf_eq S hS hi]
  have hmod := aperyRep_mod_m S hS ⟨i, hi⟩
  have hmod' : S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) % m = i := by
    simpa using hmod
  have hdm := Nat.div_add_mod (S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩)) m
  omega

/-- Converse of the carry-form criterion: the Kunz coordinates extracted
from a numerical semigroup are admissible. -/
lemma admissible_of_ns (S : NumericalSemigroup.NS) (hm : 2 ≤ m) (hq : 1 ≤ q) (hrho : rho < m)
    (hS : S.mult = m) (hcon : S.conductor = q * m - rho) (x : ℕ → ℕ)
    (hx : ∀ i : Fin m, S.aperyRep (Fin.cast hS.symm i) = i.1 + m * x i.1) :
    Admissible m q rho x := by
  have hmpos : 0 < m := by omega
  have hperm : ∀ (i : ℕ) (hi : i < m), S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) = i + m * x i := by
    intro i hi
    exact hx ⟨i, hi⟩
  refine ⟨hm, hq, hrho, ?_, ?_, ?_, ?_, ?_⟩
  · -- x 0 = 0
    have h0 := hperm 0 hmpos
    have hmem0 : (0 : ℕ) ∈ S := S.zero_mem
    have hmod0 : (0 : ℕ) % S.mult = (Fin.cast hS.symm ⟨0, hmpos⟩).1 := by
      simp
    have hle := S.aperyRep_le (Fin.cast hS.symm ⟨0, hmpos⟩) hmem0 hmod0
    have hap0 : S.aperyRep (Fin.cast hS.symm ⟨0, hmpos⟩) = 0 := Nat.le_zero.mp hle
    rw [hap0] at h0
    nlinarith
  · -- x i ≥ 1 for 1 ≤ i < m
    intro i hi1 him
    have hw_eq := hperm i him
    have hw_mem : S.aperyRep (Fin.cast hS.symm ⟨i, him⟩) ∈ S :=
      (S.aperyRep_spec (Fin.cast hS.symm ⟨i, him⟩)).1
    have hle := S.mult_le hw_mem (by omega : 0 < S.aperyRep (Fin.cast hS.symm ⟨i, him⟩))
    have hmle : m ≤ S.aperyRep (Fin.cast hS.symm ⟨i, him⟩) := by omega
    rw [hw_eq] at hmle
    by_contra hxi
    have hzero : x i = 0 := by omega
    rw [hzero, mul_zero, add_zero] at hmle
    omega
  · -- Kunz inequalities
    intro i j hi hj
    set δ := (if m ≤ i + j then 1 else 0) with hδdef
    set c0 := (i + j) % m with hc0def
    have hc0 : c0 < m := Nat.mod_lt _ hmpos
    have hwi : S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) = i + m * x i := hperm i hi
    have hwj : S.aperyRep (Fin.cast hS.symm ⟨j, hj⟩) = j + m * x j := hperm j hj
    have hwc : S.aperyRep (Fin.cast hS.symm ⟨c0, hc0⟩) = c0 + m * x c0 := hperm c0 hc0
    have hmem : S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) +
        S.aperyRep (Fin.cast hS.symm ⟨j, hj⟩) ∈ S :=
      S.add_mem (S.aperyRep_spec _).1 (S.aperyRep_spec _).1
    have hmod : (S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) +
        S.aperyRep (Fin.cast hS.symm ⟨j, hj⟩)) % S.mult = (Fin.cast hS.symm ⟨c0, hc0⟩).1 := by
      rw [Nat.add_mod, S.aperyRep_mod, S.aperyRep_mod]
      simp only [Fin.cast_mk]
      simpa [hS] using hc0def.symm
    have hle := S.aperyRep_le (Fin.cast hS.symm ⟨c0, hc0⟩) hmem hmod
    rw [hwc, hwi, hwj] at hle
    have hsum : i + j = c0 + m * δ := add_eq_mod_add_mul hm hi hj
    have hR : i + m * x i + (j + m * x j) = c0 + m * (δ + x i + x j) := by
      calc i + m * x i + (j + m * x j) = (i + j) + m * (x i + x j) := by ring
        _ = c0 + m * δ + m * (x i + x j) := by rw [hsum]
        _ = c0 + m * (δ + x i + x j) := by ring
    rw [hR] at hle
    have h1 : m * x c0 ≤ m * (δ + x i + x j) := Nat.le_of_add_le_add_left hle
    have h2 : x c0 ≤ δ + x i + x j := (Nat.mul_le_mul_left_iff hmpos).mp h1
    omega
  · -- x r* = q
    have hrr : rstar m rho < m := rstar_lt hrho
    have hw := hperm (rstar m rho) hrr
    set maxAp := S.apery.max' S.apery_nonempty with hmaxdef
    have hmax_mem : maxAp ∈ S.apery := Finset.max'_mem _ _
    have hmax_eq : maxAp = S.frob + S.mult := S.apery_max
    have hfrob_eq : S.frob = q * m - rho - 1 := by
      have hmq : m ≤ q * m := by nlinarith
      have hc : S.frob + 1 = S.conductor := rfl
      rw [hcon] at hc
      omega
    have hmax_mod : maxAp % S.mult = rstar m rho := by
      rw [hmax_eq, hS, hfrob_eq]
      have hmq : m ≤ q * m := by nlinarith
      have h1 : q * m - rho - 1 + m = (q * m - rho - 1) + m * 1 := by ring
      rw [h1, Nat.add_mul_mod_self_left]
      exact sub_one_mod_eq_rstar hm hq hrho
    have hmax_mem' : maxAp ∈ S.apery ∧ maxAp % S.mult = (Fin.cast hS.symm ⟨rstar m rho, hrr⟩).1 := by
      refine ⟨hmax_mem, ?_⟩
      simpa using hmax_mod
    have hrep_mem : S.aperyRep (Fin.cast hS.symm ⟨rstar m rho, hrr⟩) ∈ S.apery ∧
        S.aperyRep (Fin.cast hS.symm ⟨rstar m rho, hrr⟩) % S.mult =
          (Fin.cast hS.symm ⟨rstar m rho, hrr⟩).1 :=
      ⟨(S.mem_apery).2 (S.aperyRep_apery _), S.aperyRep_mod _⟩
    have huniq := S.apery_one_per_residue (Fin.cast hS.symm ⟨rstar m rho, hrr⟩)
    have hweq : S.aperyRep (Fin.cast hS.symm ⟨rstar m rho, hrr⟩) = maxAp := by
      rcases huniq with ⟨u, hu, huu⟩
      exact (huu _ hrep_mem).trans (huu _ hmax_mem').symm
    have htop : maxAp = rstar m rho + m * q := by
      rw [hmax_eq, hfrob_eq, hS]
      have hmq : m ≤ q * m := by nlinarith
      have hcomm : q * m = m * q := Nat.mul_comm q m
      unfold rstar
      omega
    have hw_r : S.aperyRep (Fin.cast hS.symm ⟨rstar m rho, hrr⟩) = rstar m rho + m * q := by
      rw [hweq, htop]
    rw [hw] at hw_r
    have hcancel : m * x (rstar m rho) = m * q := by omega
    exact (Nat.mul_left_cancel hmpos hcancel)
  · -- x i + eps i ≤ q
    intro i hi
    have hwi_eq : S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) = i + m * x i := hperm i hi
    have hwi_ap : S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) ∈ S.apery :=
      (S.mem_apery).2 (S.aperyRep_apery _)
    have hle_max : S.aperyRep (Fin.cast hS.symm ⟨i, hi⟩) ≤ S.apery.max' S.apery_nonempty := by
      rw [S.apery_max]
      exact S.apery_le_frob_add_mult hwi_ap
    -- rewrite maxAp
    have hmax_top : S.apery.max' S.apery_nonempty = m - 1 - rho + m * q := by
      rw [S.apery_max]
      have hfrob_eq : S.frob = q * m - rho - 1 := by
        have hmq : m ≤ q * m := by nlinarith
        have hc : S.frob + 1 = S.conductor := rfl
        rw [hcon] at hc
        omega
      rw [hfrob_eq, hS]
      have hmq : m ≤ q * m := by nlinarith
      have hcomm : q * m = m * q := Nat.mul_comm q m
      omega
    rw [hmax_top, hwi_eq] at hle_max
    by_cases he : i + rho < m
    · have heps : eps m rho i = 0 := eps_eq_zero he
      rw [heps]
      by_contra hcon
      have hx : q + 1 ≤ x i := by omega
      have h1 : m * (q + 1) ≤ m * x i := Nat.mul_le_mul_left m hx
      have h2 : m * (q + 1) = m * q + m := by ring
      omega
    · have heps : eps m rho i = 1 := eps_eq_one (by omega)
      rw [heps]
      by_contra hcon
      have hx : q ≤ x i := by omega
      have h1 : m * q ≤ m * x i := Nat.mul_le_mul_left m hx
      omega

/-- **Carry-form Kunz realisability criterion** (Theorem 1.1 of
`results/realisability-additive.md`), in exact `x`-form. -/
theorem carry_kunz_iff (m q rho : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q) (hrho : rho < m) :
    (∃ x : ℕ → ℕ, Admissible m q rho x) ↔
      ∃ (S : NumericalSemigroup.NS) (hS : S.mult = m),
        S.conductor = q * m - rho ∧
          ∃ x : ℕ → ℕ, Admissible m q rho x ∧
            ∀ i : Fin m, S.aperyRep (Fin.cast hS.symm i) = i.1 + m * x i.1 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨toNS hx, toNS_mult hx, toNS_conductor hx, x, hx, ?_⟩
    intro i
    exact toNS_aperyRep hx i
  · rintro ⟨S, hS, hcon, x, hxadm, hx⟩
    exact ⟨x, admissible_of_ns S hm hq hrho hS hcon x hx⟩

end Converse

/-! ## Levels, carry formula and level-sumset inclusion -/

section Levels

open scoped Pointwise

variable {m q rho : ℕ} [NeZero m] {x : ℕ → ℕ}

/-- Level `ℓ_i = x_i + ε_i`. -/
def lev (m rho : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := x i + eps m rho i

/-- Level set `L_r = {z ∈ Z/mZ : ℓ_z ≤ r}`. -/
noncomputable def Lset (m rho : ℕ) [NeZero m] (x : ℕ → ℕ) (r : ℕ) : Finset (ZMod m) := by
  classical
  exact Finset.univ.filter (fun z : ZMod m => lev m rho x z.val ≤ r)

lemma mem_Lset (m rho : ℕ) [NeZero m] (x : ℕ → ℕ) (r : ℕ) (z : ZMod m) :
    z ∈ Lset m rho x r ↔ lev m rho x z.val ≤ r := by
  classical
  simp [Lset]

lemma lev_zero (h : Admissible m q rho x) : lev m rho x 0 = 0 := by
  unfold lev
  rw [adm_hx0 h]
  have h0 : eps m rho 0 = 0 := eps_zero (adm_hrho h)
  rw [h0]

/-- The level of `w_i` is the floor `(w_i + ρ)/m`. -/
lemma lev_eq_div (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    lev m rho x i = (wval m x i + rho) / m := by
  have hm := adm_hm h
  have hrho := adm_hrho h
  unfold lev wval
  by_cases he : i + rho < m
  · have heps : eps m rho i = 0 := eps_eq_zero he
    rw [heps, add_zero]
    have h1 : i + m * x i + rho = (i + rho) + m * x i := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt he]
    omega
  · have hge : m ≤ i + rho := by omega
    have heps : eps m rho i = 1 := eps_eq_one hge
    rw [heps]
    have h2 : (i + rho - m) + m = i + rho := by
      rw [Nat.add_comm, Nat.add_sub_cancel' hge]
    have h1 : i + m * x i + rho = (i + rho - m) + m * (x i + 1) := by
      calc i + m * x i + rho = (i + rho) + m * x i := by ring
        _ = ((i + rho - m) + m) + m * x i := by rw [h2]
        _ = (i + rho - m) + m * (x i + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < m)]
    have hlt : i + rho - m < m := by omega
    rw [Nat.div_eq_of_lt hlt]
    omega

/-- The binary carry: `⌊(w_i + w_j + ρ)/m⌋ = x_i + x_j + δ + ε_{i+j}`. -/
lemma div_wval_add_eq (h : Admissible m q rho x) {i j : ℕ} (hi : i < m) (hj : j < m) :
    (wval m x i + wval m x j + rho) / m =
      x i + x j + (if m ≤ i + j then 1 else 0) + eps m rho ((i + j) % m) := by
  have hm := adm_hm h
  have hrho := adm_hrho h
  have hmpos : 0 < m := by omega
  set c0 := (i + j) % m with hc0def
  set δ := (if m ≤ i + j then 1 else 0) with hδdef
  have hc0 : c0 < m := Nat.mod_lt _ hmpos
  have hsum : i + j = c0 + m * δ := add_eq_mod_add_mul hm hi hj
  have h1 : wval m x i + wval m x j + rho = (c0 + rho) + m * (δ + x i + x j) := by
    unfold wval
    calc i + m * x i + (j + m * x j) + rho = (i + j) + m * (x i + x j) + rho := by ring
      _ = (c0 + m * δ) + m * (x i + x j) + rho := by rw [hsum]
      _ = (c0 + rho) + m * (δ + x i + x j) := by ring
  have hdiv : (c0 + rho) / m = eps m rho c0 := by
    unfold eps
    by_cases hc : m ≤ c0 + rho
    · rw [if_pos hc]
      have := Nat.div_eq_of_lt_le (k := 1) (n := m) (m := c0 + rho) (by omega) (by omega)
      simpa using this
    · rw [if_neg hc]
      exact Nat.div_eq_of_lt (by omega)
  rw [h1, Nat.add_mul_div_left _ _ hmpos, hdiv]
  omega

/-- Decomposition criterion: `w_{c0} = w_i + w_j` iff the Kunz inequality is tight. -/
lemma wval_eq_iff (h : Admissible m q rho x) {i j : ℕ} (hi : i < m) (hj : j < m) :
    wval m x ((i + j) % m) = wval m x i + wval m x j ↔
      x ((i + j) % m) = x i + x j + (if m ≤ i + j then 1 else 0) := by
  have hm := adm_hm h
  have hmpos : 0 < m := by omega
  set c0 := (i + j) % m with hc0def
  set δ := (if m ≤ i + j then 1 else 0) with hδdef
  have hsum : i + j = c0 + m * δ := add_eq_mod_add_mul hm hi hj
  have hκ := wval_add_eq h hi hj
  -- hκ : w c0 + m*(x i + x j + δ - x c0) = w i + w j
  have hsum' : wval m x i + wval m x j = c0 + m * (δ + x i + x j) := by
    unfold wval
    calc i + m * x i + (j + m * x j) = (i + j) + m * (x i + x j) := by ring
      _ = (c0 + m * δ) + m * (x i + x j) := by rw [hsum]
      _ = c0 + m * (δ + x i + x j) := by ring
  have hwc : wval m x c0 = c0 + m * x c0 := rfl
  constructor
  · intro heq
    rw [hwc, hsum'] at heq
    have h1 : m * x c0 = m * (δ + x i + x j) := by omega
    have h2 : x c0 = δ + x i + x j := Nat.mul_left_cancel hmpos h1
    omega
  · intro hxeq
    rw [hwc, hsum']
    have hx' : x c0 = δ + x i + x j := by omega
    rw [hx']

lemma Lset_zero_mem (h : Admissible m q rho x) (r : ℕ) :
    (0 : ZMod m) ∈ Lset m rho x r := by
  have hm := adm_hm h
  rw [mem_Lset]
  have hz : ((0 : ZMod m).val) = 0 := by simp
  rw [hz, lev_zero h]
  omega

/-- **Lemma 2.1 (level-sumset inclusion):** `L_a + L_b ⊆ L_{a+b+1}`. -/
lemma Lset_add_subset (h : Admissible m q rho x) {a b : ℕ} :
    Lset m rho x a + Lset m rho x b ⊆ Lset m rho x (a + b + 1) := by
  classical
  have hm := adm_hm h
  have hmpos : 0 < m := by omega
  intro z hz
  rw [Finset.mem_add] at hz
  rcases hz with ⟨u, hu, v, hv, rfl⟩
  rw [mem_Lset] at hu hv ⊢
  set i := u.val with hi_def
  set j := v.val with hj_def
  have hi : i < m := ZMod.val_lt u
  have hj : j < m := ZMod.val_lt v
  have huv : (u + v).val = (i + j) % m := by
    rw [ZMod.val_add]
  rw [huv]
  set c0 := (i + j) % m with hc0def
  have hc0 : c0 < m := Nat.mod_lt _ hmpos
  have hu' : (wval m x i + rho) / m ≤ a := by
    rw [← lev_eq_div h hi]
    exact hu
  have hv' : (wval m x j + rho) / m ≤ b := by
    rw [← lev_eq_div h hj]
    exact hv
  rw [lev_eq_div h hc0]
  have hwi : wval m x i + rho < (a + 1) * m := by
    have := (Nat.div_lt_iff_lt_mul hmpos).mp (Nat.lt_succ_of_le hu')
    simpa [Nat.mul_comm] using this
  have hvj : wval m x j + rho < (b + 1) * m := by
    have := (Nat.div_lt_iff_lt_mul hmpos).mp (Nat.lt_succ_of_le hv')
    simpa [Nat.mul_comm] using this
  have hwle : wval m x c0 ≤ wval m x i + wval m x j := by
    have hκ := wval_add_eq h hi hj
    rw [← hc0def] at hκ
    omega
  have hgoal : wval m x c0 + rho < (a + b + 2) * m := by
    have hA : wval m x i + rho + 1 ≤ (a + 1) * m := by omega
    have hB : wval m x j + rho + 1 ≤ (b + 1) * m := by omega
    have hAB : (a + 1) * m + (b + 1) * m = (a + b + 2) * m := by ring
    omega
  have hlt := (Nat.div_lt_iff_lt_mul hmpos).mpr hgoal
  omega

/-- Number of residues in level exactly `j` (`α_j` for `j ≤ q-1`). -/
noncomputable def alphaCount (m rho : ℕ) [NeZero m] (x : ℕ → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : ZMod m => lev m rho x z.val = j)).card

lemma alphaCount_zero (h : Admissible m q rho x) : alphaCount m rho x 0 = 1 := by
  classical
  unfold alphaCount
  have hset : Finset.univ.filter (fun z : ZMod m => lev m rho x z.val = 0) = {0} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      have hval : z.val = 0 := by
        by_contra hne
        have hpos : 1 ≤ z.val := by omega
        have hx1 : 1 ≤ x z.val := adm_hx1 h hpos (ZMod.val_lt z)
        unfold lev at hz
        omega
      have hcast := ZMod.natCast_zmod_val z
      rw [hval] at hcast
      simpa using hcast.symm
    · intro hz
      rw [hz]
      simp [lev_zero h]
  rw [hset]
  simp

/-- `|L_r| = ∑_{j=0}^r α_j`. -/
lemma Lset_card_eq (h : Admissible m q rho x) (r : ℕ) :
    (Lset m rho x r).card = ∑ j ∈ Finset.range (r + 1), alphaCount m rho x j := by
  classical
  unfold Lset
  let f : ZMod m → ℕ := fun z => lev m rho x z.val
  let S : Finset (ZMod m) := Finset.univ.filter (fun z : ZMod m => f z ≤ r)
  have hmaps : Set.MapsTo f ↑S ↑(Finset.range (r + 1)) := by
    intro z hz
    have hz' : f z ≤ r := by
      simpa [S] using hz
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.range (r + 1)) hmaps
  change S.card = _
  rw [hfib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hfibeq : {a ∈ S | f a = j} = Finset.univ.filter (fun z : ZMod m => f z = j) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hz
      exact hz.2
    · intro hz
      exact ⟨by rw [hz]; omega, hz⟩
  change ({a ∈ S | f a = j}).card = alphaCount m rho x j
  rw [hfibeq]
  rfl

lemma Lset_card_one (h : Admissible m q rho x) :
    (Lset m rho x 1).card = 1 + alphaCount m rho x 1 := by
  rw [Lset_card_eq h 1]
  have h2 : (1 : ℕ) + 1 = 2 := rfl
  rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, alphaCount_zero h]
  norm_num

lemma Lset_card_three (h : Admissible m q rho x) :
    (Lset m rho x 3).card = 1 + alphaCount m rho x 1 + alphaCount m rho x 2 + alphaCount m rho x 3 := by
  rw [Lset_card_eq h 3]
  have h4 : (3 : ℕ) + 1 = 4 := rfl
  rw [h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, alphaCount_zero h]
  norm_num

/-- **Cauchy–Davenport / Kneser dichotomy** for level sumsets (Theorem 2.1
with the subgroup-size bound replaced by `AddMonoid.minOrder`). -/
theorem level_sumset_dichotomy (h : Admissible m q rho x) (a b : ℕ) :
    min (AddMonoid.minOrder (ZMod m))
        (((Lset m rho x a).card + (Lset m rho x b).card - 1 : ℕ) : ℕ∞) ≤
      (((Lset m rho x (a + b + 1)).card : ℕ) : ℕ∞) := by
  have hne_a : (Lset m rho x a).Nonempty := ⟨0, Lset_zero_mem h a⟩
  have hne_b : (Lset m rho x b).Nonempty := ⟨0, Lset_zero_mem h b⟩
  have hCD := cauchy_davenport_minOrder_add (s := Lset m rho x a) (t := Lset m rho x b) hne_a hne_b
  have hsub : (((Lset m rho x a + Lset m rho x b).card : ℕ) : ℕ∞) ≤
      (((Lset m rho x (a + b + 1)).card : ℕ) : ℕ∞) := by
    exact_mod_cast Finset.card_le_card (Lset_add_subset h)
  exact le_trans hCD hsub

/-- Prime-multiplicity corollary: `|L_{a+b+1}| ≥ min(m, |L_a|+|L_b|-1)`. -/
theorem level_sumset_prime (h : Admissible m q rho x) (hm : Nat.Prime m) (a b : ℕ) :
    min m ((Lset m rho x a).card + (Lset m rho x b).card - 1) ≤
      (Lset m rho x (a + b + 1)).card := by
  have hne_a : (Lset m rho x a).Nonempty := ⟨0, Lset_zero_mem h a⟩
  have hne_b : (Lset m rho x b).Nonempty := ⟨0, Lset_zero_mem h b⟩
  have hCD := ZMod.cauchy_davenport hm hne_a hne_b
  have hsub : (Lset m rho x a + Lset m rho x b).card ≤ (Lset m rho x (a + b + 1)).card :=
    Finset.card_le_card (Lset_add_subset h)
  exact le_trans hCD hsub

/-- **Non-realisability of the formal type-II signature at `q = 5`**
(`m = 71`, `ρ = 24`, `α_1 = 4`, `α_2 = 0`, `α_3 = 3`): two-line
Cauchy–Davenport obstruction, machine-checked. -/
theorem formal_typeII_q5_not_realisable (x : ℕ → ℕ) (h : Admissible 71 5 24 x)
    (h1 : alphaCount 71 24 x 1 = 4) (h2 : alphaCount 71 24 x 2 = 0)
    (h3 : alphaCount 71 24 x 3 = 3) : False := by
  have hp : Nat.Prime 71 := by norm_num
  have hL1 : (Lset 71 24 x 1).card = 5 := by
    rw [Lset_card_one h, h1]
  have hL3 : (Lset 71 24 x 3).card = 8 := by
    rw [Lset_card_three h, h1, h2, h3]
  have hCD := level_sumset_prime (m := 71) (q := 5) (rho := 24) h hp 1 1
  rw [hL1] at hCD
  have hsub : (Lset 71 24 x (1 + 1 + 1)).card ≤ (Lset 71 24 x 3).card := by
    have := Finset.card_le_card (Lset_add_subset (m := 71) (q := 5) (rho := 24) (x := x) h (a := 1) (b := 1))
    simpa using this
  rw [hL3] at hsub
  norm_num at hCD
  omega

end Levels

end CarryKunz
