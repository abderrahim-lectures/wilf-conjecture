import Mathlib
import NumericalSemigroup.Basic

set_option linter.unusedSectionVars false

namespace CarryCore

variable {m : ℕ} [NeZero m]

def eps (rho : ℕ) (i : ZMod m) : ℕ :=
  if m ≤ i.val + rho then 1 else 0

def theta (rho : ℕ) (i : ZMod m) : ℕ := (i.val + rho) % m

def kappa (rho : ℕ) (i j : ZMod m) : ℤ :=
  (eps (m := m) rho (i + j) : ℤ) +
    (if m ≤ i.val + j.val then (1 : ℤ) else 0) -
    (eps (m := m) rho i : ℤ) - (eps (m := m) rho j : ℤ)

lemma theta_lt (hm : 0 < m) (rho : ℕ) (i : ZMod m) : theta (m := m) rho i < m := by
  unfold theta
  exact Nat.mod_lt _ hm

lemma theta_eq (hm : 0 < m) (hrho : rho < m) (i : ZMod m) :
    theta (m := m) rho i + m * eps (m := m) rho i = i.val + rho := by
  unfold theta eps
  split_ifs with h
  · have hlt : i.val + rho < 2 * m := by
      have hi := ZMod.val_lt i
      omega
    have hmod : (i.val + rho) % m = i.val + rho - m := by
      rw [Nat.mod_eq_sub_mod h]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · have hlt : i.val + rho < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

lemma val_add_eq (i j : ZMod m) :
    (i + j).val + m * (if m ≤ i.val + j.val then 1 else 0) = i.val + j.val := by
  have hlt : i.val + j.val < 2 * m := by
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    omega
  have hmod : (i + j).val = (i.val + j.val) % m := ZMod.val_add i j
  rw [hmod]
  by_cases h : m ≤ i.val + j.val
  · rw [if_pos h]
    have hmod' : (i.val + j.val) % m = i.val + j.val - m := by
      rw [Nat.mod_eq_sub_mod h]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hmod']
    omega
  · rw [if_neg h]
    have hlt' : i.val + j.val < m := by omega
    rw [Nat.mod_eq_of_lt hlt']
    omega

lemma theta_identity (hm : 0 < m) (hrho : rho < m) (i j : ZMod m) :
    (theta (m := m) rho i : ℤ) + (theta (m := m) rho j : ℤ) - (rho : ℤ)
      = (theta (m := m) rho (i + j) : ℤ) + (m : ℤ) * kappa (m := m) rho i j := by
  have cast_theta (k : ZMod m) :
      (theta (m := m) rho k : ℤ) = (k.val : ℤ) + (rho : ℤ) - (m : ℤ) * (eps (m := m) rho k : ℤ) := by
    have h := theta_eq (m := m) hm hrho (rho := rho) k
    have hle : m * eps (m := m) rho k ≤ k.val + rho := by
      rw [← h]
      exact Nat.le_add_left _ _
    have hsub : theta (m := m) rho k = k.val + rho - m * eps (m := m) rho k := by omega
    calc
      (theta (m := m) rho k : ℤ) = ((k.val + rho - m * eps (m := m) rho k : ℕ) : ℤ) := by rw [hsub]
      _ = (k.val : ℤ) + (rho : ℤ) - (m : ℤ) * (eps (m := m) rho k : ℤ) := by
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
  have hi := cast_theta i
  have hj := cast_theta j
  have hc := cast_theta (i + j)
  have hv : ((i + j).val : ℤ) + (m : ℤ) * (if m ≤ i.val + j.val then (1 : ℤ) else 0)
      = (i.val : ℤ) + (j.val : ℤ) := by
    have h := val_add_eq (m := m) i j
    by_cases hle : m ≤ i.val + j.val
    · rw [if_pos hle] at h
      have h' : ((i + j).val : ℤ) + (m : ℤ) = (i.val : ℤ) + (j.val : ℤ) := by
        have := congrArg (fun t : ℕ => (t : ℤ)) h
        simpa [Nat.cast_add] using this
      simpa [hle] using h'
    · rw [if_neg hle] at h
      have h' : ((i + j).val : ℤ) = (i.val : ℤ) + (j.val : ℤ) := by
        exact_mod_cast h
      simpa [hle] using h'
  rw [kappa, hi, hj, hc]
  linarith

end CarryCore

namespace CarryCore

variable {m : ℕ} [NeZero m]

lemma kappa_le_one (hm : 0 < m) (hrho : rho < m) (i j : ZMod m) :
    kappa (m := m) rho i j ≤ 1 := by
  by_contra h
  have hk : (2 : ℤ) ≤ kappa (m := m) rho i j := by omega
  have hmul : (m : ℤ) * 2 ≤ (m : ℤ) * kappa (m := m) rho i j :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have hti : (theta (m := m) rho i : ℤ) ≤ (m : ℤ) - 1 := by
    have := theta_lt (m := m) hm rho i
    omega
  have htj : (theta (m := m) rho j : ℤ) ≤ (m : ℤ) - 1 := by
    have := theta_lt (m := m) hm rho j
    omega
  have htc : (0 : ℤ) ≤ (theta (m := m) rho (i + j) : ℤ) := by positivity
  have hlin := theta_identity (m := m) hm hrho i j
  nlinarith

lemma kappa_ge_neg_one (hm : 0 < m) (hrho : rho < m) (i j : ZMod m) :
    -1 ≤ kappa (m := m) rho i j := by
  by_contra h
  have hk : kappa (m := m) rho i j ≤ -2 := by omega
  have hmul : (m : ℤ) * kappa (m := m) rho i j ≤ (m : ℤ) * (-2) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have hti : (0 : ℤ) ≤ (theta (m := m) rho i : ℤ) := by positivity
  have htj : (0 : ℤ) ≤ (theta (m := m) rho j : ℤ) := by positivity
  have htc : (theta (m := m) rho (i + j) : ℤ) ≤ (m : ℤ) - 1 := by
    have := theta_lt (m := m) hm rho (i + j)
    omega
  have hrhom : (rho : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hlin := theta_identity (m := m) hm hrho i j
  nlinarith

end CarryCore

open scoped Pointwise

namespace CarryCore

variable {m : ℕ} [NeZero m]

/-- The canonical residue `r* = m-1-rho` as an element of `ZMod m`. -/
def rstar (m rho : ℕ) : ZMod m := (m - 1 - rho : ℕ)

/-- The finite level set `L_r = {i : ell(i) ≤ r}`. -/
def levelSet (ell : ZMod m → ℕ) (r : ℕ) : Finset (ZMod m) :=
  Finset.univ.filter (fun i => ell i ≤ r)

/-- The finite carry-form Kunz axioms of Theorem 1.1. -/
def IsCarryKunz (m rho q : ℕ) (ell : ZMod m → ℕ) : Prop :=
  ell 0 = 0 ∧
  (∀ i, ell i ≤ q) ∧
  (∀ i, i ≠ 0 → 1 + eps (m := m) rho i ≤ ell i) ∧
  ell (rstar m rho) = q ∧
  (∀ i j, i + j ≠ 0 →
    (ell (i + j) : ℤ) ≤ (ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j)

lemma mem_levelSet {ell : ZMod m → ℕ} {r : ℕ} {i : ZMod m} :
    i ∈ levelSet (m := m) ell r ↔ ell i ≤ r := by
  simp [levelSet]

/-- Carry-form level subadditivity: `ell(i+j) ≤ ell(i)+ell(j)+kappa(i,j)`. -/
lemma carry_level_le (hm : 0 < m) (hrho : rho < m) {q : ℕ} {ell : ZMod m → ℕ}
    (h : IsCarryKunz m rho q ell) (i j : ZMod m) :
    (ell (i + j) : ℤ) ≤ (ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j := by
  by_cases hij : i + j = 0
  · rw [hij, h.1]
    by_cases hi0 : i = 0
    · have hj0 : j = 0 := by simpa [hi0] using hij
      subst hi0; subst hj0
      have heps0 : eps (m := m) rho 0 = 0 := by
        simp [eps, ZMod.val_zero, Nat.not_le.mpr hrho]
      have hk0 : kappa (m := m) rho 0 0 = 0 := by
        unfold kappa
        simp only [zero_add, ZMod.val_zero, heps0]
        rw [if_neg (by omega)]
        norm_num
      rw [h.1, hk0]
      norm_num
    · have hj0 : j ≠ 0 := by
        intro hj0; subst hj0; exact hi0 (by simpa using hij)
      have hli : (1 : ℤ) ≤ (ell i : ℤ) := by
        have := h.2.2.1 i hi0
        omega
      have hlj : (1 : ℤ) ≤ (ell j : ℤ) := by
        have := h.2.2.1 j hj0
        omega
      have hk := kappa_ge_neg_one (m := m) hm hrho i j
      omega
  · exact h.2.2.2.2 i j hij

/-- Level-sumset inclusion `L_a + L_b ⊆ L_{a+b+1}` in `ZMod m`. -/
theorem level_sumset_subset (hm : 0 < m) (hrho : rho < m) {q : ℕ} {ell : ZMod m → ℕ}
    (h : IsCarryKunz m rho q ell) (a b : ℕ) :
    levelSet (m := m) ell a + levelSet (m := m) ell b ⊆
      levelSet (m := m) ell (a + b + 1) := by
  intro z hz
  rcases Finset.mem_add.mp hz with ⟨i, hi, j, hj, rfl⟩
  rw [mem_levelSet] at hi hj ⊢
  have hle := carry_level_le (m := m) hm hrho h i j
  have hk := kappa_le_one (m := m) hm hrho i j
  have hi' : (ell i : ℤ) ≤ (a : ℤ) := by exact_mod_cast hi
  have hj' : (ell j : ℤ) ≤ (b : ℤ) := by exact_mod_cast hj
  have : (ell (i + j) : ℤ) ≤ (a : ℤ) + (b : ℤ) + 1 := by
    have : (ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j ≤ (a : ℤ) + (b : ℤ) + 1 := by linarith
    linarith
  exact_mod_cast this

end CarryCore

namespace CarryCore

variable {m : ℕ} [NeZero m]

/-- Prime-multiplicity Cauchy–Davenport consequence (Corollary 2.2):
for `m` prime and `a+b+1 < q`, the level sets satisfy
`|L_{a+b+1}| ≥ |L_a| + |L_b| - 1`. -/
theorem card_levelSet_prime_ge (hp : m.Prime) (hm : 0 < m) (hrho : rho < m) {q : ℕ}
    {ell : ZMod m → ℕ} (h : IsCarryKunz m rho q ell) (a b : ℕ) (hr : a + b + 1 < q) :
    (levelSet (m := m) ell a).card + (levelSet (m := m) ell b).card - 1 ≤
      (levelSet (m := m) ell (a + b + 1)).card := by
  have hA : (levelSet (m := m) ell a).Nonempty := by
    refine ⟨0, ?_⟩
    simp [levelSet, h.1]
  have hB : (levelSet (m := m) ell b).Nonempty := by
    refine ⟨0, ?_⟩
    simp [levelSet, h.1]
  have hCD := ZMod.cauchy_davenport hp hA hB
  have hsub := level_sumset_subset (m := m) hm hrho h a b
  have hcardAB : (levelSet (m := m) ell a + levelSet (m := m) ell b).card ≤
      (levelSet (m := m) ell (a + b + 1)).card := Finset.card_le_card hsub
  have hrnot : rstar m rho ∉ levelSet (m := m) ell (a + b + 1) := by
    rw [mem_levelSet]
    have hq : ell (rstar m rho) = q := h.2.2.2.1
    omega
  have hlt : (levelSet (m := m) ell (a + b + 1)).card < m := by
    have hproper : levelSet (m := m) ell (a + b + 1) ⊂ (Finset.univ : Finset (ZMod m)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro hEq
      have : rstar m rho ∈ levelSet (m := m) ell (a + b + 1) := by
        rw [hEq]
        simp
      exact hrnot this
    have hc := Finset.card_lt_card hproper
    simpa using hc
  by_cases hle : m ≤ (levelSet (m := m) ell a).card + (levelSet (m := m) ell b).card - 1
  · have hmin : min m ((levelSet (m := m) ell a).card + (levelSet (m := m) ell b).card - 1) = m :=
      min_eq_left hle
    rw [hmin] at hCD
    omega
  · have hmin : min m ((levelSet (m := m) ell a).card + (levelSet (m := m) ell b).card - 1) =
        (levelSet (m := m) ell a).card + (levelSet (m := m) ell b).card - 1 :=
      min_eq_right (le_of_not_ge hle)
    rw [hmin] at hCD
    omega

end CarryCore

namespace CarryCore

variable {m : ℕ} [NeZero m]

/-- The Apéry candidate `w_i = i + m(ell_i - eps_i)`, as an integer. -/
def wVal (m rho : ℕ) (ell : ZMod m → ℕ) (i : ZMod m) : ℤ :=
  (i.val : ℤ) + (m : ℤ) * ((ell i : ℤ) - (eps (m := m) rho i : ℤ))

/-- Exact carry decomposition of `w_i + w_j - w_{i+j}` (Theorem 1.2(1)). -/
theorem w_add_eq (hm : 0 < m) (hrho : rho < m) (ell : ZMod m → ℕ) (i j : ZMod m) :
    wVal m rho ell i + wVal m rho ell j =
      wVal m rho ell (i + j) +
        (m : ℤ) * ((ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j - (ell (i + j) : ℤ)) := by
  unfold wVal
  have hv : ((i + j).val : ℤ) + (m : ℤ) * (if m ≤ i.val + j.val then (1 : ℤ) else 0)
      = (i.val : ℤ) + (j.val : ℤ) := by
    have h := val_add_eq (m := m) i j
    by_cases hle : m ≤ i.val + j.val
    · rw [if_pos hle] at h
      have h' : ((i + j).val : ℤ) + (m : ℤ) = (i.val : ℤ) + (j.val : ℤ) := by
        have := congrArg (fun t : ℕ => (t : ℤ)) h
        simpa [Nat.cast_add] using this
      simpa [hle] using h'
    · rw [if_neg hle] at h
      have h' : ((i + j).val : ℤ) = (i.val : ℤ) + (j.val : ℤ) := by
        exact_mod_cast h
      simpa [hle] using h'
  unfold kappa
  have hc : ((i + j).val : ℤ) =
      (i.val : ℤ) + (j.val : ℤ) - (m : ℤ) * (if m ≤ i.val + j.val then (1 : ℤ) else 0) := by
    linarith
  rw [hc]
  ring

/-- Consequence: `w_{i+j} ≤ w_i+w_j`, with equality exactly at equal carry levels. -/
theorem w_le_add_iff (hm : 0 < m) (hrho : rho < m) {q : ℕ} {ell : ZMod m → ℕ}
    (h : IsCarryKunz m rho q ell) (i j : ZMod m) :
    wVal m rho ell (i + j) ≤ wVal m rho ell i + wVal m rho ell j ∧
      (wVal m rho ell (i + j) = wVal m rho ell i + wVal m rho ell j ↔
        (ell (i + j) : ℤ) = (ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j) := by
  have hge : 0 ≤ (ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j - (ell (i + j) : ℤ) := by
    have := carry_level_le (m := m) hm hrho h i j
    linarith
  have heq := w_add_eq (m := m) hm hrho ell i j
  constructor
  · nlinarith
  · constructor
    · intro hw
      have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have : (m : ℤ) * ((ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j - (ell (i + j) : ℤ)) = 0 := by
        linarith
      have hzero : (ell i : ℤ) + (ell j : ℤ) + kappa (m := m) rho i j - (ell (i + j) : ℤ) = 0 :=
        (mul_eq_zero.mp this).resolve_left (ne_of_gt hmpos)
      linarith
    · intro hl
      rw [heq, hl]
      ring

end CarryCore

namespace CarryCore

variable {m : ℕ} [NeZero m]

/-- Natural representative `r* = m-1-rho`. -/
def rstarNat (m rho : ℕ) : ℕ := m - 1 - rho

lemma rstar_val (hm : 0 < m) (hrho : rho < m) :
    (rstar m rho).val = rstarNat m rho := by
  unfold rstar rstarNat
  exact ZMod.val_natCast_of_lt (by omega)

/-- The level-1 residue set `A = {i : 1 ≤ i < r*, ell_i = 1}` (written via `ell`). -/
def level1Set (m rho : ℕ) [NeZero m] (ell : ZMod m → ℕ) : Finset (ZMod m) :=
  Finset.univ.filter (fun i => i.val < rstarNat m rho ∧ ell i = 1)

lemma mem_level1Set {ell : ZMod m → ℕ} {i : ZMod m} :
    i ∈ level1Set m rho ell ↔ i.val < rstarNat m rho ∧ ell i = 1 := by
  simp [level1Set]

lemma eps_eq_zero_of_val_lt_rstar (hm : 0 < m) (hrho : rho < m) {i : ZMod m}
    (hi : i.val < rstarNat m rho) : eps (m := m) rho i = 0 := by
  unfold eps
  rw [if_neg]
  unfold rstarNat at hi
  omega

lemma eps_eq_one_of_rstar_lt_val_lt (hm : 0 < m) (hrho : rho < m) {i : ZMod m}
    (hi : rstarNat m rho < i.val) : eps (m := m) rho i = 1 := by
  unfold eps
  rw [if_pos]
  unfold rstarNat at hi
  omega

/-- Residues forced to level 3 by pairs in `A` when `alpha_2 = 0`. -/
def forced3 (m rho : ℕ) [NeZero m] (A : Finset (ZMod m)) : Finset (ZMod m) :=
  Finset.univ.filter (fun c =>
    ∃ a ∈ A, ∃ b ∈ A, c = a + b ∧
      ((rstarNat m rho < a.val + b.val ∧ a.val + b.val < m) ∨
       (m < a.val + b.val ∧ c ∉ A)))

/-- The α₂ = 0 closure lemma: every residue forced by the pair-sum Kunz
inequality lies at level 3. -/
theorem forced3_subset_level3 (hm : 0 < m) (hrho : rho < m) {q : ℕ}
    {ell : ZMod m → ℕ} (h : IsCarryKunz m rho q ell)
    (hα2 : ∀ i, ell i ≠ 2) :
    forced3 m rho (level1Set m rho ell) ⊆
      Finset.univ.filter (fun i => ell i = 3) := by
  intro c hc
  rw [forced3, Finset.mem_filter] at hc
  rcases hc with ⟨_, a, ha, b, hb, rfl, hcase⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_level1Set] at ha hb
  have ha_eps : eps (m := m) rho a = 0 := eps_eq_zero_of_val_lt_rstar hm hrho ha.1
  have hb_eps : eps (m := m) rho b = 0 := eps_eq_zero_of_val_lt_rstar hm hrho hb.1
  have ha_ell : ell a = 1 := ha.2
  have hb_ell : ell b = 1 := hb.2
  have ha_ne0 : a ≠ 0 := by
    intro h0; rw [h0, h.1] at ha_ell; norm_num at ha_ell
  have hb_ne0 : b ≠ 0 := by
    intro h0; rw [h0, h.1] at hb_ell; norm_num at hb_ell
  rcases hcase with ⟨hs_lo, hs_lt⟩ | ⟨hs_gt, hcA⟩
  · -- r* < a+b < m
    have hval : (a + b).val = a.val + b.val := ZMod.val_add_of_lt hs_lt
    have heps : eps (m := m) rho (a + b) = 1 := by
      apply eps_eq_one_of_rstar_lt_val_lt hm hrho
      rw [hval]
      exact hs_lo
    have hdelta : ¬ m ≤ a.val + b.val := by omega
    have hc_ne0 : a + b ≠ 0 := by
      intro h0
      have hv0 : (a + b).val = 0 := by rw [h0, ZMod.val_zero]
      rw [hval] at hv0
      omega
    have hle := carry_level_le (m := m) hm hrho h a b
    rw [ha_ell, hb_ell] at hle
    have hk : kappa (m := m) rho a b = 1 := by
      unfold kappa
      rw [ha_eps, hb_eps, heps]
      simp only [hdelta]
      norm_num
    rw [hk] at hle
    have hlow := h.2.2.1 (a + b) hc_ne0
    rw [heps] at hlow
    have hne2 := hα2 (a + b)
    have hle_nat : ell (a + b) ≤ 3 := by omega
    omega
  · -- m < a+b and c=a+b not in A
    have hs_upper : a.val + b.val < 2 * m := by
      have ha' := ha.1
      have hb' := hb.1
      unfold rstarNat at ha' hb'
      omega
    have hval : (a + b).val = a.val + b.val - m := by
      rw [ZMod.val_add]
      have hmod : (a.val + b.val) % m = a.val + b.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        rw [Nat.mod_eq_of_lt (by omega)]
      exact hmod
    have hc_lt_rstar : (a + b).val < rstarNat m rho := by
      rw [hval]
      unfold rstarNat at ha hb ⊢
      omega
    have heps : eps (m := m) rho (a + b) = 0 :=
      eps_eq_zero_of_val_lt_rstar hm hrho hc_lt_rstar
    have hdelta : m ≤ a.val + b.val := by omega
    have hc_ne0 : a + b ≠ 0 := by
      intro h0
      have hv0 : (a + b).val = 0 := by rw [h0, ZMod.val_zero]
      rw [hval] at hv0
      omega
    have hle := carry_level_le (m := m) hm hrho h a b
    rw [ha_ell, hb_ell] at hle
    have hk : kappa (m := m) rho a b = 1 := by
      unfold kappa
      rw [ha_eps, hb_eps, heps]
      simp only [hdelta]
      norm_num
    rw [hk] at hle
    have hlow := h.2.2.1 (a + b) hc_ne0
    rw [heps] at hlow
    have hne2 := hα2 (a + b)
    have hnot1 : ell (a + b) ≠ 1 := by
      intro heq1
      apply hcA
      rw [mem_level1Set]
      exact ⟨hc_lt_rstar, heq1⟩
    omega

/-- Cardinal form of the α₂ = 0 closure obstruction:
`|forced3(A)| ≤ |{i : ell_i = 3}|`. -/
theorem forced3_card_le_level3_card (hm : 0 < m) (hrho : rho < m) {q : ℕ}
    {ell : ZMod m → ℕ} (h : IsCarryKunz m rho q ell)
    (hα2 : ∀ i, ell i ≠ 2) :
    (forced3 m rho (level1Set m rho ell)).card ≤
      (Finset.univ.filter (fun i : ZMod m => ell i = 3)).card := by
  apply Finset.card_le_card
  exact forced3_subset_level3 hm hrho h hα2

end CarryCore

namespace CarryCore

/-- The algebraic completion identity in the project variables
`c = qm-ρ`, `d_q = m-p_q`, `W_0 = n|L|-q d_q+ρ`, `W = W_0+p_q(|L|-q)`. -/
theorem completion_algebra (q L W0 W c n dq pq rho m : ℤ)
    (hc : c = q * m - rho) (hdq : dq = m - pq)
    (hW0 : W0 = n * L - q * dq + rho) (hW : W = W0 + pq * (L - q)) :
    q * W = L * W0 - (L - q) * (n * L - c) := by
  subst hc hdq hW0 hW
  ring

/-- Equivalent form: for `q>0`, `W ≥ 0` iff the completion inequality
`L W_0 ≥ (L-q)(nL-c)` holds. -/
theorem completion_iff_nonneg (m : ℤ) (hm : 0 < m) (q L W0 W c n dq pq rho : ℤ)
    (hq : 0 < q) (hc : c = q * m - rho) (hdq : dq = m - pq)
    (hW0 : W0 = n * L - q * dq + rho) (hW : W = W0 + pq * (L - q)) :
    0 ≤ W ↔ (L - q) * (n * L - c) ≤ L * W0 := by
  have hid := completion_algebra (m := m) q L W0 W c n dq pq rho hc hdq hW0 hW
  constructor
  · intro hWnonneg
    nlinarith
  · intro hcomp
    nlinarith

/-- On the project `NS` base, the completion identity holds for every
numerical semigroup, with the actual `W`, `W_0`, `|L|`, `q`, `d_q`, `p_q`. -/
theorem NS_completion_identity (S : NumericalSemigroup.NS) :
    (S.q : ℤ) * S.W =
      (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  classical
  let q : ℤ := (S.q : ℤ)
  let L : ℤ := (S.L.card : ℤ)
  let W0 : ℤ := S.W0
  let W : ℤ := S.W
  let c : ℤ := (S.conductor : ℤ)
  let n : ℤ := (S.Pleft.card : ℤ)
  let dq : ℤ := (S.dq : ℤ)
  let pq : ℤ := (S.p S.q : ℤ)
  let rho : ℤ := (S.rho : ℤ)
  let m : ℤ := (S.mult : ℤ)
  have hc : c = q * m - rho := by
    have h := S.conductor_add_rho
    have h' : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
      exact_mod_cast h
    linarith
  have hdq : dq = m - pq := by
    have h := S.p_q_add_dq
    have h' : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
      exact_mod_cast h
    linarith
  have hW0 : W0 = n * L - q * dq + rho := by
    rfl
  have hW : W = W0 + pq * (L - q) := by
    have h := S.wilf_eq_pq_add_W0
    simp only [W, W0, pq, L, q]
    linarith
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast S.mult_pos
  exact completion_algebra (m := m) q L W0 W c n dq pq rho hc hdq hW0 hW

/-- Pointwise equivalence of Wilf nonnegativity and the `|L|W_0` completion
inequality for every numerical semigroup. -/
theorem NS_completion_iff (S : NumericalSemigroup.NS) :
    0 ≤ S.W ↔
      ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ))
        ≤ (S.L.card : ℤ) * S.W0 := by
  classical
  let q : ℤ := (S.q : ℤ)
  let L : ℤ := (S.L.card : ℤ)
  let W0 : ℤ := S.W0
  let W : ℤ := S.W
  let c : ℤ := (S.conductor : ℤ)
  let n : ℤ := (S.Pleft.card : ℤ)
  let dq : ℤ := (S.dq : ℤ)
  let pq : ℤ := (S.p S.q : ℤ)
  let rho : ℤ := (S.rho : ℤ)
  let m : ℤ := (S.mult : ℤ)
  have hc : c = q * m - rho := by
    have h := S.conductor_add_rho
    have h' : (S.conductor : ℤ) + (S.rho : ℤ) = (S.q : ℤ) * (S.mult : ℤ) := by
      exact_mod_cast h
    linarith
  have hdq : dq = m - pq := by
    have h := S.p_q_add_dq
    have h' : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
      exact_mod_cast h
    linarith
  have hW0 : W0 = n * L - q * dq + rho := by
    rfl
  have hW : W = W0 + pq * (L - q) := by
    have h := S.wilf_eq_pq_add_W0
    simp only [W, W0, pq, L, q]
    linarith
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast S.mult_pos
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast S.q_pos
  exact completion_iff_nonneg m hmpos q L W0 W c n dq pq rho hq hc hdq hW0 hW

end CarryCore

namespace CarryCore

open NumericalSemigroup

/-- Each numerical semigroup has positive multiplicity, so `ZMod S.mult` is finite. -/
instance instNeZeroMult (S : NS) : NeZero S.mult := ⟨Nat.ne_of_gt S.mult_pos⟩

/-- The carry-form level of the Apéry representative of residue `i`. -/
noncomputable def nsLevel (S : NS) (i : ZMod S.mult) : ℕ :=
  (S.aperyRep ⟨i.val, i.val_lt⟩ + S.rho) / S.mult

lemma nsLevel_zero (S : NS) : nsLevel S 0 = 0 := by
  unfold nsLevel
  have hval : (0 : ZMod S.mult).val = 0 := ZMod.val_zero
  simp only [hval]
  have hrep0 : S.aperyRep ⟨0, S.mult_pos⟩ = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply S.aperyRep_le ⟨0, S.mult_pos⟩ S.zero_mem
    simp
  rw [hrep0]
  simpa using Nat.div_eq_of_lt S.rho_lt_mult

lemma nsLevel_eq_div_add_eps (S : NS) (i : ZMod S.mult) :
    nsLevel S i = S.aperyRep ⟨i.val, i.val_lt⟩ / S.mult + eps (m := S.mult) S.rho i := by
  unfold nsLevel eps
  set w := S.aperyRep ⟨i.val, i.val_lt⟩
  set q := w / S.mult
  have hdiv : w = S.mult * q + i.val := by
    have h := Nat.div_add_mod w S.mult
    have hmod : w % S.mult = i.val := S.aperyRep_mod ⟨i.val, i.val_lt⟩
    calc
      w = S.mult * (w / S.mult) + w % S.mult := (Nat.div_add_mod w S.mult).symm
      _ = S.mult * q + i.val := by rw [hmod]
  have hm := S.mult_pos
  by_cases hge : S.mult ≤ i.val + S.rho
  · rw [if_pos hge]
    let r := i.val + S.rho - S.mult
    have hrem : S.mult + r = i.val + S.rho := Nat.add_sub_cancel' hge
    have hwrho : w + S.rho = S.mult * (q + 1) + r := by
      calc
        w + S.rho = S.mult * q + (i.val + S.rho) := by rw [hdiv]; ring
        _ = S.mult * q + (S.mult + r) := by rw [hrem]
        _ = S.mult * (q + 1) + r := by ring
    rw [hwrho, Nat.mul_add_div hm]
    have hlt : r < S.mult := by
      have hi := i.val_lt
      have hr := S.rho_lt_mult
      dsimp [r]
      omega
    rw [Nat.div_eq_of_lt hlt]
  · rw [if_neg hge]
    have hwrho : w + S.rho = S.mult * q + (i.val + S.rho) := by rw [hdiv]; ring
    rw [hwrho, Nat.mul_add_div hm]
    have hlt : i.val + S.rho < S.mult := by omega
    rw [Nat.div_eq_of_lt hlt]

lemma nsLevel_le_q (S : NS) (i : ZMod S.mult) : nsLevel S i ≤ S.q := by
  unfold nsLevel
  set w := S.aperyRep ⟨i.val, i.val_lt⟩
  have hmem : w ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery ⟨i.val, i.val_lt⟩)
  have hle : w ≤ S.frob + S.mult := S.apery_le_frob_add_mult hmem
  have hEq : S.frob + S.mult + S.rho + 1 = (S.q + 1) * S.mult := by
    have hc := S.conductor_add_rho
    have hcdef : S.conductor = S.frob + 1 := rfl
    rw [hcdef] at hc
    calc
      S.frob + S.mult + S.rho + 1 = (S.frob + 1 + S.rho) + S.mult := by ring
      _ = S.q * S.mult + S.mult := by rw [hc]
      _ = (S.q + 1) * S.mult := by ring
  have hlt : w + S.rho < (S.q + 1) * S.mult := by omega
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul S.mult_pos]
  exact hlt

end CarryCore

namespace CarryCore

open NumericalSemigroup

lemma nsLevel_lower (S : NS) {i : ZMod S.mult} (hi : i ≠ 0) :
    1 + eps (m := S.mult) S.rho i ≤ nsLevel S i := by
  rw [nsLevel_eq_div_add_eps]
  set w := S.aperyRep ⟨i.val, i.val_lt⟩
  have hwS : w ∈ S := (S.aperyRep_spec ⟨i.val, i.val_lt⟩).1
  have hw_ne0 : w ≠ 0 := by
    intro hw0
    have hmod : w % S.mult = i.val := S.aperyRep_mod ⟨i.val, i.val_lt⟩
    rw [hw0, Nat.zero_mod] at hmod
    have hcast : (i.val : ZMod S.mult) = i := ZMod.natCast_zmod_val i
    rw [← hmod, Nat.cast_zero] at hcast
    exact hi hcast.symm
  have hw_ge : S.mult ≤ w := S.mult_le hwS (Nat.pos_of_ne_zero hw_ne0)
  have hdiv : 1 ≤ w / S.mult := by
    have hpos : 0 < w / S.mult := Nat.div_pos hw_ge S.mult_pos
    omega
  omega

lemma rstar_val_lt (S : NS) : (rstar S.mult S.rho).val < S.mult := by
  rw [rstar_val S.mult_pos S.rho_lt_mult]
  unfold rstarNat
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  omega

lemma aperyRep_rstar (S : NS) :
    S.aperyRep ⟨(rstar S.mult S.rho).val, rstar_val_lt S⟩ = S.frob + S.mult := by
  have hrem : (S.frob + S.mult) % S.mult = (rstar S.mult S.rho).val := by
    rw [rstar_val S.mult_pos S.rho_lt_mult]
    unfold rstarNat
    have h1 := S.conductor_add_mult_sub_one_eq
    have hcm : S.conductor + S.mult - 1 = S.frob + S.mult := S.conductor_add_mult_sub_one
    rw [hcm] at h1
    rw [← S.conductor_add_rho] at h1
    have hcdef : S.conductor = S.frob + 1 := rfl
    have hremlt := Nat.mod_lt (S.frob + S.mult) S.mult_pos
    have hrho := S.rho_lt_mult
    have hm := S.mult_pos
    omega
  have hmax_mem : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
  have h := S.eq_aperyRep_of_mem_apery hmax_mem
  have hidx : (⟨(S.frob + S.mult) % S.mult, Nat.mod_lt _ S.mult_pos⟩ : Fin S.mult) =
      ⟨(rstar S.mult S.rho).val, rstar_val_lt S⟩ := Fin.ext hrem
  rw [hidx] at h
  exact h.symm

lemma nsLevel_rstar (S : NS) : nsLevel S (rstar S.mult S.rho) = S.q := by
  unfold nsLevel
  rw [show (⟨(rstar S.mult S.rho).val, (rstar S.mult S.rho).val_lt⟩ : Fin S.mult) =
      ⟨(rstar S.mult S.rho).val, rstar_val_lt S⟩ from rfl]
  rw [aperyRep_rstar]
  have hc := S.conductor_add_rho
  have hcdef : S.conductor = S.frob + 1 := rfl
  rw [hcdef] at hc
  have hm := S.mult_pos
  have heq : S.frob + S.mult + S.rho = S.q * S.mult + (S.mult - 1) := by
    have h1 : S.frob + S.mult + S.rho = (S.frob + 1 + S.rho) + (S.mult - 1) := by
      omega
    rw [h1, hc]
  rw [heq, Nat.mul_comm S.q S.mult, Nat.mul_add_div S.mult_pos]
  have hlt : S.mult - 1 < S.mult := by omega
  rw [Nat.div_eq_of_lt hlt, Nat.add_zero]

end CarryCore

namespace CarryCore

open NumericalSemigroup

lemma aperyRep_add_le (S : NS) (i j : ZMod S.mult) :
    S.aperyRep ⟨(i + j).val, (i + j).val_lt⟩ ≤
      S.aperyRep ⟨i.val, i.val_lt⟩ + S.aperyRep ⟨j.val, j.val_lt⟩ := by
  have hmem : S.aperyRep ⟨i.val, i.val_lt⟩ + S.aperyRep ⟨j.val, j.val_lt⟩ ∈ S :=
    S.add_mem (S.aperyRep_spec ⟨i.val, i.val_lt⟩).1
      (S.aperyRep_spec ⟨j.val, j.val_lt⟩).1
  have hmod : (S.aperyRep ⟨i.val, i.val_lt⟩ + S.aperyRep ⟨j.val, j.val_lt⟩) % S.mult =
      (i + j).val := by
    rw [Nat.add_mod, S.aperyRep_mod, S.aperyRep_mod, ZMod.val_add]
  exact S.aperyRep_le ⟨(i + j).val, (i + j).val_lt⟩ hmem hmod

/-- For an actual numerical semigroup, the Apéry levels `nsLevel` satisfy the
carry-form Kunz inequalities of Theorem 1.1. -/
theorem nsLevel_isCarryKunz (S : NS) :
    IsCarryKunz S.mult S.rho S.q (nsLevel S) := by
  refine ⟨nsLevel_zero S, nsLevel_le_q S, ?_, nsLevel_rstar S, ?_⟩
  · intro i hi
    exact nsLevel_lower S hi
  · intro i j hij
    -- quotient-level inequality x_{i+j} ≤ x_i + x_j + delta
    set wi := S.aperyRep ⟨i.val, i.val_lt⟩
    set wj := S.aperyRep ⟨j.val, j.val_lt⟩
    set wc := S.aperyRep ⟨(i + j).val, (i + j).val_lt⟩
    set xi := wi / S.mult
    set xj := wj / S.mult
    set xc := wc / S.mult
    let δ : ℕ := if S.mult ≤ i.val + j.val then 1 else 0
    have hwi : wi = S.mult * xi + i.val := by
      have hmod := S.aperyRep_mod ⟨i.val, i.val_lt⟩
      calc
        wi = S.mult * (wi / S.mult) + wi % S.mult := (Nat.div_add_mod wi S.mult).symm
        _ = S.mult * xi + i.val := by rw [hmod]
    have hwj : wj = S.mult * xj + j.val := by
      have hmod := S.aperyRep_mod ⟨j.val, j.val_lt⟩
      calc
        wj = S.mult * (wj / S.mult) + wj % S.mult := (Nat.div_add_mod wj S.mult).symm
        _ = S.mult * xj + j.val := by rw [hmod]
    have hwc : wc = S.mult * xc + (i + j).val := by
      have hmod := S.aperyRep_mod ⟨(i + j).val, (i + j).val_lt⟩
      calc
        wc = S.mult * (wc / S.mult) + wc % S.mult := (Nat.div_add_mod wc S.mult).symm
        _ = S.mult * xc + (i + j).val := by rw [hmod]
    have hvadd := val_add_eq (m := S.mult) i j
    have hδ : (i + j).val + S.mult * δ = i.val + j.val := by
      dsimp [δ]
      exact hvadd
    have hsum_eq : wi + wj = S.mult * (xi + xj + δ) + (i + j).val := by
      rw [hwi, hwj]
      calc
        S.mult * xi + i.val + (S.mult * xj + j.val)
            = S.mult * (xi + xj) + (i.val + j.val) := by ring
        _ = S.mult * (xi + xj) + ((i + j).val + S.mult * δ) := by rw [hδ]
        _ = S.mult * (xi + xj + δ) + (i + j).val := by ring
    have hcut : wc ≤ wi + wj := aperyRep_add_le S i j
    rw [hwc, hsum_eq] at hcut
    have hcancel : S.mult * xc ≤ S.mult * (xi + xj + δ) :=
      Nat.le_of_add_le_add_right hcut
    have hx : xc ≤ xi + xj + δ :=
      Nat.le_of_mul_le_mul_left hcancel S.mult_pos
    -- convert to level inequality
    have hLi := nsLevel_eq_div_add_eps S i
    have hLj := nsLevel_eq_div_add_eps S j
    have hLc := nsLevel_eq_div_add_eps S (i + j)
    have hei : (nsLevel S i : ℤ) = (xi : ℤ) + (eps (m := S.mult) S.rho i : ℤ) := by
      rw [hLi]; rfl
    have hej : (nsLevel S j : ℤ) = (xj : ℤ) + (eps (m := S.mult) S.rho j : ℤ) := by
      rw [hLj]; rfl
    have hec : (nsLevel S (i + j) : ℤ) =
        (xc : ℤ) + (eps (m := S.mult) S.rho (i + j) : ℤ) := by
      rw [hLc]; rfl
    have hxZ : (xc : ℤ) ≤ (xi : ℤ) + (xj : ℤ) + (δ : ℤ) := by exact_mod_cast hx
    unfold kappa
    have hδZ : (δ : ℤ) = (if S.mult ≤ i.val + j.val then (1 : ℤ) else 0) := by
      by_cases h : S.mult ≤ i.val + j.val <;> simp [δ, h]
    rw [hδZ] at hxZ
    linarith

end CarryCore

namespace CarryCore

open NumericalSemigroup

/-- Level-sumset inclusion for actual numerical semigroups, transported from
the carry-form Kunz criterion. -/
theorem NS_level_sumset_subset (S : NS) (a b : ℕ) :
    levelSet (m := S.mult) (nsLevel S) a + levelSet (m := S.mult) (nsLevel S) b ⊆
      levelSet (m := S.mult) (nsLevel S) (a + b + 1) :=
  level_sumset_subset (m := S.mult) S.mult_pos S.rho_lt_mult
    (nsLevel_isCarryKunz S) a b

/-- Prime-multiplicity Cauchy–Davenport bound for actual numerical semigroups. -/
theorem NS_card_levelSet_prime_ge (S : NS) (hp : S.mult.Prime) (a b : ℕ)
    (hr : a + b + 1 < S.q) :
    (levelSet (m := S.mult) (nsLevel S) a).card +
        (levelSet (m := S.mult) (nsLevel S) b).card - 1 ≤
      (levelSet (m := S.mult) (nsLevel S) (a + b + 1)).card :=
  card_levelSet_prime_ge (m := S.mult) (rho := S.rho) hp S.mult_pos S.rho_lt_mult
    (nsLevel_isCarryKunz S) a b hr

/-- Formal finite obstruction to the type-II `q=5` signature: no carry-form
level function on `ZMod 71` with `rho=24`, `q=5`, `|L_1|=5`, `|L_3|=8` exists. -/
theorem no_typeII_carryKunz (ell : ZMod 71 → ℕ)
    (h : IsCarryKunz 71 24 5 ell)
    (h1 : (levelSet (m := 71) ell 1).card = 5)
    (h3 : (levelSet (m := 71) ell 3).card = 8) : False := by
  have hp : Nat.Prime 71 := by norm_num
  have hcd := card_levelSet_prime_ge (m := 71) (rho := 24) hp (by norm_num) (by norm_num)
    h 1 1 (by norm_num)
  rw [h1, h3] at hcd
  omega

end CarryCore

#print axioms CarryCore.theta_identity
#print axioms CarryCore.level_sumset_subset
#print axioms CarryCore.card_levelSet_prime_ge
#print axioms CarryCore.w_add_eq
#print axioms CarryCore.w_le_add_iff
#print axioms CarryCore.forced3_subset_level3
#print axioms CarryCore.completion_algebra
#print axioms CarryCore.NS_completion_identity
#print axioms CarryCore.NS_completion_iff
#print axioms CarryCore.nsLevel_isCarryKunz
#print axioms CarryCore.NS_level_sumset_subset
#print axioms CarryCore.NS_card_levelSet_prime_ge
#print axioms CarryCore.no_typeII_carryKunz

namespace CarryCore

variable {m : ℕ} [NeZero m]

/-- Integer version of the Kunz coordinate `x_i = ell_i - eps_i`. -/
def xInt (rho : ℕ) (ell : ZMod m → ℕ) (i : ZMod m) : ℤ :=
  (ell i : ℤ) - (eps (m := m) rho i : ℤ)

/-- Finite equivalence between the carry-form Kunz inequalities and the
standard Kunz inequalities in the coordinates `x_i = ell_i - eps_i`
(Theorem 1.1, finite half). -/
theorem isCarryKunz_iff_xInt (hm : 0 < m) (hrho : rho < m) {q : ℕ}
    {ell : ZMod m → ℕ} :
    IsCarryKunz m rho q ell ↔
      ell 0 = 0 ∧ (∀ i, ell i ≤ q) ∧ ell (rstar m rho) = q ∧
        (∀ i, i ≠ 0 → (1 : ℤ) ≤ xInt (m := m) rho ell i) ∧
        (∀ i j, i + j ≠ 0 →
          xInt (m := m) rho ell (i + j) ≤
            xInt (m := m) rho ell i + xInt (m := m) rho ell j +
              (if m ≤ i.val + j.val then (1 : ℤ) else 0)) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.2.1, ?_, ?_⟩
    · intro i hi
      have hlow := h.2.2.1 i hi
      have hlowZ : (1 : ℤ) + (eps (m := m) rho i : ℤ) ≤ (ell i : ℤ) := by
        exact_mod_cast hlow
      unfold xInt
      linarith
    · intro i j hij
      have hle := h.2.2.2.2 i j hij
      unfold xInt
      unfold kappa at hle
      linarith
  · rintro ⟨h0, hle, hrs, hlow, hkunz⟩
    refine ⟨h0, hle, ?_, hrs, ?_⟩
    · intro i hi
      have hx := hlow i hi
      have hxZ : (1 : ℤ) + (eps (m := m) rho i : ℤ) ≤ (ell i : ℤ) := by
        unfold xInt at hx
        linarith
      exact_mod_cast hxZ
    · intro i j hij
      have hx := hkunz i j hij
      unfold kappa
      unfold xInt at hx
      linarith

end CarryCore

#print axioms CarryCore.isCarryKunz_iff_xInt
