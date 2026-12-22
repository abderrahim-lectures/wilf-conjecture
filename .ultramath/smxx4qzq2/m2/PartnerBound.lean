import CarryKunz
import Mathlib

/-!
# Deficit identity and partner bound for admissible Kunz vectors

This file builds on `CarryKunz.Admissible` (the carry-form Kunz
realisability criterion) and formalises:

* the deficit identity `d_u + d_v - d_r = q + η` for a decomposition
  `w_u + w_v = w_r`, with `η ∈ {-1,0,1}`;
* the partner bound (counting decomposable Apéry residues via the
  large-deficit set `2 d_u ≥ q - 1`).

All arithmetic is exact natural/integer arithmetic.
-/

namespace PartnerBound

open CarryKunz
open scoped BigOperators

variable {m q rho : ℕ} {x : ℕ → ℕ}

/-- Deficit `d_i = q - (x_i + ε_i) = b_i - k_i`.  For `i < m` this is
nonnegative for admissible `x`. -/
def deficit (m q rho : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  q - lev m rho x i

/-- The coefficient `A_i = q - d_i = x_i + ε_i = lev_i`. -/
def Acoef (m rho : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  lev m rho x i

/-- The carry bit `ε = 1` iff `m ≤ u + v`. -/
def carry (m u v : ℕ) : ℕ := if m ≤ u + v then 1 else 0

lemma deficit_eq_q_sub_lev (hm : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    deficit m q rho x i = q - lev m rho x i := rfl

lemma deficit_add_lev (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    deficit m q rho x i + lev m rho x i = q := by
  unfold deficit
  have hle : lev m rho x i ≤ q := by
    unfold lev
    have := adm_hxq h hi
    omega
  omega

lemma lev_eq_q_sub_deficit (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    lev m rho x i = q - deficit m q rho x i := by
  have := deficit_add_lev h hi
  omega

lemma deficit_le_q (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    deficit m q rho x i ≤ q := Nat.sub_le _ _

lemma lev_ge_one (h : Admissible m q rho x) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    1 ≤ lev m rho x i := by
  unfold lev
  have := adm_hx1 h hi1 him
  omega

lemma Acoef_ge_one (h : Admissible m q rho x) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    1 ≤ Acoef m rho x i := lev_ge_one h hi1 him

lemma Acoef_le_q (h : Admissible m q rho x) {i : ℕ} (hi : i < m) :
    Acoef m rho x i ≤ q := by
  unfold Acoef lev
  exact adm_hxq h hi

lemma deficit_le_q_pred (h : Admissible m q rho x) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    deficit m q rho x i ≤ q - 1 := by
  unfold deficit lev
  have hx := adm_hx1 h hi1 him
  have heps : eps m rho i ≤ 1 := by unfold eps; split_ifs <;> omega
  omega

/-- `wval` is at least `m` for nonzero residues of an admissible vector. -/
lemma wval_ge_mult (h : Admissible m q rho x) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    m ≤ wval m x i := by
  unfold wval
  have hx := adm_hx1 h hi1 him
  have hmul : m ≤ m * x i := by
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * x i := Nat.mul_le_mul_left m hx
  omega

/-- The carry-form Kunz identity in deficit coordinates:
if `w_u + w_v = w_r` with `r = (u+v) % m`, then
`d_u + d_v - d_r = q + ε + δ_r - δ_u - δ_v`. -/
lemma deficit_identity (h : Admissible m q rho x) {u v : ℕ}
    (hu : u < m) (hv : v < m)
    (heq : wval m x u + wval m x v = wval m x ((u + v) % m)) :
    (deficit m q rho x u : ℤ) + (deficit m q rho x v : ℤ) -
        (deficit m q rho x ((u + v) % m) : ℤ) =
      (q : ℤ) + (carry m u v : ℤ) + (eps m rho ((u + v) % m) : ℤ) -
        (eps m rho u : ℤ) - (eps m rho v : ℤ) := by
  have hm := adm_hm h
  have hmpos : 0 < m := by omega
  set r := (u + v) % m with hrdef
  have hr : r < m := by rw [hrdef]; exact Nat.mod_lt _ hmpos
  have hsum : u + v = r + m * carry m u v := by
    unfold carry
    rw [hrdef]
    exact add_eq_mod_add_mul hm hu hv
  have h1 : wval m x u + wval m x v = r + m * (carry m u v + x u + x v) := by
    calc wval m x u + wval m x v = (u + v) + m * (x u + x v) := by
          unfold wval; ring
      _ = (r + m * carry m u v) + m * (x u + x v) := by rw [hsum]
      _ = r + m * (carry m u v + x u + x v) := by ring
  have hxr : x r = carry m u v + x u + x v := by
    have h2 : r + m * x r = r + m * (carry m u v + x u + x v) := by
      calc r + m * x r = wval m x r := rfl
        _ = wval m x u + wval m x v := heq.symm
        _ = r + m * (carry m u v + x u + x v) := h1
    have h3 : m * x r = m * (carry m u v + x u + x v) :=
      Nat.add_left_cancel h2
    exact Nat.mul_left_cancel hmpos h3
  have hdu : deficit m q rho x u = q - (x u + eps m rho u) := rfl
  have hdv : deficit m q rho x v = q - (x v + eps m rho v) := rfl
  have hdr : deficit m q rho x r = q - (x r + eps m rho r) := rfl
  have hle_u : x u + eps m rho u ≤ q := adm_hxq h hu
  have hle_v : x v + eps m rho v ≤ q := adm_hxq h hv
  have hle_r : x r + eps m rho r ≤ q := adm_hxq h hr
  rw [hdu, hdv, hdr, hxr]
  omega

lemma eps_eq_one_iff (hrho : rho < m) {i : ℕ} :
    eps m rho i = 1 ↔ m ≤ i + rho := by
  by_cases h : m ≤ i + rho
  · simp [eps, h]
  · simp [eps, h]

lemma eps_eq_zero_iff (hrho : rho < m) {i : ℕ} :
    eps m rho i = 0 ↔ i + rho < m := by
  by_cases h : m ≤ i + rho
  · simp [eps, h]
  · simp [eps, h]; omega

lemma carry_eq_one_iff {m u v : ℕ} : carry m u v = 1 ↔ m ≤ u + v := by
  by_cases h : m ≤ u + v <;> simp [carry, h]

lemma carry_eq_zero_iff {m u v : ℕ} : carry m u v = 0 ↔ u + v < m := by
  by_cases h : m ≤ u + v <;> simp [carry, h]; omega

/-- The exponent `η = ε + δ_r - δ_u - δ_v` lies in `[-1,1]`. -/
lemma eta_bounds (h : Admissible m q rho x) {u v : ℕ}
    (hu1 : 1 ≤ u) (hu : u < m) (hv1 : 1 ≤ v) (hv : v < m) :
    -1 ≤ (carry m u v : ℤ) + (eps m rho ((u + v) % m) : ℤ) -
        (eps m rho u : ℤ) - (eps m rho v : ℤ) ∧
    (carry m u v : ℤ) + (eps m rho ((u + v) % m) : ℤ) -
        (eps m rho u : ℤ) - (eps m rho v : ℤ) ≤ 1 := by
  have hm := adm_hm h
  have hrho := adm_hrho h
  have hmpos : 0 < m := by omega
  set r := (u + v) % m with hrdef
  have hr : r < m := by rw [hrdef]; exact Nat.mod_lt _ hmpos
  by_cases hc : m ≤ u + v
  · have hr_eq : r = u + v - m := by
      rw [hrdef, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]
    unfold carry eps
    simp only [if_pos hc]
    split_ifs <;> omega
  · have huv : u + v < m := by omega
    have hr_eq : r = u + v := by
      rw [hrdef, Nat.mod_eq_of_lt huv]
    unfold carry eps
    simp only [if_neg hc]
    split_ifs <;> omega

/-- For any decomposition `w_u + w_v = w_r` with `u,v,r ∈ [1,m-1]`,
the two deficits satisfy `d_u + d_v ≥ q - 1`. -/
lemma deficit_pair_ge (h : Admissible m q rho x) {u v : ℕ}
    (hu1 : 1 ≤ u) (hu : u < m) (hv1 : 1 ≤ v) (hv : v < m)
    (heq : wval m x u + wval m x v = wval m x ((u + v) % m)) :
    q - 1 ≤ deficit m q rho x u + deficit m q rho x v := by
  have hm := adm_hm h
  have hmpos : 0 < m := by omega
  set r := (u + v) % m with hrdef
  have hr : r < m := Nat.mod_lt _ hmpos
  have hident := deficit_identity h hu hv heq
  have heta := (eta_bounds h hu1 hu hv1 hv).1
  have hposu := wval_ge_mult h hu1 hu
  have hposv := wval_ge_mult h hv1 hv
  have hr1 : 1 ≤ r := by
    by_contra hr1
    have hr_eq0 : r = 0 := by omega
    have hw0 : wval m x r = 0 := by
      rw [hr_eq0]
      exact wval_zero (adm_hx0 h)
    omega
  have hdr : (0 : ℤ) ≤ (deficit m q rho x r : ℤ) := by positivity
  have hq : (1 : ℤ) ≤ (q : ℤ) := by have := adm_hq h; omega
  omega

/-- Residues `r ∈ [1,m-1]` whose Apéry element `w_r` is decomposable as
`w_u + w_v` with `u,v ∈ [1,m-1]`. -/
noncomputable def Dset (m q rho : ℕ) (x : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun r =>
    1 ≤ r ∧ ∃ u v, 1 ≤ u ∧ u < m ∧ 1 ≤ v ∧ v < m ∧
      wval m x u + wval m x v = wval m x r)

lemma mem_Dset {m q rho : ℕ} {x : ℕ → ℕ} {r : ℕ} :
    r ∈ Dset m q rho x ↔
      1 ≤ r ∧ r < m ∧ ∃ u v, 1 ≤ u ∧ u < m ∧ 1 ≤ v ∧ v < m ∧
        wval m x u + wval m x v = wval m x r := by
  classical
  unfold Dset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr, h1, h2⟩
    exact ⟨h1, hr, h2⟩
  · rintro ⟨h1, hr, h2⟩
    exact ⟨hr, h1, h2⟩

/-- Residues in `[1,m-1]` with large deficit `2 d_u ≥ q-1`. -/
noncomputable def Lset (m q rho : ℕ) (x : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun u => 1 ≤ u ∧ q - 1 ≤ 2 * deficit m q rho x u)

lemma mem_Lset {m q rho : ℕ} {x : ℕ → ℕ} {u : ℕ} :
    u ∈ Lset m q rho x ↔ 1 ≤ u ∧ u < m ∧ q - 1 ≤ 2 * deficit m q rho x u := by
  classical
  unfold Lset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hu, h1, h2⟩
    exact ⟨h1, hu, h2⟩
  · rintro ⟨h1, hu, h2⟩
    exact ⟨hu, h1, h2⟩

/-- Nonzero residues outside the large-deficit set. -/
noncomputable def Rest (m q rho : ℕ) (x : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun v => 1 ≤ v ∧ v ∉ Lset m q rho x)

lemma mem_Rest {m q rho : ℕ} {x : ℕ → ℕ} {v : ℕ} :
    v ∈ Rest m q rho x ↔ 1 ≤ v ∧ v < m ∧ v ∉ Lset m q rho x := by
  classical
  unfold Rest
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hv, h1, h2⟩
    exact ⟨h1, hv, h2⟩
  · rintro ⟨h1, hv, h2⟩
    exact ⟨hv, h1, h2⟩

/-- Sum of deficits outside the large-deficit set. -/
noncomputable def sigmaSum (m q rho : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Rest m q rho x, deficit m q rho x v

/-- The right-hand side of the partner bound. -/
noncomputable def partnerBound (m q rho : ℕ) (x : ℕ → ℕ) : ℕ :=
  let L := Lset m q rho x
  let k := L.card
  let sig := sigmaSum m q rho x
  Nat.choose (k + 1) 2 +
    ∑ u ∈ L, (if lev m rho x u = 1 then sig else sig / (lev m rho x u - 1))

/-- Two distinct residues in `[0,m-1]` have distinct Apéry values. -/
lemma wval_inj_on {m : ℕ} {x : ℕ → ℕ} {r s : ℕ} (hr : r < m) (hs : s < m)
    (h : wval m x r = wval m x s) : r = s := by
  have h1 : wval m x r % m = wval m x s % m := congrArg (fun t => t % m) h
  rw [wval_mod m x hr, wval_mod m x hs] at h1
  exact h1

/-- The target residue of a decomposition is the sum of residues modulo `m`. -/
lemma target_eq_mod {m : ℕ} {x : ℕ → ℕ} {u v r : ℕ}
    (hu : u < m) (hv : v < m) (hr : r < m)
    (heq : wval m x u + wval m x v = wval m x r) :
    r = (u + v) % m := by
  have h1 : (wval m x u + wval m x v) % m = wval m x r % m := by rw [heq]
  rw [Nat.add_mod, wval_mod m x hu, wval_mod m x hv, wval_mod m x hr] at h1
  exact h1.symm

/-- In every decomposition `w_u + w_v = w_r` at least one endpoint is in
the large-deficit set `Lset`. -/
lemma decomp_endpoint_in_Lset (h : Admissible m q rho x) {u v r : ℕ}
    (hu1 : 1 ≤ u) (hu : u < m) (hv1 : 1 ≤ v) (hv : v < m)
    (hr : r < m) (heq : wval m x u + wval m x v = wval m x r) :
    u ∈ Lset m q rho x ∨ v ∈ Lset m q rho x := by
  by_contra hnot
  push_neg at hnot
  have hm := adm_hm h
  have hmpos : 0 < m := by omega
  have hr_eq : r = (u + v) % m := target_eq_mod hu hv hr heq
  have heq' : wval m x u + wval m x v = wval m x ((u + v) % m) := by
    rw [← hr_eq]; exact heq
  have hpair := deficit_pair_ge h hu1 hu hv1 hv heq'
  have hu_not : ¬ (q - 1 ≤ 2 * deficit m q rho x u) := by
    intro hc
    exact hnot.1 ((mem_Lset).2 ⟨hu1, hu, hc⟩)
  have hv_not : ¬ (q - 1 ≤ 2 * deficit m q rho x v) := by
    intro hc
    exact hnot.2 ((mem_Lset).2 ⟨hv1, hv, hc⟩)
  omega

/-- A cross partner `v ∉ L` of `u ∈ L` satisfies `d_v ≥ A_u - 1`. -/
lemma cross_partner_ge_A_sub_one (h : Admissible m q rho x) {u v r : ℕ}
    (hu : u ∈ Lset m q rho x) (hv : v ∈ Rest m q rho x)
    (hr : r < m) (heq : wval m x u + wval m x v = wval m x r) :
    Acoef m rho x u - 1 ≤ deficit m q rho x v := by
  have hu' := (mem_Lset).1 hu
  have hv' := (mem_Rest).1 hv
  have hu1 : 1 ≤ u := hu'.1
  have hum : u < m := hu'.2.1
  have hv1 : 1 ≤ v := hv'.1
  have hvm : v < m := hv'.2.1
  have hm := adm_hm h
  have hmpos : 0 < m := by omega
  have hr_eq : r = (u + v) % m := target_eq_mod hum hvm hr heq
  have heq' : wval m x u + wval m x v = wval m x ((u + v) % m) := by
    rw [← hr_eq]; exact heq
  have hpair := deficit_pair_ge h hu1 hum hv1 hvm heq'
  have hdu := deficit_add_lev h hum
  unfold Acoef
  omega

/-- If `u ∈ L` has `A_u = 1` (i.e. `d_u = q-1`) then any cross partner
`v ∉ L` in a decomposition has `d_v ≥ 1`. -/
lemma zero_partner_impossible (h : Admissible m q rho x) {u v r : ℕ}
    (hu : u ∈ Lset m q rho x) (hv : v ∈ Rest m q rho x)
    (hA : Acoef m rho x u = 1) (hr : r < m)
    (heq : wval m x u + wval m x v = wval m x r) :
    1 ≤ deficit m q rho x v := by
  have hu' := (mem_Lset).1 hu
  have hv' := (mem_Rest).1 hv
  have hu1 : 1 ≤ u := hu'.1
  have hum : u < m := hu'.2.1
  have hv1 : 1 ≤ v := hv'.1
  have hvm : v < m := hv'.2.1
  have hm := adm_hm h
  have hrho := adm_hrho h
  have hmpos : 0 < m := by omega
  have hr_eq : r = (u + v) % m := target_eq_mod hum hvm hr heq
  have heq' : wval m x u + wval m x v = wval m x ((u + v) % m) := by
    rw [← hr_eq]; exact heq
  by_contra hlt
  have hdv : deficit m q rho x v = 0 := by omega
  have hdu : deficit m q rho x u = q - 1 := by
    have := deficit_add_lev h hum
    unfold Acoef at hA
    omega
  have hdulev : lev m rho x u = 1 := by
    unfold Acoef at hA; exact hA
  have hxu : x u ≥ 1 := adm_hx1 h hu1 hum
  have hepsu : eps m rho u = 0 := by
    have : lev m rho x u = x u + eps m rho u := rfl
    omega
  have hident := deficit_identity h hum hvm heq'
  have heta := (eta_bounds h hu1 hum hv1 hvm)
  rw [← hr_eq] at hident heta
  have hdr_nonneg : (0 : ℤ) ≤ (deficit m q rho x r : ℤ) := by positivity
  have hq : (1 : ℤ) ≤ (q : ℤ) := by have := adm_hq h; omega
  -- From the identity with d_v = 0 and d_u = q-1 derive η = -1 and d_r = 0.
  have heta_eq : (carry m u v : ℤ) + (eps m rho r : ℤ) -
      (eps m rho u : ℤ) - (eps m rho v : ℤ) = -1 := by
    rw [hdv, hdu] at hident
    have hqnat : 1 ≤ q := adm_hq h
    omega
  have hbits : ∀ i, eps m rho i = 0 ∨ eps m rho i = 1 := by
    intro i
    unfold eps
    split_ifs <;> omega
  have hcbit : carry m u v = 0 ∨ carry m u v = 1 := by
    unfold carry
    split_ifs <;> omega
  have heps_le : ∀ i, eps m rho i ≤ 1 := by
    intro i; rcases hbits i with h0 | h1 <;> omega
  have hcarry_le : carry m u v ≤ 1 := by
    rcases hcbit with h0 | h1 <;> omega
  -- Derive the bit values.
  have hcarry0 : carry m u v = 0 := by
    have := heps_le r; have := heps_le v; have := heps_le u
    omega
  have hepsr0 : eps m rho r = 0 := by
    have := heps_le r; have := heps_le v; have := heps_le u
    omega
  have hepsv1 : eps m rho v = 1 := by
    have := heps_le r; have := heps_le v; have := heps_le u
    omega
  have huv_lt : u + v < m := (carry_eq_zero_iff).mp hcarry0
  have hr_eq_sum : r = u + v := by
    rw [hr_eq, Nat.mod_eq_of_lt huv_lt]
  have hv_ge : m ≤ v + rho := (eps_eq_one_iff hrho).mp hepsv1
  have hr_ge : m ≤ r + rho := by omega
  have hepsr1 : eps m rho r = 1 := (eps_eq_one_iff hrho).mpr hr_ge
  omega

/-- A decomposition witness `(u,v)` of the target residue `r`. -/
def IsDecomp (m : ℕ) (x : ℕ → ℕ) (u v r : ℕ) : Prop :=
  1 ≤ u ∧ u < m ∧ 1 ≤ v ∧ v < m ∧ wval m x u + wval m x v = wval m x r

lemma isDecomp_iff (m : ℕ) (x : ℕ → ℕ) (u v r : ℕ) :
    IsDecomp m x u v r ↔
      1 ≤ u ∧ u < m ∧ 1 ≤ v ∧ v < m ∧ wval m x u + wval m x v = wval m x r := Iff.rfl

/-- First coordinate of the chosen decomposition of `r`. -/
noncomputable def pickU (m q rho : ℕ) (x : ℕ → ℕ) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ u v, IsDecomp m x u v r then Classical.choose h else 0

/-- Second coordinate of the chosen decomposition of `r`. -/
noncomputable def pickV (m q rho : ℕ) (x : ℕ → ℕ) (r : ℕ) : ℕ := by
  classical
  exact if h : ∃ u v, IsDecomp m x u v r then
    Classical.choose (Classical.choose_spec h) else 0

lemma pick_isDecomp {m q rho : ℕ} {x : ℕ → ℕ} {r : ℕ}
    (hD : r ∈ Dset m q rho x) :
    IsDecomp m x (pickU m q rho x r) (pickV m q rho x r) r := by
  classical
  have hmem := (mem_Dset).mp hD
  have hex : ∃ u v, IsDecomp m x u v r := hmem.2.2
  have hu : pickU m q rho x r = Classical.choose hex := by
    unfold pickU
    exact dif_pos hex
  have hv : pickV m q rho x r =
      Classical.choose (Classical.choose_spec hex) := by
    unfold pickV
    exact dif_pos hex
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  rw [hu, hv]
  exact hspec

/-- The endpoint of the chosen decomposition which lies in `Lset`. -/
noncomputable def assignedU (m q rho : ℕ) (x : ℕ → ℕ) (r : ℕ) : ℕ :=
  if pickU m q rho x r ∈ Lset m q rho x then pickU m q rho x r
  else pickV m q rho x r

/-- The other endpoint of the chosen decomposition. -/
noncomputable def assignedV (m q rho : ℕ) (x : ℕ → ℕ) (r : ℕ) : ℕ :=
  if pickU m q rho x r ∈ Lset m q rho x then pickV m q rho x r
  else pickU m q rho x r

/-- Targets whose chosen decomposition has both endpoints in `Lset`. -/
noncomputable def LLset (m q rho : ℕ) (x : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Dset m q rho x).filter (fun r =>
    pickU m q rho x r ∈ Lset m q rho x ∧ pickV m q rho x r ∈ Lset m q rho x)

/-- Targets assigned to a cross partner with large endpoint `u`. -/
noncomputable def Cross (m q rho : ℕ) (x : ℕ → ℕ) (u : ℕ) : Finset ℕ := by
  classical
  exact (Dset m q rho x).filter (fun r =>
    assignedU m q rho x r = u ∧ assignedV m q rho x r ∉ Lset m q rho x)

lemma assignedU_mem_Lset (h : Admissible m q rho x) {r : ℕ}
    (hD : r ∈ Dset m q rho x) :
    assignedU m q rho x r ∈ Lset m q rho x := by
  classical
  have hdec := pick_isDecomp hD
  have hDmem := (mem_Dset).mp hD
  have hr : r < m := hDmem.2.1
  have hor := decomp_endpoint_in_Lset h hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hr hdec.2.2.2.2
  unfold assignedU
  by_cases hU : pickU m q rho x r ∈ Lset m q rho x
  · rw [if_pos hU]; exact hU
  · rw [if_neg hU]
    rcases hor with h | h
    · exact absurd h hU
    · exact h

lemma assignedV_mem_range (h : Admissible m q rho x) {r : ℕ}
    (hD : r ∈ Dset m q rho x) :
    1 ≤ assignedV m q rho x r ∧ assignedV m q rho x r < m := by
  classical
  have hdec := pick_isDecomp hD
  unfold assignedV
  by_cases hU : pickU m q rho x r ∈ Lset m q rho x
  · rw [if_pos hU]; exact ⟨hdec.2.2.1, hdec.2.2.2.1⟩
  · rw [if_neg hU]; exact ⟨hdec.1, hdec.2.1⟩

lemma assignedV_not_Lset_of_not_LL (h : Admissible m q rho x) {r : ℕ}
    (hD : r ∈ Dset m q rho x) (hnot : r ∉ LLset m q rho x) :
    assignedV m q rho x r ∉ Lset m q rho x := by
  classical
  have hdec := pick_isDecomp hD
  have hDmem := (mem_Dset).mp hD
  have hr : r < m := hDmem.2.1
  have hor := decomp_endpoint_in_Lset h hdec.1 hdec.2.1 hdec.2.2.1 hdec.2.2.2.1 hr hdec.2.2.2.2
  have hnotboth : ¬ (pickU m q rho x r ∈ Lset m q rho x ∧
      pickV m q rho x r ∈ Lset m q rho x) := by
    intro hboth
    exact hnot (Finset.mem_filter.mpr ⟨hD, hboth⟩)
  unfold assignedV
  by_cases hU : pickU m q rho x r ∈ Lset m q rho x
  · rw [if_pos hU]
    intro hV
    exact hnotboth ⟨hU, hV⟩
  · rw [if_neg hU]
    intro hUmem
    exact hU hUmem

lemma assigned_decomp (h : Admissible m q rho x) {r : ℕ}
    (hD : r ∈ Dset m q rho x) :
    wval m x (assignedU m q rho x r) + wval m x (assignedV m q rho x r) =
      wval m x r := by
  classical
  have hdec := pick_isDecomp hD
  unfold assignedU assignedV
  by_cases hU : pickU m q rho x r ∈ Lset m q rho x
  · simp [hU, hdec.2.2.2.2]
  · simp [hU, add_comm, hdec.2.2.2.2]

lemma Dset_subset_LL_union_biUnion (h : Admissible m q rho x) :
    Dset m q rho x ⊆
      LLset m q rho x ∪ (Lset m q rho x).biUnion (Cross m q rho x) := by
  classical
  intro r hr
  by_cases hLL : r ∈ LLset m q rho x
  · exact Finset.mem_union_left _ hLL
  · apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨assignedU m q rho x r, assignedU_mem_Lset h hr, ?_⟩
    refine Finset.mem_filter.mpr ⟨hr, rfl, ?_⟩
    exact assignedV_not_Lset_of_not_LL h hr hLL

lemma cross_injection (h : Admissible m q rho x) {u : ℕ}
    {r s : ℕ} (hr : r ∈ Cross m q rho x u) (hs : s ∈ Cross m q rho x u)
    (hveq : assignedV m q rho x r = assignedV m q rho x s) : r = s := by
  classical
  have hrmem := Finset.mem_filter.mp hr
  have hsmem := Finset.mem_filter.mp hs
  have hDr : r ∈ Dset m q rho x := hrmem.1
  have hDs : s ∈ Dset m q rho x := hsmem.1
  have hu_r : assignedU m q rho x r = u := hrmem.2.1
  have hu_s : assignedU m q rho x s = u := hsmem.2.1
  have hwr : wval m x r = wval m x (assignedU m q rho x r) + wval m x (assignedV m q rho x r) :=
    (assigned_decomp h hDr).symm
  have hws : wval m x s = wval m x (assignedU m q rho x s) + wval m x (assignedV m q rho x s) :=
    (assigned_decomp h hDs).symm
  have hw_eq : wval m x r = wval m x s := by
    rw [hwr, hws, hu_r, hu_s, hveq]
  have hrm : r < m := ((mem_Dset).mp hDr).2.1
  have hsm : s < m := ((mem_Dset).mp hDs).2.1
  exact wval_inj_on hrm hsm hw_eq

/-- Symmetric sum of Apéry values, used to reconstruct the target from an
unordered pair of residues. -/
noncomputable def pairWSum (m : ℕ) (x : ℕ → ℕ) : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun a b => wval m x a + wval m x b, by
    intro a b
    exact Nat.add_comm (wval m x a) (wval m x b)⟩

lemma pairWSum_mk (m : ℕ) (x : ℕ → ℕ) (a b : ℕ) :
    pairWSum m x s(a, b) = wval m x a + wval m x b := by
  simp [pairWSum, Sym2.lift_mk]

/-- Unordered pair of residues chosen for a target. -/
noncomputable def pairMap (m q rho : ℕ) (x : ℕ → ℕ) (r : ℕ) : Sym2 ℕ :=
  s(pickU m q rho x r, pickV m q rho x r)

lemma pairMap_mem_sym2 {m q rho : ℕ} {x : ℕ → ℕ} {r : ℕ}
    (hr : r ∈ LLset m q rho x) :
    pairMap m q rho x r ∈ (Lset m q rho x).sym2 := by
  classical
  have hboth := (Finset.mem_filter.mp hr).2
  unfold pairMap
  rw [Finset.mk_mem_sym2_iff]
  exact hboth

lemma pairMap_inj {m q rho : ℕ} {x : ℕ → ℕ} {r s : ℕ}
    (hr : r ∈ LLset m q rho x) (hs : s ∈ LLset m q rho x)
    (heq : pairMap m q rho x r = pairMap m q rho x s) : r = s := by
  classical
  have hDr : r ∈ Dset m q rho x := (Finset.mem_filter.mp hr).1
  have hDs : s ∈ Dset m q rho x := (Finset.mem_filter.mp hs).1
  have hdecR := pick_isDecomp hDr
  have hdecS := pick_isDecomp hDs
  have hsum : wval m x (pickU m q rho x r) + wval m x (pickV m q rho x r) =
      wval m x (pickU m q rho x s) + wval m x (pickV m q rho x s) := by
    have h := congrArg (pairWSum m x) heq
    simpa [pairMap, pairWSum_mk] using h
  have hwr : wval m x r =
      wval m x (pickU m q rho x r) + wval m x (pickV m q rho x r) :=
    hdecR.2.2.2.2.symm
  have hws : wval m x s =
      wval m x (pickU m q rho x s) + wval m x (pickV m q rho x s) :=
    hdecS.2.2.2.2.symm
  have hw_eq : wval m x r = wval m x s := by rw [hwr, hws, hsum]
  have hrm : r < m := ((mem_Dset).mp hDr).2.1
  have hsm : s < m := ((mem_Dset).mp hDs).2.1
  exact wval_inj_on hrm hsm hw_eq

lemma LL_card_le_choose (m q rho : ℕ) (x : ℕ → ℕ) :
    (LLset m q rho x).card ≤ Nat.choose ((Lset m q rho x).card + 1) 2 := by
  classical
  have hmaps : Set.MapsTo (pairMap m q rho x) ↑(LLset m q rho x)
      ↑((Lset m q rho x).sym2) := by
    intro r hr
    exact pairMap_mem_sym2 hr
  have hinj : Set.InjOn (pairMap m q rho x) ↑(LLset m q rho x) := by
    intro r hr s hs heq
    exact pairMap_inj hr hs heq
  have hcard := Finset.card_le_card_of_injOn (pairMap m q rho x) hmaps hinj
  rw [Finset.card_sym2] at hcard
  exact hcard

/-- If every element of a finite set is at least `a ≥ 1`, its cardinality is
at most the sum of the values divided by `a`. -/
lemma card_filter_le_sum_div (s : Finset ℕ) (f : ℕ → ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (s.filter (fun v => a ≤ f v)).card ≤ (∑ v ∈ s, f v) / a := by
  classical
  set E := s.filter (fun v => a ≤ f v) with hE
  have h1 : E.card * a ≤ ∑ v ∈ E, f v := by
    calc E.card * a = ∑ v ∈ E, a := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ E, f v := by
          apply Finset.sum_le_sum
          intro v hv
          exact (Finset.mem_filter.mp hv).2
  have h2 : ∑ v ∈ E, f v ≤ ∑ v ∈ s, f v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro v hv hvnot
      exact Nat.zero_le _
  have h3 : E.card * a ≤ ∑ v ∈ s, f v := le_trans h1 h2
  have hpos : 0 < a := by omega
  rw [Nat.le_div_iff_mul_le hpos]
  exact h3

lemma cross_card_le (h : Admissible m q rho x) {u : ℕ}
    (hu : u ∈ Lset m q rho x) :
    (Cross m q rho x u).card ≤
      (if Acoef m rho x u = 1 then sigmaSum m q rho x
       else sigmaSum m q rho x / (Acoef m rho x u - 1)) := by
  classical
  have hu_mem := (mem_Lset).mp hu
  have hu1 : 1 ≤ u := hu_mem.1
  have hum : u < m := hu_mem.2.1
  by_cases hA : Acoef m rho x u = 1
  · rw [if_pos hA]
    -- Map each cross target to its small endpoint `assignedV`; it has deficit ≥ 1.
    set T := (Rest m q rho x).filter (fun v => 1 ≤ deficit m q rho x v) with hT
    have hmaps : Set.MapsTo (assignedV m q rho x) ↑(Cross m q rho x u) ↑T := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hD : r ∈ Dset m q rho x := hr'.1
      have hVnot := hr'.2.2
      have hVrange := assignedV_mem_range h hD
      have hsub := ((mem_Dset).mp hD).2.1
      have hrRest : assignedV m q rho x r ∈ Rest m q rho x :=
        (mem_Rest).2 ⟨hVrange.1, hVrange.2, hVnot⟩
      have hdec := assigned_decomp h hD
      -- Here `assignedU r = u` from `hr`.
      have hAu : assignedU m q rho x r = u := hr'.2.1
      have hdec' : wval m x u + wval m x (assignedV m q rho x r) = wval m x r := by
        rw [← hAu]; exact hdec
      have hdpos := zero_partner_impossible h hu hrRest hA hsub hdec'
      exact Finset.mem_filter.mpr ⟨hrRest, hdpos⟩
    have hinj : Set.InjOn (assignedV m q rho x) ↑(Cross m q rho x u) := by
      intro r hr s hs heq
      exact cross_injection h hr hs heq
    have hcard := Finset.card_le_card_of_injOn (assignedV m q rho x) hmaps hinj
    have hTle : T.card ≤ sigmaSum m q rho x := by
      have := card_filter_le_sum_div (Rest m q rho x) (deficit m q rho x) (a := 1) (by omega)
      simpa [T, sigmaSum] using this
    exact le_trans hcard hTle
  · rw [if_neg hA]
    have hA2 : 2 ≤ Acoef m rho x u := by
      have := lev_ge_one h hu1 hum
      unfold Acoef at hA ⊢
      omega
    set a := Acoef m rho x u - 1 with haDef
    have ha : 1 ≤ a := by omega
    set T := (Rest m q rho x).filter (fun v => a ≤ deficit m q rho x v) with hT
    have hmaps : Set.MapsTo (assignedV m q rho x) ↑(Cross m q rho x u) ↑T := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hD : r ∈ Dset m q rho x := hr'.1
      have hVnot := hr'.2.2
      have hVrange := assignedV_mem_range h hD
      have hsub := ((mem_Dset).mp hD).2.1
      have hrRest : assignedV m q rho x r ∈ Rest m q rho x :=
        (mem_Rest).2 ⟨hVrange.1, hVrange.2, hVnot⟩
      have hdec := assigned_decomp h hD
      have hAu : assignedU m q rho x r = u := hr'.2.1
      have hdec' : wval m x u + wval m x (assignedV m q rho x r) = wval m x r := by
        rw [← hAu]; exact hdec
      have hlow := cross_partner_ge_A_sub_one h hu hrRest hsub hdec'
      exact Finset.mem_filter.mpr ⟨hrRest, by simpa [haDef] using hlow⟩
    have hinj : Set.InjOn (assignedV m q rho x) ↑(Cross m q rho x u) := by
      intro r hr s hs heq
      exact cross_injection h hr hs heq
    have hcard := Finset.card_le_card_of_injOn (assignedV m q rho x) hmaps hinj
    have hTle : T.card ≤ sigmaSum m q rho x / a := by
      have := card_filter_le_sum_div (Rest m q rho x) (deficit m q rho x) ha
      simpa [T, sigmaSum, haDef] using this
    exact le_trans hcard hTle

/-- **Partner bound** (Lemma 3.2.2): the number of decomposable Apéry
residues is bounded by the large-deficit pairs plus the cross pairs. -/
theorem partner_bound (h : Admissible m q rho x) :
    (Dset m q rho x).card ≤ partnerBound m q rho x := by
  classical
  set L := Lset m q rho x with hL
  set D := Dset m q rho x with hD
  set LL := LLset m q rho x with hLL
  have hsubset := Dset_subset_LL_union_biUnion (m := m) (q := q) (rho := rho) (x := x) h
  have h1 : D.card ≤ (LL ∪ L.biUnion (Cross m q rho x)).card :=
    Finset.card_le_card hsubset
  have h2 : (LL ∪ L.biUnion (Cross m q rho x)).card ≤
      LL.card + (L.biUnion (Cross m q rho x)).card :=
    Finset.card_union_le _ _
  have h3 : (L.biUnion (Cross m q rho x)).card ≤
      ∑ u ∈ L, (Cross m q rho x u).card := Finset.card_biUnion_le
  have h4 : LL.card ≤ Nat.choose (L.card + 1) 2 := LL_card_le_choose m q rho x
  have h5 : ∑ u ∈ L, (Cross m q rho x u).card ≤
      ∑ u ∈ L, (if Acoef m rho x u = 1 then sigmaSum m q rho x
        else sigmaSum m q rho x / (Acoef m rho x u - 1)) := by
    apply Finset.sum_le_sum
    intro u hu
    exact cross_card_le h hu
  have h6 : ∀ u ∈ L, Acoef m rho x u = lev m rho x u := by
    intro u hu; rfl
  have hsumEq : ∑ u ∈ L, (if Acoef m rho x u = 1 then sigmaSum m q rho x
        else sigmaSum m q rho x / (Acoef m rho x u - 1)) =
      ∑ u ∈ L, (if lev m rho x u = 1 then sigmaSum m q rho x
        else sigmaSum m q rho x / (lev m rho x u - 1)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [h6 u hu]
  have htot : D.card ≤ Nat.choose (L.card + 1) 2 +
      ∑ u ∈ L, (if lev m rho x u = 1 then sigmaSum m q rho x
        else sigmaSum m q rho x / (lev m rho x u - 1)) := by
    calc D.card ≤ LL.card + (L.biUnion (Cross m q rho x)).card := le_trans h1 h2
      _ ≤ Nat.choose (L.card + 1) 2 +
            ∑ u ∈ L, (if Acoef m rho x u = 1 then sigmaSum m q rho x
              else sigmaSum m q rho x / (Acoef m rho x u - 1)) := by
          exact Nat.add_le_add h4 (le_trans h3 h5)
      _ = Nat.choose (L.card + 1) 2 +
            ∑ u ∈ L, (if lev m rho x u = 1 then sigmaSum m q rho x
              else sigmaSum m q rho x / (lev m rho x u - 1)) := by rw [hsumEq]
  simpa [partnerBound, L, hL] using htot

end PartnerBound
