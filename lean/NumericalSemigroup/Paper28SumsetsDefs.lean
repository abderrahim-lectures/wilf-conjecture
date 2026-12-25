import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate

/-!
# Residue level functions and the carry calculus (Paper 28, §8)

This file sets up the definitions used in the formalisation of
`thm:carrykunz`, `thm:decomposablelevel`, `cor:kneserlevel`,
`prop:subgroupbound` and `prop:sumsetrefute`:

* `wRes S i`: the Apéry element `w_i` of `S` with respect to `m = S.mult`,
  indexed by residues `i` (reduced modulo `m`);
* `eps S i = 1` iff `i + rho ≥ m`, and `ell S i = ⌊(w_i + rho)/m⌋`;
* `A S j = {w_i - j m : ell i = j}` (exact shifted level sets);
* `Lcum S r = {i : ell i ≤ r}` (cumulative residue level sets);
* the carry correction `kappaRes S a b`, the integer carry
  `kappaXY S x y = ⌊(x+y+rho)/m⌋` and the carried sum `carrySum S x y`;
* `resOf S z = z mod m` (as a natural number in `[0,m)`);
* the additive-combinatorial extremal function `mu m a b`.

All statements are about an arbitrary numerical semigroup `S : NS`, using only
the basic API in `NumericalSemigroup.Basic` and the Apéry-table interface in
`NumericalSemigroup.AperyCertificate`.
-/

namespace NumericalSemigroup
namespace Sumsets

variable {S : NS}

/-! ## The Apéry value `w_i`, the indicator `ε_i` and the level `ℓ_i` -/

/-- `wRes S i` is the least element of `S` in the residue class `i mod m`. -/
noncomputable def wRes (S : NS) (i : ℕ) : ℕ :=
  S.aperyRep ⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩

lemma wRes_eq_aperyRep (S : NS) {i : ℕ} (hi : i < S.mult) :
    wRes S i = S.aperyRep ⟨i, hi⟩ := by
  unfold wRes
  have hfin : (⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩ : Fin S.mult) = ⟨i, hi⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hi)
  rw [hfin]

lemma wRes_mem (S : NS) (i : ℕ) : wRes S i ∈ S :=
  (S.aperyRep_spec ⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩).1

lemma wRes_mod (S : NS) (i : ℕ) : wRes S i % S.mult = i % S.mult :=
  (S.aperyRep_spec ⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩).2

lemma wRes_apery (S : NS) (i : ℕ) : wRes S i ∈ S.apery := by
  apply (S.mem_apery).2
  exact S.aperyRep_apery ⟨i % S.mult, Nat.mod_lt i S.mult_pos⟩

/-- Every `w_i` is bounded by the maximal Apéry element `F + m`. -/
lemma wRes_le_frob_add_mult (S : NS) (i : ℕ) : wRes S i ≤ S.frob + S.mult :=
  S.apery_le_frob_add_mult (wRes_apery S i)

/-- Decomposition `w_i = (i mod m) + k m`. -/
lemma wRes_eq_mod_add_mul_div (S : NS) (i : ℕ) :
    wRes S i = i % S.mult + (wRes S i / S.mult) * S.mult := by
  have h := wRes_mod S i
  calc wRes S i = S.mult * (wRes S i / S.mult) + wRes S i % S.mult :=
        (Nat.div_add_mod (wRes S i) S.mult).symm
    _ = S.mult * (wRes S i / S.mult) + i % S.mult := by rw [h]
    _ = i % S.mult + (wRes S i / S.mult) * S.mult := by ring

/-- The indicator `ε_i = 1_{i + ρ ≥ m}` (the input `i` is reduced modulo `m`). -/
noncomputable def eps (S : NS) (i : ℕ) : ℕ :=
  if S.mult ≤ i % S.mult + S.rho then 1 else 0

lemma eps_le_one (S : NS) (i : ℕ) : eps S i ≤ 1 := by
  unfold eps
  split_ifs <;> omega

lemma eps_eq_zero_iff (S : NS) (i : ℕ) :
    eps S i = 0 ↔ i % S.mult + S.rho < S.mult := by
  unfold eps
  by_cases h : S.mult ≤ i % S.mult + S.rho
  · rw [if_pos h]
    constructor
    · intro hh; omega
    · intro hh; omega
  · rw [if_neg h]
    constructor <;> intro _ <;> omega

lemma eps_eq_one_iff (S : NS) (i : ℕ) :
    eps S i = 1 ↔ S.mult ≤ i % S.mult + S.rho := by
  unfold eps
  by_cases h : S.mult ≤ i % S.mult + S.rho
  · rw [if_pos h]
    constructor <;> intro _ <;> omega
  · rw [if_neg h]
    constructor
    · intro hh; omega
    · intro hh; omega

lemma eps_eq_zero_iff_of_lt (S : NS) {i : ℕ} (hi : i < S.mult) :
    eps S i = 0 ↔ i + S.rho < S.mult := by
  rw [eps_eq_zero_iff, Nat.mod_eq_of_lt hi]

lemma eps_eq_one_iff_of_lt (S : NS) {i : ℕ} (hi : i < S.mult) :
    eps S i = 1 ↔ S.mult ≤ i + S.rho := by
  rw [eps_eq_one_iff, Nat.mod_eq_of_lt hi]

/-- The level `ℓ_i = ⌊(w_i + ρ)/m⌋`. -/
noncomputable def ell (S : NS) (i : ℕ) : ℕ :=
  (wRes S i + S.rho) / S.mult

/-- `w_i + ρ = m ℓ_i + ((i mod m) + ρ) mod m`. -/
lemma wRes_add_rho_eq (S : NS) (i : ℕ) :
    wRes S i + S.rho = S.mult * ell S i + (i % S.mult + S.rho) % S.mult := by
  have hρ : S.rho % S.mult = S.rho := Nat.mod_eq_of_lt S.rho_lt_mult
  have hmod : (wRes S i + S.rho) % S.mult = (i % S.mult + S.rho) % S.mult := by
    calc (wRes S i + S.rho) % S.mult
        = (wRes S i % S.mult + S.rho % S.mult) % S.mult := Nat.add_mod _ _ _
      _ = (i % S.mult + S.rho) % S.mult := by rw [wRes_mod S i, hρ]
  calc wRes S i + S.rho
      = S.mult * ((wRes S i + S.rho) / S.mult) +
          (wRes S i + S.rho) % S.mult :=
        (Nat.div_add_mod (wRes S i + S.rho) S.mult).symm
    _ = S.mult * ell S i + (i % S.mult + S.rho) % S.mult := by
        rw [hmod]; rfl

/-- The basic integer identity `w_i + m ε_i = (i mod m) + m ℓ_i`. -/
lemma wRes_add_eps (S : NS) (i : ℕ) :
    wRes S i + S.mult * eps S i = i % S.mult + S.mult * ell S i := by
  set r := i % S.mult with hr
  set rem := (r + S.rho) % S.mult with hrem
  have h1 : wRes S i + S.rho = S.mult * ell S i + rem := wRes_add_rho_eq S i
  have hsplit : r + S.rho = rem + S.mult * eps S i := by
    rw [hrem]
    unfold eps
    by_cases hge : S.mult ≤ r + S.rho
    · rw [if_pos hge]
      have hrle : r ≤ S.mult - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt i S.mult_pos)
      have hρ : S.rho ≤ S.mult - 1 := Nat.le_sub_one_of_lt S.rho_lt_mult
      have hm := S.mult_pos
      have hlt : r + S.rho - S.mult < S.mult := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt, Nat.mul_one]
      omega
    · rw [if_neg hge, Nat.mul_zero, add_zero,
        Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)]
  have h4 : (wRes S i + S.mult * eps S i) + S.rho =
      (r + S.mult * ell S i) + S.rho := by
    calc (wRes S i + S.mult * eps S i) + S.rho
        = (wRes S i + S.rho) + S.mult * eps S i := by ac_rfl
      _ = (S.mult * ell S i + rem) + S.mult * eps S i := by rw [h1]
      _ = rem + S.mult * eps S i + S.mult * ell S i := by ac_rfl
      _ = (r + S.rho) + S.mult * ell S i := by rw [← hsplit]
      _ = (r + S.mult * ell S i) + S.rho := by ac_rfl
  exact Nat.add_right_cancel h4

/-- Integer form: `w_i = (i mod m) + m (ℓ_i - ε_i)`. -/
lemma wRes_int_eq (S : NS) (i : ℕ) :
    (wRes S i : ℤ) =
      ((i % S.mult : ℕ) : ℤ) + (S.mult : ℤ) * ((ell S i : ℤ) - (eps S i : ℤ)) := by
  have h := wRes_add_eps S i
  have hZ : (wRes S i : ℤ) + (S.mult : ℤ) * (eps S i : ℤ) =
      ((i % S.mult : ℕ) : ℤ) + (S.mult : ℤ) * (ell S i : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    push_cast at this
    exact this
  linarith

lemma wRes_int_eq_of_lt (S : NS) {i : ℕ} (hi : i < S.mult) :
    (wRes S i : ℤ) =
      (i : ℤ) + (S.mult : ℤ) * ((ell S i : ℤ) - (eps S i : ℤ)) := by
  rw [wRes_int_eq, Nat.mod_eq_of_lt hi]

/-- Levels are at most the depth `q`. -/
lemma ell_le_q (S : NS) (i : ℕ) : ell S i ≤ S.q := by
  have hw : wRes S i ≤ S.frob + S.mult := wRes_le_frob_add_mult S i
  have hqf : S.frob + S.mult + S.rho = S.q * S.mult + (S.mult - 1) := by
    have hc := S.conductor_eq_q_mul_sub_rho
    have hf : S.conductor = S.frob + 1 := rfl
    have hm := S.mult_pos
    omega
  have hm := S.mult_pos
  have hlt : wRes S i + S.rho < (S.q + 1) * S.mult := by
    have h1 : (S.q + 1) * S.mult = S.q * S.mult + S.mult := by ring
    omega
  have hlt' : (wRes S i + S.rho) / S.mult < S.q + 1 :=
    (Nat.div_lt_iff_lt_mul S.mult_pos).2 hlt
  unfold ell
  omega

/-- The residue `r* = m - 1 - ρ` of the maximal Apéry element. -/
noncomputable def rstar (S : NS) : ℕ := S.mult - 1 - S.rho

lemma rstar_lt_mult (S : NS) : rstar S < S.mult := by
  unfold rstar
  have h := S.rho_lt_mult
  have hm := S.mult_pos
  omega

lemma rstar_add_rho (S : NS) : rstar S + S.rho = S.mult - 1 := by
  unfold rstar
  have h := S.rho_lt_mult
  have hm := S.mult_pos
  omega

/-- `w_{r*} = F + m`, the maximal Apéry element. -/
lemma wRes_rstar (S : NS) : wRes S (rstar S) = S.frob + S.mult := by
  have hmem : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
  have heq := S.eq_aperyRep_of_mem_apery hmem
  have hdecomp : S.frob + S.mult = S.q * S.mult + rstar S := by
    have hc := S.conductor_eq_q_mul_sub_rho
    have hf : S.conductor = S.frob + 1 := rfl
    have h := S.rho_lt_mult
    unfold rstar
    omega
  have hmod : (S.frob + S.mult) % S.mult = rstar S := by
    rw [hdecomp, show S.q * S.mult + rstar S = S.mult * S.q + rstar S by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (rstar_lt_mult S)]
  have hidx : (⟨rstar S, rstar_lt_mult S⟩ : Fin S.mult) =
      ⟨(S.frob + S.mult) % S.mult, Nat.mod_lt (S.frob + S.mult) S.mult_pos⟩ :=
    Fin.ext hmod.symm
  unfold wRes
  have hfin : (⟨rstar S % S.mult, Nat.mod_lt (rstar S) S.mult_pos⟩ : Fin S.mult) =
      ⟨rstar S, rstar_lt_mult S⟩ := Fin.ext (Nat.mod_eq_of_lt (rstar_lt_mult S))
  rw [hfin, hidx]
  exact heq.symm

/-- `ℓ_{r*} = q`. -/
lemma ell_rstar (S : NS) : ell S (rstar S) = S.q := by
  have hw := wRes_rstar S
  have hsum : wRes S (rstar S) + S.rho = S.q * S.mult + (S.mult - 1) := by
    rw [hw]
    have hc := S.conductor_eq_q_mul_sub_rho
    have hf : S.conductor = S.frob + 1 := rfl
    have h := S.rho_lt_mult
    omega
  unfold ell
  rw [hsum]
  have hm := S.mult_pos
  have hcomm : S.q * S.mult + (S.mult - 1) = (S.mult - 1) + S.mult * S.q := by
    rw [Nat.mul_comm]; ac_rfl
  rw [hcomm, Nat.add_mul_div_left _ _ hm]
  have hlt : S.mult - 1 < S.mult := by omega
  rw [Nat.div_eq_of_lt hlt, Nat.zero_add]

lemma wRes_zero (S : NS) : wRes S 0 = 0 := by
  unfold wRes
  have hidx : (⟨0 % S.mult, Nat.mod_lt 0 S.mult_pos⟩ : Fin S.mult) =
      ⟨0, S.mult_pos⟩ := Fin.ext (Nat.zero_mod _)
  rw [hidx]
  have hle : S.aperyRep ⟨0, S.mult_pos⟩ ≤ 0 :=
    S.aperyRep_le ⟨0, S.mult_pos⟩ S.zero_mem (by simp)
  omega

lemma ell_zero (S : NS) : ell S 0 = 0 := by
  unfold ell
  rw [wRes_zero S, Nat.zero_add]
  exact Nat.div_eq_of_lt S.rho_lt_mult

lemma ell_zero_iff (S : NS) (i : ℕ) (hi : i < S.mult) :
    ell S i = 0 ↔ i = 0 := by
  constructor
  · intro h
    have h1 := wRes_add_eps S i
    rw [h, Nat.mul_zero, add_zero, Nat.mod_eq_of_lt hi] at h1
    have hwm := wRes_mod S i
    rw [Nat.mod_eq_of_lt hi] at hwm
    have hle_add : wRes S i ≤ wRes S i + S.mult * eps S i := Nat.le_add_right _ _
    have hw_le : wRes S i ≤ i := by omega
    have hw_lt : wRes S i < S.mult := lt_of_le_of_lt hw_le hi
    rw [Nat.mod_eq_of_lt hw_lt] at hwm
    have hw_eq : wRes S i = i := hwm
    by_contra hne
    have hpos : 0 < i := Nat.pos_of_ne_zero hne
    have hm : S.mult ≤ i := by
      rw [← hw_eq]
      exact S.mult_le (wRes_mem S i) (by omega)
    omega
  · rintro rfl
    exact ell_zero S

/-! ## Shifted exact level sets `A_j` -/

/-- The shifted exact level set `A_j = {w_i - j m : ℓ_i = j} ⊂ [-ρ, m-ρ)`. -/
noncomputable def A (S : NS) (j : ℕ) : Finset ℤ :=
  ((Finset.range S.mult).filter (fun i => ell S i = j)).image
    (fun i => (wRes S i : ℤ) - (j : ℤ) * (S.mult : ℤ))

lemma mem_A_iff (S : NS) (j : ℕ) (z : ℤ) :
    z ∈ A S j ↔ ∃ i < S.mult, ell S i = j ∧ z = (wRes S i : ℤ) - (j : ℤ) * S.mult := by
  unfold A
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiran, hlev⟩
    exact ⟨i, Finset.mem_range.mp hiran, hlev, rfl⟩
  · rintro ⟨i, hi, hlev, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi, hlev⟩, rfl⟩

/-- Every element of `A_j` is of the canonical form `i - m ε_i` with `i < m`. -/
lemma mem_A_iff_form (S : NS) (j : ℕ) (z : ℤ) :
    z ∈ A S j ↔
      ∃ i < S.mult, ell S i = j ∧ z = (i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ) := by
  rw [mem_A_iff]
  constructor
  · rintro ⟨i, hi, hlev, rfl⟩
    refine ⟨i, hi, hlev, ?_⟩
    have hint := wRes_int_eq S i
    have hmod_nat : i % S.mult = i := Nat.mod_eq_of_lt hi
    have hmod : ((i % S.mult : ℕ) : ℤ) = (i : ℤ) := by rw [hmod_nat]
    rw [hmod] at hint
    rw [hint, hlev]
    ring
  · rintro ⟨i, hi, hlev, rfl⟩
    refine ⟨i, hi, hlev, ?_⟩
    have hint := wRes_int_eq S i
    have hmod_nat : i % S.mult = i := Nat.mod_eq_of_lt hi
    have hmod : ((i % S.mult : ℕ) : ℤ) = (i : ℤ) := by rw [hmod_nat]
    rw [hmod] at hint
    rw [hint, hlev]
    ring

lemma canonical_mem_A (S : NS) {i : ℕ} (hi : i < S.mult) :
    (i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ) ∈ A S (ell S i) := by
  rw [mem_A_iff_form]
  exact ⟨i, hi, rfl, rfl⟩

lemma wRes_sub_level_mul (S : NS) {i : ℕ} (hi : i < S.mult) :
    (wRes S i : ℤ) - (ell S i : ℤ) * (S.mult : ℤ) =
      (i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ) := by
  rw [wRes_int_eq_of_lt S hi]
  ring

/-- `A_j` lies in the fundamental interval `[-ρ, m-ρ)`. -/
lemma mem_A_interval (S : NS) {j : ℕ} {z : ℤ} (hz : z ∈ A S j) :
    -(S.rho : ℤ) ≤ z ∧ z < (S.mult : ℤ) - (S.rho : ℤ) := by
  rw [mem_A_iff_form] at hz
  rcases hz with ⟨i, hi, hlev, rfl⟩
  have hρ : S.rho < S.mult := S.rho_lt_mult
  have heps : eps S i = 0 ∨ eps S i = 1 := by
    have := eps_le_one S i; omega
  rcases heps with h0 | h1
  · have hlt : i + S.rho < S.mult := (eps_eq_zero_iff_of_lt S hi).mp h0
    rw [h0]; norm_num; omega
  · have hge : S.mult ≤ i + S.rho := (eps_eq_one_iff_of_lt S hi).mp h1
    rw [h1]; norm_num; omega

/-- Uniqueness in the fundamental interval `[-ρ, m-ρ)`. -/
lemma eq_of_mem_interval_of_dvd (S : NS) {x y : ℤ}
    (hx1 : -(S.rho : ℤ) ≤ x) (hx2 : x < (S.mult : ℤ) - (S.rho : ℤ))
    (hy1 : -(S.rho : ℤ) ≤ y) (hy2 : y < (S.mult : ℤ) - (S.rho : ℤ))
    (hdvd : (S.mult : ℤ) ∣ x - y) : x = y := by
  rcases hdvd with ⟨k, hk⟩
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  have hk' : x - y = (S.mult : ℤ) * k := by rw [hk]
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hkle : k ≤ -1 := by omega
      nlinarith
    · have hkge : 1 ≤ k := by omega
      nlinarith
  rw [hk0] at hk'
  linarith

/-- An integer in `[-ρ, m-ρ)` congruent to `i (mod m)` is `i - m ε_i`. -/
lemma eq_form_of_interval (S : NS) {z : ℤ} {i : ℕ} (hi : i < S.mult)
    (hz1 : -(S.rho : ℤ) ≤ z) (hz2 : z < (S.mult : ℤ) - (S.rho : ℤ))
    (hdvd : (S.mult : ℤ) ∣ z - (i : ℤ)) :
    z = (i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ) := by
  have hcan_mem : (i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ) ∈ A S (ell S i) := by
    rw [mem_A_iff_form]
    exact ⟨i, hi, rfl, rfl⟩
  have hcan := mem_A_interval S hcan_mem
  have hdvd2 : (S.mult : ℤ) ∣ z - ((i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ)) := by
    rw [show z - ((i : ℤ) - (S.mult : ℤ) * (eps S i : ℤ))
        = (z - (i : ℤ)) + (S.mult : ℤ) * (eps S i : ℤ) by ring]
    exact dvd_add hdvd (dvd_mul_right _ _)
  exact eq_of_mem_interval_of_dvd S hz1 hz2 hcan.1 hcan.2 hdvd2

/-! ## Cumulative level sets, residue sumsets and the carry -/

/-- Cumulative level set `L_r = {i ∈ Z/m : ℓ_i ≤ r}` (residues represented in `[0,m)`). -/
noncomputable def Lcum (S : NS) (r : ℕ) : Finset ℕ :=
  (Finset.range S.mult).filter (fun i => ell S i ≤ r)

lemma mem_Lcum (S : NS) (r i : ℕ) :
    i ∈ Lcum S r ↔ i < S.mult ∧ ell S i ≤ r := by
  simp [Lcum, Finset.mem_filter, Finset.mem_range]

/-- Exact-level residue set `A_j^res = {i ∈ Z/m : ℓ_i = j}`. -/
noncomputable def Ares (S : NS) (j : ℕ) : Finset ℕ :=
  (Finset.range S.mult).filter (fun i => ell S i = j)

lemma mem_Ares (S : NS) (j i : ℕ) :
    i ∈ Ares S j ↔ i < S.mult ∧ ell S i = j := by
  simp [Ares, Finset.mem_filter, Finset.mem_range]

/-- Sumset in `Z/mZ`, represented on residues `0, …, m-1`. -/
def sumsetMod (m : ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  X.biUnion (fun x => Y.image (fun y => (x + y) % m))

lemma mem_sumsetMod {m : ℕ} {X Y : Finset ℕ} {z : ℕ} :
    z ∈ sumsetMod m X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, z = (x + y) % m := by
  simp [sumsetMod, Finset.mem_biUnion, Finset.mem_image, eq_comm]

/-- Carry correction `κ(a,b) = ε_{c0} + δ - ε_a - ε_b` on residues `a,b < m`. -/
noncomputable def kappaRes (S : NS) (a b : ℕ) : ℤ :=
  (eps S ((a + b) % S.mult) : ℤ) + (if S.mult ≤ a + b then 1 else 0 : ℤ)
    - (eps S a : ℤ) - (eps S b : ℤ)

/-- Integer carry `κ(x,y) = ⌊(x+y+ρ)/m⌋`. -/
noncomputable def kappaXY (S : NS) (x y : ℤ) : ℤ :=
  (x + y + (S.rho : ℤ)) / (S.mult : ℤ)

/-- Carried sum `x ⊕ y = x + y - κ(x,y) m`. -/
noncomputable def carrySum (S : NS) (x y : ℤ) : ℤ :=
  x + y - kappaXY S x y * (S.mult : ℤ)

/-- Residue of an integer, as a natural number in `[0,m)`. -/
noncomputable def resOf (S : NS) (z : ℤ) : ℕ := (z % (S.mult : ℤ)).toNat

lemma resOf_lt (S : NS) (z : ℤ) : resOf S z < S.mult := by
  unfold resOf
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  have h1 : 0 ≤ z % (S.mult : ℤ) := Int.emod_nonneg z (by omega)
  have h2 : z % (S.mult : ℤ) < (S.mult : ℤ) := Int.emod_lt_of_pos z hm
  exact (Int.toNat_lt (n := S.mult) h1).2 h2

lemma resOf_cast_mod (S : NS) (z : ℤ) :
    (resOf S z : ℤ) = z % (S.mult : ℤ) := by
  unfold resOf
  have hm : (0 : ℤ) < (S.mult : ℤ) := by exact_mod_cast S.mult_pos
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

lemma dvd_resOf (S : NS) (z : ℤ) : (S.mult : ℤ) ∣ z - (resOf S z : ℤ) := by
  rw [resOf_cast_mod]
  have h := Int.emod_add_mul_ediv z (S.mult : ℤ)
  -- z % m + m * (z / m) = z
  exact ⟨z / (S.mult : ℤ), by linarith⟩

end Sumsets
end NumericalSemigroup
