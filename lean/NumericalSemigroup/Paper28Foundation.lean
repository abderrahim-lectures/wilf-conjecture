import NumericalSemigroup.Basic

/-!
# Paper 28 reusable foundation library

This module proves elementary, reusable facts about `NumericalSemigroup.NS`
that several sections of `wilf-cross-domain-obstructions.tex` rely on but
that are not part of `NumericalSemigroup.Basic`:

* gap/conductor arithmetic and the depth parameter `q = ⌈c/m⌉`;
* the level function `n ↦ ⌊(n+ρ)/m⌋`, which characterizes Eliahou's intervals
  `I_j = [jm-ρ, (j+1)m-ρ)`;
* the partition of `L` and of the Apéry set by levels, and the singleton
  level-0 Apéry set;
* the residue-class characterization of semigroup membership via `aperyRep`;
* Kunz coordinates `x_i = w_i / m` and the Kunz inequalities;
* the recalled Eliahou identities (`d_q = ∑ α_i` for `q ≥ 2`, and
  `|L| = ∑ (q-i) α_i`) and the completion identity;
* an abstract finite divisor-closed monomial cover-degree lemma.

Everything is checked by the kernel.  Only Mathlib standard axioms are used.
-/

namespace NumericalSemigroup
namespace NS

variable (S : NS)

/-! ## A. Multiplicity, gaps and conductor -/

lemma mult_ge_two (S : NS) : 2 ≤ S.mult := by
  by_contra h
  have hm1 : S.mult = 1 := by
    have hpos := S.mult_pos
    omega
  obtain ⟨n, hn⟩ := S.exists_gap
  have hnpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    exact hn (hn0 ▸ S.zero_mem)
  have hmem : n * S.mult ∈ S := S.mul_mult_mem n
  rw [hm1, Nat.mul_one] at hmem
  exact hn hmem

lemma mult_sub_one_not_mem (S : NS) : S.mult - 1 ∉ S := by
  intro hmem
  have h2 := S.mult_ge_two
  have hpos : 0 < S.mult - 1 := by omega
  have hle : S.mult ≤ S.mult - 1 := S.mult_le hmem hpos
  omega

lemma mult_le_conductor (S : NS) : S.mult ≤ S.conductor := by
  have hgap := S.mult_sub_one_not_mem
  have hf := S.le_frob hgap
  unfold conductor
  omega

lemma mem_of_frob_lt (S : NS) {n : ℕ} (hn : S.frob < n) : n ∈ S := by
  apply S.mem_of_conductor_le
  unfold conductor
  omega

/-- `q m = c + ρ` with `0 ≤ ρ < m`, and `q` is the least integer with `q m ≥ c`. -/
lemma pred_q_mul_lt_conductor (S : NS) :
    (S.q - 1) * S.mult < S.conductor := by
  have h := S.conductor_add_mult_sub_one_eq
  have hr := Nat.mod_lt (S.conductor + S.mult - 1) S.mult_pos
  have hq := S.q_pos
  have hm := S.mult_pos
  have hqm : S.q * S.mult ≤ S.conductor + S.mult - 1 := by
    rw [← h]
    exact Nat.le_add_right _ _
  have hqm' : S.q * S.mult = (S.q - 1) * S.mult + S.mult := by
    have hqeq : S.q = (S.q - 1) + 1 := (Nat.sub_add_cancel hq).symm
    conv_lhs => rw [hqeq]
    rw [Nat.add_mul, one_mul]
  have h1 : (S.q - 1) * S.mult + S.mult ≤ S.conductor + S.mult - 1 := by
    rwa [hqm'] at hqm
  omega

lemma conductor_lt_succ_q_mul (S : NS) :
    S.conductor < (S.q + 1) * S.mult := by
  have hle : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
  have hlt : S.q * S.mult < (S.q + 1) * S.mult := by
    rw [Nat.succ_mul]
    have hm := S.mult_pos
    omega
  exact Nat.lt_of_le_of_lt hle hlt

lemma conductor_eq_mult_iff_q_eq_one (S : NS) :
    S.conductor = S.mult ↔ S.q = 1 := by
  constructor
  · intro hc
    have hprev := S.pred_q_mul_lt_conductor
    rw [hc] at hprev
    have h2 := S.mult_ge_two
    have hq := S.q_pos
    -- if q ≥ 2 then (q-1)*m ≥ m, contradicting < m
    by_contra hqne
    have hq2 : 2 ≤ S.q := by omega
    have hmul : S.mult ≤ (S.q - 1) * S.mult := by
      have hq1 : 1 ≤ S.q - 1 := by omega
      calc S.mult = 1 * S.mult := (one_mul _).symm
        _ ≤ (S.q - 1) * S.mult := Nat.mul_le_mul_right _ hq1
    omega
  · intro hq
    have hle : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
    rw [hq, one_mul] at hle
    have hge := S.mult_le_conductor
    exact Nat.le_antisymm hle hge

/-! ## B. The level function -/

/-- Eliahou level of an integer: `⌊(n+ρ)/m⌋`. -/
noncomputable def levelF (S : NS) (n : ℕ) : ℕ := (n + S.rho) / S.mult

lemma inLevel_iff_levelF_eq (S : NS) (j n : ℕ) :
    S.inLevel j n ↔ S.levelF n = j := by
  unfold inLevel levelF
  have hm := S.mult_pos
  have hlow : j * S.mult - S.rho ≤ n ↔ j * S.mult ≤ n + S.rho := by
    omega
  have hupp : n < (j + 1) * S.mult - S.rho ↔ n + S.rho < (j + 1) * S.mult := by
    omega
  rw [hlow, hupp]
  have hdiv := Nat.div_eq_iff (x := n + S.rho) (k := S.mult) (y := j) hm
  constructor
  · intro h
    rw [hdiv]
    constructor
    · exact h.1
    · have hlt := h.2
      rw [Nat.add_mul, one_mul] at hlt
      omega
  · intro h
    rw [hdiv] at h
    constructor
    · exact h.1
    · have hle := h.2
      rw [Nat.add_mul, one_mul]
      omega

lemma inLevel_levelF (S : NS) (n : ℕ) : S.inLevel (S.levelF n) n :=
  (S.inLevel_iff_levelF_eq (S.levelF n) n).2 rfl

lemma levelF_eq_of_inLevel (S : NS) {j n : ℕ} (h : S.inLevel j n) :
    S.levelF n = j :=
  (S.inLevel_iff_levelF_eq j n).1 h

lemma inLevel_unique (S : NS) {i j n : ℕ} (hi : S.inLevel i n)
    (hj : S.inLevel j n) : i = j := by
  have h1 := S.levelF_eq_of_inLevel hi
  have h2 := S.levelF_eq_of_inLevel hj
  omega

lemma inLevel_disjoint (S : NS) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (S.levelFinset i) (S.levelFinset j) := by
  rw [Finset.disjoint_left]
  intro n hi hj
  have hi' := (S.mem_levelFinset).1 hi
  have hj' := (S.mem_levelFinset).1 hj
  exact hij (S.inLevel_unique hi'.2 hj'.2)

lemma levelF_add_mul (S : NS) (x k : ℕ) :
    S.levelF (x + k * S.mult) = S.levelF x + k := by
  unfold levelF
  have hm := S.mult_pos
  have hrew : x + k * S.mult + S.rho = (x + S.rho) + S.mult * k := by
    rw [Nat.mul_comm k S.mult]
    ac_rfl
  rw [hrew, Nat.add_mul_div_left _ _ hm]

lemma levelF_mono (S : NS) {a b : ℕ} (hab : a ≤ b) :
    S.levelF a ≤ S.levelF b := by
  unfold levelF
  exact Nat.div_le_div_right (Nat.add_le_add_right hab S.rho)

lemma mem_L_iff_levelF_lt_q (S : NS) {n : ℕ} :
    n ∈ S.L ↔ n ∈ S ∧ S.levelF n < S.q := by
  rw [S.mem_L]
  have hm := S.mult_pos
  have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
  have hsum : S.q * S.mult = S.conductor + S.rho := S.conductor_add_rho.symm
  have hdivlt : S.levelF n < S.q ↔ n + S.rho < S.q * S.mult := by
    unfold levelF
    rw [Nat.div_lt_iff_lt_mul hm]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rw [hdivlt]
    rw [hc] at h
    omega
  · intro h
    refine ⟨h.1, ?_⟩
    rw [hc]
    rw [hdivlt] at h
    omega

lemma levelF_zero_eq_zero (S : NS) : S.levelF 0 = 0 := by
  unfold levelF
  have h : S.rho < S.mult := S.rho_lt_mult
  rw [Nat.zero_add, Nat.div_eq_of_lt h]

lemma mem_levelFinset_zero_iff (S : NS) {n : ℕ} :
    n ∈ S.levelFinset 0 ↔ n = 0 := by
  rw [S.mem_levelFinset]
  constructor
  · intro h
    have hlev : S.levelF n = 0 := (S.inLevel_iff_levelF_eq 0 n).1 h.2
    have hN := (Nat.div_eq_iff (x := n + S.rho) (k := S.mult) (y := 0)
      S.mult_pos).1 hlev
    have hup : n + S.rho < S.mult := by
      have hle := hN.2
      have hm := S.mult_pos
      omega
    have hnlt : n < S.mult := by have hr : 0 ≤ S.rho := Nat.zero_le _; omega
    exact S.eq_zero_of_mem_lt_mult h.1 hnlt
  · intro hn
    subst hn
    refine ⟨S.zero_mem, ?_⟩
    rw [S.inLevel_iff_levelF_eq, S.levelF_zero_eq_zero]

lemma mem_Xlevel_zero_iff (S : NS) {x : ℕ} :
    x ∈ S.Xlevel 0 ↔ x = 0 := by
  rw [S.mem_Xlevel]
  constructor
  · intro h
    have hxS : x ∈ S := ((S.mem_apery).1 h.1).1
    have hlev : S.levelF x = 0 := (S.inLevel_iff_levelF_eq 0 x).1 h.2
    have hup : x + S.rho < S.mult := by
      have hdivlt : (x + S.rho) / S.mult < 1 := by
        unfold levelF at hlev
        rw [hlev]
        exact Nat.zero_lt_one
      rw [Nat.div_lt_iff_lt_mul S.mult_pos] at hdivlt
      simpa using hdivlt
    have hxlt : x < S.mult := by omega
    exact S.eq_zero_of_mem_lt_mult hxS hxlt
  · intro hx
    subst hx
    refine ⟨(S.mem_apery).2 S.isApery_zero, ?_⟩
    rw [S.inLevel_iff_levelF_eq, S.levelF_zero_eq_zero]

lemma apery_levelF_le_q (S : NS) {x : ℕ} (hx : x ∈ S.apery) :
    S.levelF x ≤ S.q := by
  have hle : x ≤ S.frob + S.mult := S.apery_le_frob_add_mult hx
  have hsum : S.conductor + S.rho = S.q * S.mult := S.conductor_add_rho
  have hc : S.conductor = S.frob + 1 := rfl
  have hlt : x + S.rho < (S.q + 1) * S.mult := by
    rw [Nat.succ_mul]
    omega
  unfold levelF
  have hlt' : (x + S.rho) / S.mult < S.q + 1 := by
    rw [Nat.div_lt_iff_lt_mul S.mult_pos]
    exact hlt
  omega

lemma Xlevel_disjoint (S : NS) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (S.Xlevel i) (S.Xlevel j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  have hi' := ((S.mem_Xlevel).1 hi).2
  have hj' := ((S.mem_Xlevel).1 hj).2
  exact hij (S.inLevel_unique hi' hj')

lemma apery_eq_biUnion_Xlevel (S : NS) :
    S.apery = (Finset.range (S.q + 1)).biUnion S.Xlevel := by
  ext x
  constructor
  · intro hx
    have hxb := S.apery_levelF_le_q hx
    refine Finset.mem_biUnion.mpr ⟨S.levelF x, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hxb)
    · exact (S.mem_Xlevel).2 ⟨hx, S.inLevel_levelF x⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    exact ((S.mem_Xlevel).1 hxj).1

lemma apery_card_eq_sum_Xlevel (S : NS) :
    S.apery.card = ∑ j ∈ Finset.range (S.q + 1), (S.Xlevel j).card := by
  classical
  rw [S.apery_eq_biUnion_Xlevel]
  rw [Finset.card_biUnion]
  intro i hi j hj hij
  exact S.Xlevel_disjoint hij

/-! ## C. Apéry representatives and Kunz coordinates -/

lemma aperyRep_le_iff_mem (S : NS) (r : Fin S.mult) {n : ℕ}
    (hmod : n % S.mult = r.1) :
    n ∈ S ↔ S.aperyRep r ≤ n := by
  constructor
  · intro hn
    exact S.aperyRep_le r hn hmod
  · intro hle
    have hmod_eq : n % S.mult = (S.aperyRep r) % S.mult := by
      rw [hmod, S.aperyRep_mod r]
    have hdvd : S.mult ∣ n - S.aperyRep r :=
      (Nat.modEq_iff_dvd' hle).1
        (show S.aperyRep r ≡ n [MOD S.mult] from hmod_eq.symm)
    rcases hdvd with ⟨k, hk⟩
    have hsub : n = S.aperyRep r + (n - S.aperyRep r) := by
      rw [Nat.add_sub_cancel' hle]
    have hmemdiff : n - S.aperyRep r ∈ S := by
      rw [hk, Nat.mul_comm]
      exact S.mul_mult_mem k
    rw [hsub]
    exact S.add_mem (S.aperyRep_spec r).1 hmemdiff

lemma mem_iff_aperyRep_le (S : NS) {n : ℕ} :
    n ∈ S ↔ S.aperyRep ⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩ ≤ n := by
  have hmod : n % S.mult = (⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩ : Fin S.mult).1 := rfl
  exact S.aperyRep_le_iff_mem ⟨n % S.mult, Nat.mod_lt n S.mult_pos⟩ hmod

lemma mem_apery_iff_exists_aperyRep (S : NS) {x : ℕ} :
    x ∈ S.apery ↔ ∃ r : Fin S.mult, x = S.aperyRep r := by
  constructor
  · intro hx
    let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
    refine ⟨r, ?_⟩
    exact S.eq_aperyRep_of_mem_apery hx
  · intro h
    rcases h with ⟨r, rfl⟩
    exact (S.mem_apery).2 (S.aperyRep_apery r)

lemma aperyRep_zero (S : NS) :
    S.aperyRep ⟨0, S.mult_pos⟩ = 0 := by
  have h : S.aperyRep ⟨0, S.mult_pos⟩ ≤ 0 :=
    S.aperyRep_le ⟨0, S.mult_pos⟩ S.zero_mem (by simp)
  exact Nat.eq_zero_of_le_zero h

lemma aperyRep_ge_residue (S : NS) (r : Fin S.mult) :
    r.1 ≤ S.aperyRep r := by
  have h := Nat.mod_add_div (S.aperyRep r) S.mult
  rw [S.aperyRep_mod r] at h
  -- h : r.1 + S.mult * (S.aperyRep r / S.mult) = S.aperyRep r
  rw [← h]
  exact Nat.le_add_right _ _

lemma aperyRep_eq_residue_add_mul (S : NS) (r : Fin S.mult) :
    S.aperyRep r = r.1 + S.mult * (S.aperyRep r / S.mult) := by
  have h := Nat.mod_add_div (S.aperyRep r) S.mult
  rw [S.aperyRep_mod r] at h
  exact h.symm

/-- Kunz coordinate `x_i = (w_i - i)/m = w_i / m`, indexed by residues `Fin m`. -/
noncomputable def kunzCoord (S : NS) (r : Fin S.mult) : ℕ :=
  S.aperyRep r / S.mult

lemma aperyRep_eq_residue_add_mul_kunz (S : NS) (r : Fin S.mult) :
    S.aperyRep r = r.1 + S.mult * S.kunzCoord r := by
  unfold kunzCoord
  exact S.aperyRep_eq_residue_add_mul r

lemma kunzCoord_zero (S : NS) : S.kunzCoord ⟨0, S.mult_pos⟩ = 0 := by
  unfold kunzCoord
  rw [S.aperyRep_zero, Nat.zero_div]

lemma kunzCoord_pos_of_pos_residue (S : NS) (r : Fin S.mult) (hr : 0 < r.1) :
    0 < S.kunzCoord r := by
  by_contra hk
  have hk0 : S.kunzCoord r = 0 := by omega
  have hrep := S.aperyRep_eq_residue_add_mul_kunz r
  rw [hk0, Nat.mul_zero, Nat.add_zero] at hrep
  have hmem := (S.aperyRep_spec r).1
  rw [hrep] at hmem
  have hle : S.mult ≤ r.1 := S.mult_le hmem hr
  exact (Nat.not_lt_of_ge hle) r.2

lemma kunzCoord_eq_zero_iff (S : NS) (r : Fin S.mult) :
    S.kunzCoord r = 0 ↔ r.1 = 0 := by
  constructor
  · intro hk
    by_contra hne
    have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hne
    exact (Nat.ne_of_gt (S.kunzCoord_pos_of_pos_residue r hrpos)) hk
  · intro hr0
    have hr : r = ⟨0, S.mult_pos⟩ := Fin.ext hr0
    rw [hr, S.kunzCoord_zero]

/-- Kunz inequality in the non-wrapping case `i + j < m`. -/
lemma kunz_ineq_add_lt (S : NS) {a b : ℕ} (ha : a < S.mult)
    (hb : b < S.mult) (hab : a + b < S.mult) :
    S.kunzCoord ⟨a + b, hab⟩ ≤
      S.kunzCoord ⟨a, ha⟩ + S.kunzCoord ⟨b, hb⟩ := by
  let ra : Fin S.mult := ⟨a, ha⟩
  let rb : Fin S.mult := ⟨b, hb⟩
  let rk : Fin S.mult := ⟨a + b, hab⟩
  have hsum_mem : S.aperyRep ra + S.aperyRep rb ∈ S :=
    S.add_mem (S.aperyRep_spec ra).1 (S.aperyRep_spec rb).1
  have hmod : (S.aperyRep ra + S.aperyRep rb) % S.mult = a + b := by
    rw [Nat.add_mod, S.aperyRep_mod ra, S.aperyRep_mod rb]
    rw [Nat.mod_eq_of_lt hab]
  have hle : S.aperyRep rk ≤ S.aperyRep ra + S.aperyRep rb :=
    S.aperyRep_le rk hsum_mem hmod
  have hka := S.aperyRep_eq_residue_add_mul_kunz ra
  have hkb := S.aperyRep_eq_residue_add_mul_kunz rb
  have hkk := S.aperyRep_eq_residue_add_mul_kunz rk
  change S.aperyRep rk ≤ S.aperyRep ra + S.aperyRep rb at hle
  rw [hkk, hka, hkb] at hle
  have hsum : a + S.mult * S.kunzCoord ra + (b + S.mult * S.kunzCoord rb) =
      a + b + S.mult * (S.kunzCoord ra + S.kunzCoord rb) := by
    rw [Nat.mul_add]
    ring
  rw [hsum] at hle
  have hcancel : S.mult * S.kunzCoord rk ≤
      S.mult * (S.kunzCoord ra + S.kunzCoord rb) :=
    (Nat.add_le_add_iff_left).1 hle
  exact Nat.le_of_mul_le_mul_left hcancel S.mult_pos

/-- Kunz inequality in the wrapping case `m < i + j`. -/
lemma kunz_ineq_add_gt (S : NS) {a b : ℕ} (ha : a < S.mult)
    (hb : b < S.mult) (hm : S.mult < a + b) :
    let k := a + b - S.mult
    let hk : k < S.mult := by
      have hlt : a + b < 2 * S.mult := by omega
      omega
    S.kunzCoord ⟨k, hk⟩ ≤
      S.kunzCoord ⟨a, ha⟩ + S.kunzCoord ⟨b, hb⟩ + 1 := by
  intro k hk
  let ra : Fin S.mult := ⟨a, ha⟩
  let rb : Fin S.mult := ⟨b, hb⟩
  let rk : Fin S.mult := ⟨k, hk⟩
  have hsum_mem : S.aperyRep ra + S.aperyRep rb ∈ S :=
    S.add_mem (S.aperyRep_spec ra).1 (S.aperyRep_spec rb).1
  have hmod : (S.aperyRep ra + S.aperyRep rb) % S.mult = k := by
    rw [Nat.add_mod, S.aperyRep_mod ra, S.aperyRep_mod rb]
    have hab_ge : S.mult ≤ a + b := Nat.le_of_lt hm
    rw [Nat.mod_eq_sub_mod hab_ge, Nat.mod_eq_of_lt hk]
  have hle : S.aperyRep rk ≤ S.aperyRep ra + S.aperyRep rb :=
    S.aperyRep_le rk hsum_mem hmod
  have hka := S.aperyRep_eq_residue_add_mul_kunz ra
  have hkb := S.aperyRep_eq_residue_add_mul_kunz rb
  have hkk := S.aperyRep_eq_residue_add_mul_kunz rk
  rw [hkk, hka, hkb] at hle
  have hab_eq : a + b = k + S.mult := by
    have := Nat.sub_add_cancel (Nat.le_of_lt hm)
    omega
  have hsum : a + S.mult * S.kunzCoord ra + (b + S.mult * S.kunzCoord rb) =
      k + S.mult * (S.kunzCoord ra + S.kunzCoord rb + 1) := by
    calc
      a + S.mult * S.kunzCoord ra + (b + S.mult * S.kunzCoord rb)
          = a + b + (S.mult * S.kunzCoord ra + S.mult * S.kunzCoord rb) := by omega
      _ = k + S.mult + (S.mult * S.kunzCoord ra + S.mult * S.kunzCoord rb) := by
            rw [hab_eq]
      _ = k + (S.mult * S.kunzCoord ra + S.mult * S.kunzCoord rb + S.mult) := by omega
      _ = k + S.mult * (S.kunzCoord ra + S.kunzCoord rb + 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [hsum] at hle
  have hcancel : S.mult * S.kunzCoord rk ≤
      S.mult * (S.kunzCoord ra + S.kunzCoord rb + 1) :=
    (Nat.add_le_add_iff_left).1 hle
  exact Nat.le_of_mul_le_mul_left hcancel S.mult_pos

/-! ## D. Level partitions and Eliahou's recalled identities -/

lemma mem_L_iff_exists_levelFinset (S : NS) {n : ℕ} :
    n ∈ S.L ↔ ∃ j < S.q, n ∈ S.levelFinset j := by
  constructor
  · intro hn
    have h := (S.mem_L_iff_levelF_lt_q).1 hn
    refine ⟨S.levelF n, h.2, ?_⟩
    exact (S.mem_levelFinset).2 ⟨h.1, S.inLevel_levelF n⟩
  · intro h
    rcases h with ⟨j, hj, hmem⟩
    have hm := (S.mem_levelFinset).1 hmem
    have hlev : S.levelF n = j := (S.inLevel_iff_levelF_eq j n).1 hm.2
    exact (S.mem_L_iff_levelF_lt_q).2 ⟨hm.1, by omega⟩

lemma L_eq_biUnion_range_levelFinset (S : NS) :
    S.L = (Finset.range S.q).biUnion S.levelFinset := by
  ext n
  rw [Finset.mem_biUnion, S.mem_L_iff_exists_levelFinset]
  constructor
  · intro h
    rcases h with ⟨j, hj, hmem⟩
    exact ⟨j, Finset.mem_range.mpr hj, hmem⟩
  · intro h
    rcases h with ⟨j, hj, hmem⟩
    exact ⟨j, Finset.mem_range.mp hj, hmem⟩

lemma L_card_eq_sum_levelFinset (S : NS) :
    S.L.card = ∑ j ∈ Finset.range S.q, (S.levelFinset j).card := by
  classical
  rw [S.L_eq_biUnion_range_levelFinset, Finset.card_biUnion]
  intro i hi j hj hij
  exact S.inLevel_disjoint hij

lemma alpha_eq_card_Xlevel (S : NS) {i : ℕ} (hi : i < S.q) :
    S.alpha i = (S.Xlevel i).card := by
  unfold alpha
  rw [if_pos hi]

/-- Uniqueness of the Apéry element in a residue class. -/
lemma apery_eq_of_modEq (S : NS) {x y : ℕ} (hx : x ∈ S.apery)
    (hy : y ∈ S.apery) (hmod : x % S.mult = y % S.mult) : x = y := by
  have hxeq := S.eq_aperyRep_of_mem_apery hx
  have hyeq := S.eq_aperyRep_of_mem_apery hy
  let rx : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
  let ry : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
  have hr : rx = ry := Fin.ext hmod
  have hx' : x = S.aperyRep rx := hxeq
  have hy' : y = S.aperyRep ry := hyeq
  rw [hx', hy', hr]

lemma levelFinset_eq_biUnion_Xlevel_shift (S : NS) {j : ℕ} (hj : j < S.q) :
    S.levelFinset j =
      (Finset.range (j + 1)).biUnion
        (fun i => (S.Xlevel i).image (fun w => w + (j - i) * S.mult)) := by
  classical
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_levelFinset).1 hx
    let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
    let w : ℕ := S.aperyRep r
    have hwS : w ∈ S := (S.aperyRep_spec r).1
    have hwAp : w ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
    have hwle : w ≤ x := S.aperyRep_le r hx'.1 rfl
    have hwmod : w % S.mult = x % S.mult := by
      rw [S.aperyRep_mod r]
    have hdvd : S.mult ∣ x - w :=
      (Nat.modEq_iff_dvd' hwle).1
        (show w ≡ x [MOD S.mult] from hwmod)
    rcases hdvd with ⟨k, hk⟩
    have hxw : x = w + (x - w) := (Nat.add_sub_cancel' hwle).symm
    have hxwk : x = w + k * S.mult := by
      rw [hxw, hk, Nat.mul_comm S.mult k]
    have hlevx : S.levelF x = j := (S.inLevel_iff_levelF_eq j x).1 hx'.2
    let i := S.levelF w
    have hilev : w ∈ S.Xlevel i :=
      (S.mem_Xlevel).2 ⟨hwAp, S.inLevel_levelF w⟩
    have hi_le_j : i ≤ j := by
      have hmono : S.levelF w ≤ S.levelF x := S.levelF_mono hwle
      omega
    have hxlev : S.levelF x = i + k := by
      rw [hxwk, S.levelF_add_mul]
    have hk_eq : k = j - i := by omega
    have hxform : x = w + (j - i) * S.mult := by
      rw [hxwk, hk_eq]
    refine Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le_j)
    · exact Finset.mem_image.mpr ⟨w, hilev, hxform.symm⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    rcases Finset.mem_image.mp hxi with ⟨w, hwX, rfl⟩
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hw := (S.mem_Xlevel).1 hwX
    have hwlev : S.levelF w = i := (S.inLevel_iff_levelF_eq i w).1 hw.2
    have hwS : w ∈ S := ((S.mem_apery).1 hw.1).1
    have hxS : w + (j - i) * S.mult ∈ S :=
      S.add_mem hwS (S.mul_mult_mem (j - i))
    have hxlev : S.levelF (w + (j - i) * S.mult) = j := by
      rw [S.levelF_add_mul, hwlev]
      omega
    exact (S.mem_levelFinset).2 ⟨hxS, (S.inLevel_iff_levelF_eq j _).2 hxlev⟩

lemma disjoint_Xlevel_shift_images (S : NS) {j i i' : ℕ}
    (hi : i ∈ Finset.range (j + 1)) (hi' : i' ∈ Finset.range (j + 1))
    (hne : i ≠ i') :
    Disjoint ((S.Xlevel i).image (fun w => w + (j - i) * S.mult))
      ((S.Xlevel i').image (fun w => w + (j - i') * S.mult)) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy hy'
  rcases Finset.mem_image.mp hy with ⟨w, hwX, rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨w', hw'X, heq⟩
  have hwAp : w ∈ S.apery := ((S.mem_Xlevel).1 hwX).1
  have hw'Ap : w' ∈ S.apery := ((S.mem_Xlevel).1 hw'X).1
  have hmod1 : (w + (j - i) * S.mult) % S.mult = w % S.mult := by
    rw [Nat.add_mul_mod_self_right]
  have hmod2 : (w' + (j - i') * S.mult) % S.mult = w' % S.mult := by
    rw [Nat.add_mul_mod_self_right]
  have hmod : w % S.mult = w' % S.mult := by
    rw [← hmod1, ← hmod2, heq]
  have hw_eq : w = w' := S.apery_eq_of_modEq hwAp hw'Ap hmod
  subst hw_eq
  have hlev := congrArg S.levelF heq
  have h1 := (S.inLevel_iff_levelF_eq i w).1 ((S.mem_Xlevel).1 hwX).2
  have h2 := (S.inLevel_iff_levelF_eq i' w).1 ((S.mem_Xlevel).1 hw'X).2
  -- use level shifts directly
  rw [S.levelF_add_mul] at hlev
  omega

lemma card_levelFinset_eq_sum_Xlevel (S : NS) {j : ℕ} (hj : j < S.q) :
    (S.levelFinset j).card =
      ∑ i ∈ Finset.range (j + 1), (S.Xlevel i).card := by
  classical
  have hdisj : ((Finset.range (j + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => (S.Xlevel i).image (fun w => w + (j - i) * S.mult)) := by
    intro i hi i' hi' hne
    exact S.disjoint_Xlevel_shift_images hi hi' hne
  calc
    (S.levelFinset j).card =
        ((Finset.range (j + 1)).biUnion
          (fun i => (S.Xlevel i).image (fun w => w + (j - i) * S.mult))).card := by
      rw [S.levelFinset_eq_biUnion_Xlevel_shift hj]
    _ = ∑ i ∈ Finset.range (j + 1),
          ((S.Xlevel i).image (fun w => w + (j - i) * S.mult)).card :=
      Finset.card_biUnion hdisj
    _ = ∑ i ∈ Finset.range (j + 1), (S.Xlevel i).card := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.card_image_of_injective]
      intro a b hab
      exact Nat.add_right_cancel hab

/-- An elementary double-sum identity used to extract the weighted Apéry count. -/
lemma sum_range_prefix (f : ℕ → ℕ) (q : ℕ) :
    (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range (j + 1), f i) =
      ∑ i ∈ Finset.range q, (q - i) * f i := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      -- LHS = sum_{i<q} (q-i) f i + sum_{i<q+1} f i
      -- RHS = sum_{i<q} ((q+1)-i) f i + ((q+1)-q) f q
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range q, (q + 1 - i) * f i =
          ∑ i ∈ Finset.range q, ((q - i) * f i + f i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiq : i < q := Finset.mem_range.mp hi
        have hsub : q + 1 - i = (q - i) + 1 := by omega
        rw [hsub, Nat.add_mul, one_mul]
      rw [h1, Finset.sum_add_distrib]
      have h2 : (q + 1 - q) * f q = f q := by
        have : q + 1 - q = 1 := by omega
        rw [this, one_mul]
      rw [h2]
      omega

lemma L_card_eq_weighted_alpha (S : NS) :
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
  rw [S.L_card_eq_sum_levelFinset]
  have h1 : ∑ j ∈ Finset.range S.q, (S.levelFinset j).card =
      ∑ j ∈ Finset.range S.q, ∑ i ∈ Finset.range (j + 1), (S.Xlevel i).card := by
    apply Finset.sum_congr rfl
    intro j hj
    exact S.card_levelFinset_eq_sum_Xlevel (Finset.mem_range.mp hj)
  rw [h1, sum_range_prefix (fun i => (S.Xlevel i).card) S.q]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < S.q := Finset.mem_range.mp hi
  rw [S.alpha_eq_card_Xlevel hlt]

lemma conductor_gt_mult_of_q_ge_two (S : NS) (hq : 2 ≤ S.q) :
    S.mult < S.conductor := by
  have hprev := S.pred_q_mul_lt_conductor
  have hq1 : 1 ≤ S.q - 1 := by omega
  have hmle : S.mult ≤ (S.q - 1) * S.mult := by
    calc S.mult = 1 * S.mult := (one_mul _).symm
      _ ≤ (S.q - 1) * S.mult := Nat.mul_le_mul_right _ hq1
  omega

lemma primitive_mem_apery_of_level_q (S : NS) (hq : 2 ≤ S.q)
    {x : ℕ} (hx : x ∈ S.Plevel S.q) : x ∈ S.apery := by
  have hx' := (S.mem_Plevel).1 hx
  have hcx := (S.inLevel_q_iff).1 hx'.2.1
  have hcm : S.mult < S.conductor := S.conductor_gt_mult_of_q_ge_two hq
  have hxm : ¬ x < S.mult := by omega
  have hnotsub : x - S.mult ∉ S := by
    intro hsub
    have hpos : 0 < x - S.mult := by omega
    have hxeq : x = S.mult + (x - S.mult) := (Nat.add_sub_cancel' (by omega)).symm
    exact (S.mem_primitives).1 hx'.2.2 |>.2.2 S.mult (x - S.mult)
      S.mult_mem hsub S.mult_pos hpos hxeq
  exact (S.mem_apery).2 ⟨hx'.1, Or.inr hnotsub⟩

lemma Plevel_q_eq_Xlevel_inter_primitives (S : NS) (hq : 2 ≤ S.q) :
    S.Plevel S.q = S.Xlevel S.q ∩ S.primitives := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Plevel).1 hx
    have hap := S.primitive_mem_apery_of_level_q hq hx
    exact Finset.mem_inter.mpr
      ⟨(S.mem_Xlevel).2 ⟨hap, hx'.2.1⟩, hx'.2.2⟩
  · intro hx
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxP⟩
    have hx' := (S.mem_Xlevel).1 hxX
    have hp := (S.mem_primitives).1 hxP
    exact (S.mem_Plevel).2 ⟨hp.1, hx'.2, hxP⟩

lemma p_q_eq_card_Xlevel_inter_primitives (S : NS) (hq : 2 ≤ S.q) :
    S.p S.q = (S.Xlevel S.q ∩ S.primitives).card := by
  unfold p
  rw [S.Plevel_q_eq_Xlevel_inter_primitives hq]

lemma card_Xlevel_q_split (S : NS) :
    (S.Xlevel S.q).card =
      (S.Xlevel S.q ∩ S.primitives).card + S.XqMinusP.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := S.Xlevel S.q) (p := fun x => x ∈ S.primitives)
  have hinter : (S.Xlevel S.q).filter (fun x => x ∈ S.primitives) =
      S.Xlevel S.q ∩ S.primitives := by
    ext x
    simp [Finset.mem_filter, Finset.mem_inter]
  rw [hinter] at h
  unfold XqMinusP
  rw [← h, Nat.add_comm]

/-- The recalled Eliahou identity `d_q = ∑_{i=0}^q α_i`, under its necessary hypothesis `q ≥ 2`. -/
lemma alpha_sum_eq_dq (S : NS) (hq : 2 ≤ S.q) :
    ∑ i ∈ Finset.range (S.q + 1), S.alpha i = S.dq := by
  classical
  let A := ∑ i ∈ Finset.range S.q, (S.Xlevel i).card
  let B := (S.Xlevel S.q).card
  have htot : A + B = S.mult := by
    have h := S.apery_card_eq_sum_Xlevel
    rw [Finset.sum_range_succ] at h
    rw [S.apery_card] at h
    exact h.symm
  have hsplit := S.card_Xlevel_q_split
  have hpq := S.p_q_eq_card_Xlevel_inter_primitives hq
  have hpqdq := S.p_q_add_dq
  have hsum_alpha : ∑ i ∈ Finset.range (S.q + 1), S.alpha i =
      A + S.XqMinusP.card := by
    rw [Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range S.q, S.alpha i = A := by
      apply Finset.sum_congr rfl
      intro i hi
      exact S.alpha_eq_card_Xlevel (Finset.mem_range.mp hi)
    have htop : S.alpha S.q = S.XqMinusP.card := by
      unfold alpha
      rw [if_neg (lt_irrefl S.q)]
      simp
    rw [hlow, htop]
  rw [hsum_alpha]
  -- arithmetic: A + B = m, B = pq + XqMinusP, pq + dq = m
  rw [hpq] at hpqdq
  omega

/-- The completion identity of the paper, derived from `p_q + d_q = m` and `c + ρ = q m`. -/
lemma completion_identity (S : NS) :
    (S.q : ℤ) * S.W = (S.L.card : ℤ) * S.W0 -
      ((S.L.card : ℤ) - (S.q : ℤ)) *
        ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have hW := S.wilf_eq_pq_add_W0
  have hp : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
    exact_mod_cast S.p_q_add_dq
  have hqm : (S.q : ℤ) * (S.mult : ℤ) =
      (S.conductor : ℤ) + (S.rho : ℤ) := by
    exact_mod_cast S.conductor_add_rho.symm
  have hp' : (S.p S.q : ℤ) = (S.mult : ℤ) - (S.dq : ℤ) := by omega
  have hqm2 : (S.q : ℤ) ^ 2 * (S.mult : ℤ) =
      (S.q : ℤ) * ((S.conductor : ℤ) + (S.rho : ℤ)) := by
    calc
      (S.q : ℤ) ^ 2 * (S.mult : ℤ) =
          (S.q : ℤ) * ((S.q : ℤ) * (S.mult : ℤ)) := by ring
      _ = (S.q : ℤ) * ((S.conductor : ℤ) + (S.rho : ℤ)) := by rw [hqm]
  rw [hW]
  unfold W0
  rw [hp']
  ring_nf
  rw [hqm2, hqm]
  ring


/-! ## E. Depth on `L`, level-zero sets and primitive counts -/

/-- Eliahou depth `δ(x) = q - level(x)` on the left part `L`. -/
noncomputable def depth (S : NS) (x : ℕ) : ℕ := S.q - S.levelF x

lemma levelFinset_zero_eq (S : NS) : S.levelFinset 0 = {0} := by
  ext n
  rw [S.mem_levelFinset_zero_iff]
  simp

lemma Xlevel_zero_eq (S : NS) : S.Xlevel 0 = {0} := by
  ext n
  rw [S.mem_Xlevel_zero_iff]
  simp

lemma alpha_zero (S : NS) : S.alpha 0 = 1 := by
  rw [S.alpha_eq_card_Xlevel S.q_pos, S.Xlevel_zero_eq]
  simp

lemma mem_L_depth_pos (S : NS) {x : ℕ} (hx : x ∈ S.L) :
    1 ≤ S.depth x := by
  have h := (S.mem_L_iff_levelF_lt_q).1 hx
  unfold depth
  omega

lemma mem_L_depth_le_q (S : NS) {x : ℕ} (hx : x ∈ S.L) :
    S.depth x ≤ S.q := by
  unfold depth
  exact Nat.sub_le _ _

lemma depth_add_mul_level (S : NS) {x : ℕ} (hx : x ∈ S.L) :
    S.levelF (x + S.depth x * S.mult) = S.q := by
  have h := (S.mem_L_iff_levelF_lt_q).1 hx
  rw [S.levelF_add_mul]
  unfold depth
  omega

lemma depth_spec (S : NS) {x : ℕ} (hx : x ∈ S.L) :
    S.conductor ≤ x + S.depth x * S.mult ∧
      x + S.depth x * S.mult < S.conductor + S.mult := by
  have hlev := S.depth_add_mul_level hx
  have hinq := (S.inLevel_q_iff).1 ((S.inLevel_iff_levelF_eq S.q _).2 hlev)
  exact hinq

lemma depth_unique (S : NS) {x k : ℕ} (hx : x ∈ S.L)
    (hk : S.inLevel S.q (x + k * S.mult)) : k = S.depth x := by
  have hlev : S.levelF (x + k * S.mult) = S.q :=
    (S.inLevel_iff_levelF_eq S.q _).1 hk
  rw [S.levelF_add_mul] at hlev
  have hxlt := (S.mem_L_iff_levelF_lt_q).1 hx
  unfold depth
  omega

lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  rw [S.mem_primitives]
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  omega

lemma mult_mem_Pleft (S : NS) (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft := by
  rw [S.mem_Pleft]
  refine ⟨S.mult_mem_primitives, ?_⟩
  exact S.conductor_gt_mult_of_q_ge_two hq

lemma Pleft_eq_biUnion_Plevel (S : NS) :
    S.Pleft = (Finset.range S.q).biUnion S.Plevel := by
  classical
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Pleft).1 hx
    have hp : S.IsPrimitive x := (S.mem_primitives).1 hx'.1
    have hxL : x ∈ S.L := (S.mem_L).2 ⟨hp.1, hx'.2⟩
    have hlt := (S.mem_L_iff_levelF_lt_q).1 hxL
    let j := S.levelF x
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · exact Finset.mem_range.mpr hlt.2
    · refine (S.mem_Plevel).2 ⟨hp.1, ?_, hx'.1⟩
      exact (S.inLevel_iff_levelF_eq j x).2 rfl
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
    have hxP := (S.mem_Plevel).1 hxj
    have hjlt : j < S.q := Finset.mem_range.mp hj
    have hxL : x ∈ S.L :=
      (S.mem_L_iff_levelF_lt_q).2
        ⟨hxP.1, by
          have hlev : S.levelF x = j := (S.inLevel_iff_levelF_eq j x).1 hxP.2.1
          omega⟩
    exact (S.mem_Pleft).2 ⟨hxP.2.2, (S.mem_L).1 hxL |>.2⟩

lemma Pleft_card_eq_sum_p (S : NS) :
    S.Pleft.card = ∑ j ∈ Finset.range S.q, S.p j := by
  classical
  rw [S.Pleft_eq_biUnion_Plevel]
  have hdisj : ((Finset.range S.q : Finset ℕ) : Set ℕ).PairwiseDisjoint S.Plevel := by
    intro i hi j hj hij
    change Disjoint (S.Plevel i) (S.Plevel j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi' := ((S.mem_Plevel).1 hxi).2.1
    have hj' := ((S.mem_Plevel).1 hxj).2.1
    exact hij (S.inLevel_unique hi' hj')
  rw [Finset.card_biUnion hdisj]
  rfl

lemma Plevel_zero_eq_empty (S : NS) : S.Plevel 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have hx' := (S.mem_Plevel).1 hx
    have h0 := (S.mem_levelFinset_zero_iff).1
      ((S.mem_levelFinset).2 ⟨hx'.1, hx'.2.1⟩)
    subst h0
    have hp := (S.mem_primitives).1 hx'.2.2
    exact absurd hp.2.1 (lt_irrefl 0)
  · intro hx
    simp at hx

lemma p_zero (S : NS) : S.p 0 = 0 := by
  unfold p
  rw [S.Plevel_zero_eq_empty]
  rfl



lemma mem_Dq_iff_decomposable (S : NS) {x : ℕ} :
    x ∈ S.Dq ↔ x ∈ S ∧ S.inLevel S.q x ∧
      ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
  constructor
  · intro hx
    have hx' := (S.mem_Dq).1 hx
    have hcx : S.conductor ≤ x := ((S.inLevel_q_iff).1 hx'.2.1).1
    have hxpos : 0 < x := Nat.lt_of_lt_of_le S.conductor_pos hcx
    refine ⟨hx'.1, hx'.2.1, ?_⟩
    by_contra hno
    have hprim : S.IsPrimitive x := by
      refine ⟨hx'.1, hxpos, ?_⟩
      intro y z hy hz hypos hzpos heq
      exact hno ⟨y, z, hy, hz, hypos, hzpos, heq⟩
    exact hx'.2.2 ((S.mem_primitives).2 hprim)
  · intro h
    rcases h with ⟨hxS, hlev, y, z, hy, hz, hypos, hzpos, heq⟩
    refine (S.mem_Dq).2 ⟨hxS, hlev, ?_⟩
    intro hprim
    have hp := (S.mem_primitives).1 hprim
    exact hp.2.2 y z hy hz hypos hzpos heq

end NS
end NumericalSemigroup

/-! ## F. Abstract finite divisor-closed monomial systems (cover-degree lemma) -/

namespace Paper28Monomial

open Finset

/-- Exponent vector of a monomial in `n` variables. -/
abbrev Mon (n : ℕ) := Fin n → ℕ

noncomputable def deg {n : ℕ} (u : Mon n) : ℕ := ∑ i, u i

lemma deg_zero {n : ℕ} : deg (0 : Mon n) = 0 := by
  simp [deg]

lemma deg_add {n : ℕ} (u v : Mon n) : deg (u + v) = deg u + deg v := by
  simp [deg, Finset.sum_add_distrib]

/-- Coordinate monomial `x_i`. -/
noncomputable def coordMonom {n : ℕ} (i : Fin n) : Mon n :=
  fun j => if j = i then 1 else 0

lemma deg_coordMonom {n : ℕ} (i : Fin n) : deg (coordMonom i) = 1 := by
  simp [deg, coordMonom]

/-- A finite divisor-closed set of monomials. -/
def DivClosed {n : ℕ} (X : Finset (Mon n)) : Prop :=
  (0 : Mon n) ∈ X ∧
    ∀ u ∈ X, ∀ v : Mon n, (∀ i, v i ≤ u i) → v ∈ X

/-- Neighbours `p ≠ 0` of a monomial `c` in the divisor-set graph. -/
noncomputable def neighbors {n : ℕ} (X : Finset (Mon n)) (c : Mon n) : Finset (Mon n) :=
  (X.erase 0).filter (fun p => c + p ∈ X)

/-- Vertex-cover condition for all monomial edges `{v,w}` with `v+w ∈ X`. -/
def IsVertexCover {n : ℕ} (X C : Finset (Mon n)) : Prop :=
  ∀ v w : Mon n, v ∈ X → w ∈ X → v ≠ 0 → w ≠ 0 → v + w ∈ X → v ∈ C ∨ w ∈ C

/-- Cover-degree bound: every degree-at-least-two monomial is assigned to
an incident covered neighbour, with distinct partners for a fixed cover vertex. -/
theorem card_deg_two_le_sum_deg {n : ℕ} (X C : Finset (Mon n))
    (hX : DivClosed X) (hC : IsVertexCover X C) :
    (X.filter (fun u => 2 ≤ deg u)).card ≤
      ∑ c ∈ C, (neighbors X c).card := by
  classical
  let D : Finset (Mon n) := X.filter (fun u => 2 ≤ deg u)
  -- For every `u ∈ D`, choose a positive coordinate, split off the corresponding
  -- coordinate monomial, and use the cover condition.
  have hex : ∀ x : {u // u ∈ D},
      ∃ c : {c // c ∈ C}, ∃ p : Mon n,
        p ∈ neighbors X c.val ∧ c.val + p = x.val := by
    intro x
    have hxD : x.val ∈ D := x.2
    have hXmem : x.val ∈ X := (Finset.mem_filter.mp hxD).1
    have hdeg : 2 ≤ deg x.val := (Finset.mem_filter.mp hxD).2
    have hpos_exists : ∃ i : Fin n, 0 < x.val i := by
      by_contra hno
      push_neg at hno
      have hzero : deg x.val = 0 := by
        unfold deg
        apply Finset.sum_eq_zero
        intro i hi
        exact Nat.eq_zero_of_le_zero (hno i)
      omega
    let i : Fin n := Classical.choose hpos_exists
    have hui : 0 < x.val i := Classical.choose_spec hpos_exists
    let w : Mon n := coordMonom i
    let v : Mon n := x.val - w
    have hle_w : ∀ j, w j ≤ x.val j := by
      intro j
      by_cases hj : j = i
      · subst hj
        have h1 : (if i = i then (1 : ℕ) else 0) = 1 := by simp
        dsimp [w, coordMonom]
        rw [h1]
        omega
      · simp [w, coordMonom, hj]
    have hle_v : ∀ j, v j ≤ x.val j := by
      intro j
      exact Nat.sub_le (x.val j) (w j)
    have hwX : w ∈ X := hX.2 x.val hXmem w hle_w
    have hvX : v ∈ X := hX.2 x.val hXmem v hle_v
    have hdegv : deg v = deg x.val - 1 := by
      change (∑ j, (x.val j - w j)) = (∑ j, x.val j) - 1
      have hsub := Finset.sum_tsub_distrib (s := Finset.univ)
        (f := fun j => x.val j) (g := fun j => w j)
        (fun j _ => hle_w j)
      have hwsum : ∑ j : Fin n, w j = 1 := by
        simpa [w, coordMonom] using deg_coordMonom i
      -- hsub : ∑ j, (x.val j - w j) = ∑ j, x.val j - ∑ j, w j
      change (∑ j, (x.val j - w j)) = (∑ j, x.val j) - 1
      rw [hsub, hwsum]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hvdeg0 : deg v = 0 := by
        rw [hv0]
        exact deg_zero
      omega
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hval : w i = 0 := congrFun hw0 i
      simp [w, coordMonom] at hval
    have huv : v + w = x.val := by
      ext j
      by_cases hj : j = i
      · subst hj
        have h1 : w i = 1 := by simp [w, coordMonom]
        simp only [Pi.add_apply, v, Pi.sub_apply, h1]
        exact Nat.sub_add_cancel (by omega)
      · simp [v, w, coordMonom, hj]
    have hvwh : v + w ∈ X := by rw [huv]; exact hXmem
    have hcover : v ∈ C ∨ w ∈ C :=
      hC v w hvX hwX hv_ne hw_ne hvwh
    have hw_neigh : w ∈ neighbors X v := by
      rw [neighbors]
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨hw_ne, hwX⟩
      · have : v + w = x.val := huv
        rw [this]
        exact hXmem
    have hv_neigh : v ∈ neighbors X w := by
      rw [neighbors]
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨hv_ne, hvX⟩
      · rw [add_comm, huv]
        exact hXmem
    rcases hcover with hvC | hwC
    · refine ⟨⟨v, hvC⟩, w, hw_neigh, huv⟩
    · refine ⟨⟨w, hwC⟩, v, hv_neigh, ?_⟩
      rw [add_comm, huv]
  choose g hg using hex
  choose p hp using hg
  let F : {u // u ∈ D} → Σ c : {z // z ∈ C}, {q // q ∈ neighbors X c.val} :=
    fun x => ⟨g x, ⟨p x, (hp x).1⟩⟩
  have hFadd : ∀ x, (g x).val + p x = x.val := fun x => (hp x).2
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    have hcf : (g x).val = (g y).val :=
      congrArg (fun z : Σ c : {z // z ∈ C}, {q // q ∈ neighbors X c.val} => z.1.val) hxy
    have hpf : p x = p y :=
      congrArg (fun z : Σ c : {z // z ∈ C}, {q // q ∈ neighbors X c.val} => z.2.val) hxy
    calc
      x.val = (g x).val + p x := (hFadd x).symm
      _ = (g y).val + p y := by rw [hcf, hpf]
      _ = y.val := hFadd y
  have hcard := Fintype.card_le_of_injective F hFinj
  -- rewrite both sides of the Fintype inequality as Finset sums/cardinals
  have hleft : Fintype.card {u // u ∈ D} = D.card := Fintype.card_coe D
  have hright : Fintype.card (Σ c : {z // z ∈ C}, {q // q ∈ neighbors X c.val}) =
      ∑ c : {c // c ∈ C}, (neighbors X c.val).card := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro c hc
    exact Fintype.card_coe (neighbors X c.val)
  have hsub : (∑ c : {c // c ∈ C}, (neighbors X c.val).card) =
      ∑ c ∈ C, (neighbors X c).card := by
    rw [← Finset.sum_attach C (fun c => (neighbors X c).card)]
    rfl
  rw [hleft, hright, hsub] at hcard
  exact hcard

end Paper28Monomial
