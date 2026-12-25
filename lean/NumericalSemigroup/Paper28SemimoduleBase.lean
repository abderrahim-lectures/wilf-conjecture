import NumericalSemigroup.Basic

/-!
# Paper 28: semimodules over a numerical semigroup

This file formalizes the definitions and results of Section 4 of
`papers/wilf-cross-domain-obstructions.tex` that concern semimodules:

* `Semimodule Γ`: a `Γ`-semimodule contained in `ℕ` and containing `0`.
* `c`, `delta`: conductor and length of a semimodule.
* `aperyV`, `aperyM`, `A`, `s`, `a`: the Apéry-module data.
* `aperyModule_formulas`: Lemma `lem:aperymodule`.
* `semimodule_threshold`: Theorem `thm:semimodulethreshold`.
* `deltaMin`: Corollary `cor:semimodulethreshold`.
* `semimodule_class`: Corollary `cor:semimoduleclass`.

All proofs are kernel-checked, with only standard axioms.
-/

set_option maxHeartbeats 800000

namespace Paper28

open NumericalSemigroup

/-- A `Γ`-semimodule contained in `ℕ` and containing `0`.
We restrict AMF's general `Δ ⊆ ℤ` (nonempty, bounded below, `Δ+Γ ⊆ Δ`) to the
case used by all four statements of our cluster: `Δ ⊆ ℕ` and `0 ∈ Δ`.
Every such `Δ` is automatically finitely generated (see `mem_irreducibles_add`). -/
structure Semimodule (Γ : NS) where
  carrier : Set ℕ
  zero_mem : 0 ∈ carrier
  add_mem : ∀ {x g : ℕ}, x ∈ carrier → g ∈ Γ → x + g ∈ carrier

namespace Semimodule

attribute [local instance] Classical.propDecidable

variable {Γ : NS}

instance : Membership ℕ (Semimodule Γ) := ⟨fun D n => n ∈ D.carrier⟩

lemma mem_zero (D : Semimodule Γ) : 0 ∈ D := by
  change 0 ∈ D.carrier
  exact D.zero_mem

lemma add_mem' (D : Semimodule Γ) {x g : ℕ} (hx : x ∈ D) (hg : g ∈ Γ) : x + g ∈ D :=
  D.add_mem hx hg

/-- Since `0 ∈ Δ` and `Δ + Γ ⊆ Δ`, the semigroup `Γ` is contained in `Δ`. -/
lemma gamma_mem (D : Semimodule Γ) {g : ℕ} (hg : g ∈ Γ) : g ∈ D := by
  change g ∈ D.carrier
  simpa using D.add_mem D.zero_mem hg

/-- Every `Γ`-semimodule `Δ ⊆ ℕ` containing `0` is cofinite, and `c(Γ)` is a tail bound. -/
lemma exists_tail (D : Semimodule Γ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ D :=
  ⟨Γ.conductor, fun n hn => D.gamma_mem (Γ.mem_of_conductor_le hn)⟩

/-- The conductor `c(Δ)`: the least `N` such that all `n ≥ N` lie in `Δ`. -/
noncomputable def c (D : Semimodule Γ) : ℕ := Nat.find D.exists_tail

lemma mem_of_c_le (D : Semimodule Γ) {n : ℕ} (hn : D.c ≤ n) : n ∈ D := by
  change n ∈ D.carrier
  unfold c at hn
  exact Nat.find_spec D.exists_tail n hn

lemma not_tail_of_lt_c (D : Semimodule Γ) {n : ℕ} (hn : n < D.c) :
    ¬ (∀ m : ℕ, n ≤ m → m ∈ D) := by
  unfold c at hn
  exact Nat.find_min D.exists_tail hn

lemma exists_not_mem_ge (D : Semimodule Γ) {n : ℕ} (hn : n < D.c) :
    ∃ m : ℕ, n ≤ m ∧ m ∉ D := by
  have h := D.not_tail_of_lt_c hn
  push Not at h
  exact h

/-- `δ(Δ)`, the length `|Δ ∩ [0, c(Δ))|`. -/
noncomputable def delta (D : Semimodule Γ) : ℕ :=
  ((Finset.range D.c).filter (fun n => n ∈ D)).card

lemma delta_add_gap_card (D : Semimodule Γ) :
    D.delta + ((Finset.range D.c).filter (fun n => n ∉ D)).card = D.c := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range D.c) (p := fun n => n ∈ D)
  simpa [delta, Finset.card_range] using h

/-! ## The Apéry module of a semimodule -/

lemma exists_res (D : Semimodule Γ) (r : ℕ) (hr : r < Γ.mult) :
    ∃ x : ℕ, x ∈ D ∧ x % Γ.mult = r := by
  obtain ⟨x, hx, hmod⟩ := Γ.exists_mem_mod r hr
  exact ⟨x, D.gamma_mem hx, hmod⟩

/-- The least element of `Δ` in residue class `r` modulo `m = Γ.mult`. -/
noncomputable def aperyV (D : Semimodule Γ) (r : Fin Γ.mult) : ℕ :=
  Nat.find (D.exists_res r.1 r.2)

lemma aperyV_mem (D : Semimodule Γ) (r : Fin Γ.mult) : D.aperyV r ∈ D :=
  (Nat.find_spec (D.exists_res r.1 r.2)).1

lemma aperyV_mod (D : Semimodule Γ) (r : Fin Γ.mult) :
    D.aperyV r % Γ.mult = r.1 :=
  (Nat.find_spec (D.exists_res r.1 r.2)).2

lemma aperyV_le (D : Semimodule Γ) (r : Fin Γ.mult) {x : ℕ}
    (hx : x ∈ D) (hmod : x % Γ.mult = r.1) : D.aperyV r ≤ x :=
  Nat.find_min' (D.exists_res r.1 r.2) ⟨hx, hmod⟩

/-- Same as `aperyV`, indexed by a natural number `r` (zero off the range `r < m`). -/
noncomputable def aperyVNat (D : Semimodule Γ) (r : ℕ) : ℕ :=
  if h : r < Γ.mult then D.aperyV ⟨r, h⟩ else 0

lemma aperyVNat_of_lt (D : Semimodule Γ) {r : ℕ} (hr : r < Γ.mult) :
    D.aperyVNat r = D.aperyV ⟨r, hr⟩ := by
  classical
  unfold aperyVNat
  rw [dif_pos hr]

lemma aperyVNat_mem (D : Semimodule Γ) {r : ℕ} (hr : r < Γ.mult) :
    D.aperyVNat r ∈ D := by
  rw [D.aperyVNat_of_lt hr]
  exact D.aperyV_mem ⟨r, hr⟩

lemma aperyVNat_mod (D : Semimodule Γ) {r : ℕ} (hr : r < Γ.mult) :
    D.aperyVNat r % Γ.mult = r := by
  rw [D.aperyVNat_of_lt hr]
  exact D.aperyV_mod ⟨r, hr⟩

/-- `M = max_r v_r`, the largest Apéry-module element. -/
noncomputable def aperyM (D : Semimodule Γ) : ℕ :=
  (Finset.range Γ.mult).sup D.aperyVNat

lemma aperyVNat_le_M (D : Semimodule Γ) {r : ℕ} (hr : r < Γ.mult) :
    D.aperyVNat r ≤ D.aperyM :=
  Finset.le_sup (f := D.aperyVNat) (Finset.mem_range.mpr hr)

lemma exists_r_eq_M (D : Semimodule Γ) :
    ∃ r : ℕ, r < Γ.mult ∧ D.aperyVNat r = D.aperyM := by
  classical
  have hne : (Finset.range Γ.mult).Nonempty :=
    ⟨0, Finset.mem_range.mpr Γ.mult_pos⟩
  rcases Finset.exists_mem_eq_sup (Finset.range Γ.mult) hne D.aperyVNat with
    ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_range.mp hr, heq.symm⟩

/-- `v_r = a_r m + r`, so `a_r = v_r / m`. -/
noncomputable def a (D : Semimodule Γ) (r : Fin Γ.mult) : ℕ :=
  D.aperyV r / Γ.mult

/-- `M = A m + s`, `0 ≤ s < m`. -/
noncomputable def A (D : Semimodule Γ) : ℕ := D.aperyM / Γ.mult

noncomputable def s (D : Semimodule Γ) : ℕ := D.aperyM % Γ.mult

lemma aperyV_eq_a (D : Semimodule Γ) (r : Fin Γ.mult) :
    D.aperyV r = r.1 + Γ.mult * D.a r := by
  have h := Nat.div_add_mod (D.aperyV r) Γ.mult
  rw [D.aperyV_mod] at h
  have h' : D.aperyV r = Γ.mult * D.a r + r.1 := h.symm
  omega

lemma aperyM_eq_A (D : Semimodule Γ) :
    D.aperyM = Γ.mult * D.A + D.s := by
  exact (Nat.div_add_mod D.aperyM Γ.mult).symm

lemma s_lt_mult (D : Semimodule Γ) : D.s < Γ.mult :=
  Nat.mod_lt D.aperyM Γ.mult_pos

lemma mult_sub_one_le_M (D : Semimodule Γ) : Γ.mult - 1 ≤ D.aperyM := by
  have hm := Γ.mult_pos
  have hr : Γ.mult - 1 < Γ.mult := Nat.sub_lt hm Nat.zero_lt_one
  have hmod : D.aperyVNat (Γ.mult - 1) % Γ.mult = Γ.mult - 1 :=
    D.aperyVNat_mod hr
  have hle : D.aperyVNat (Γ.mult - 1) % Γ.mult ≤ D.aperyVNat (Γ.mult - 1) :=
    Nat.mod_le _ _
  have hM := D.aperyVNat_le_M hr
  omega

/-- Membership criterion: `x ∈ Δ` iff `x` is at least the Apéry-module
representative of its residue class. -/
lemma mem_iff_aperyVNat_le (D : Semimodule Γ) {x : ℕ} :
    x ∈ D ↔ D.aperyVNat (x % Γ.mult) ≤ x := by
  constructor
  · intro hx
    have hr : x % Γ.mult < Γ.mult := Nat.mod_lt x Γ.mult_pos
    have hle := D.aperyV_le ⟨x % Γ.mult, hr⟩ hx (by simp)
    rwa [D.aperyVNat_of_lt hr]
  · intro hle
    have hm := Γ.mult_pos
    have hr : x % Γ.mult < Γ.mult := Nat.mod_lt x hm
    set r := x % Γ.mult
    set v := D.aperyVNat r
    have hvm : v ∈ D := D.aperyVNat_mem hr
    have hvmod : v % Γ.mult = r := D.aperyVNat_mod hr
    have hvle : v ≤ x := hle
    have hmodEq : v ≡ x [MOD Γ.mult] := by
      show v % Γ.mult = x % Γ.mult
      rw [hvmod]
    have hdvd : Γ.mult ∣ x - v := (Nat.modEq_iff_dvd' hvle).1 hmodEq
    rcases hdvd with ⟨k, hk⟩
    have hxeq : x = v + k * Γ.mult := by
      have hx' : x = v + (x - v) := (Nat.add_sub_cancel' hvle).symm
      rw [hx', hk, Nat.mul_comm]
    rw [hxeq]
    change v + k * Γ.mult ∈ D.carrier
    simpa [Nat.add_assoc, Nat.mul_comm] using D.add_mem hvm (Γ.mul_mult_mem k)

/-- The largest Apéry-module element `M` is itself in `Δ`. -/
lemma aperyM_mem (D : Semimodule Γ) : D.aperyM ∈ D := by
  rcases D.exists_r_eq_M with ⟨r, hr, hEq⟩
  rw [← hEq]
  exact D.aperyVNat_mem hr

/-- If `M ≥ m` then `M - m` is a gap of `Δ`. -/
lemma aperyM_sub_m_not_mem (D : Semimodule Γ) (hM : Γ.mult ≤ D.aperyM) :
    D.aperyM - Γ.mult ∉ D := by
  rcases D.exists_r_eq_M with ⟨r, hr, hEq⟩
  have hmodM : D.aperyM % Γ.mult = r := by
    rw [← hEq]
    exact D.aperyVNat_mod hr
  have hmodSub : (D.aperyM - Γ.mult) % Γ.mult = r := by
    rw [← Nat.mod_eq_sub_mod hM, hmodM]
  have hvEq : D.aperyVNat ((D.aperyM - Γ.mult) % Γ.mult) = D.aperyM := by
    rw [hmodSub, ← hEq]
  intro hmem
  have hle := (D.mem_iff_aperyVNat_le).1 hmem
  rw [hvEq] at hle
  have hm := Γ.mult_pos
  omega

/-- Conductor formula in the `M`-normalisation: `c(Δ) = M - m + 1`. -/
lemma c_eq_M_add_one_sub_mult (D : Semimodule Γ) :
    D.c = D.aperyM + 1 - Γ.mult := by
  have hm := Γ.mult_pos
  have hMge : Γ.mult - 1 ≤ D.aperyM := D.mult_sub_one_le_M
  have htail : ∀ n : ℕ, D.aperyM + 1 - Γ.mult ≤ n → n ∈ D := by
    intro n hn
    rw [D.mem_iff_aperyVNat_le]
    by_contra hnot
    have hltnv : n < D.aperyVNat (n % Γ.mult) := Nat.lt_of_not_ge hnot
    have hr : n % Γ.mult < Γ.mult := Nat.mod_lt n hm
    have hvmod : D.aperyVNat (n % Γ.mult) % Γ.mult = n % Γ.mult :=
      D.aperyVNat_mod hr
    have hvleM : D.aperyVNat (n % Γ.mult) ≤ D.aperyM := D.aperyVNat_le_M hr
    have hmodEq : n ≡ D.aperyVNat (n % Γ.mult) [MOD Γ.mult] := by
      show n % Γ.mult = D.aperyVNat (n % Γ.mult) % Γ.mult
      rw [hvmod]
    have hdvd : Γ.mult ∣ D.aperyVNat (n % Γ.mult) - n :=
      (Nat.modEq_iff_dvd' hltnv.le).1 hmodEq
    rcases hdvd with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk', Nat.mul_zero] at hk
      omega
    have hge : D.aperyVNat (n % Γ.mult) = n + k * Γ.mult := by
      have hvsub : D.aperyVNat (n % Γ.mult) = n + (D.aperyVNat (n % Γ.mult) - n) :=
        (Nat.add_sub_cancel' hltnv.le).symm
      rw [hvsub, hk, Nat.mul_comm]
    have hk1 : Γ.mult ≤ k * Γ.mult := by
      calc Γ.mult = 1 * Γ.mult := (one_mul _).symm
        _ ≤ k * Γ.mult := Nat.mul_le_mul_right _ hkpos
    omega
  have hc_le : D.c ≤ D.aperyM + 1 - Γ.mult :=
    Nat.find_min' D.exists_tail htail
  by_cases hMlt : D.aperyM < Γ.mult
  · -- then M = m - 1 and c = 0
    have hMeq : D.aperyM = Γ.mult - 1 := by omega
    have hc0 : D.c = 0 := by omega
    omega
  · have hMle : Γ.mult ≤ D.aperyM := Nat.le_of_not_gt hMlt
    have hnotmem := D.aperyM_sub_m_not_mem hMle
    have hc_gt : D.aperyM - Γ.mult < D.c := by
      by_contra hnotlt
      have hc_le_sub : D.c ≤ D.aperyM - Γ.mult := Nat.le_of_not_gt hnotlt
      exact hnotmem (D.mem_of_c_le hc_le_sub)
    omega

/-- Conductor identity of Lemma `lem:aperymodule`, in the paper's integer form
`c(Δ) = (A-1)m + s + 1`. This also covers `A = 0` (where the subtraction `A-1`
must be read in `ℤ`, not truncated in `ℕ`). -/
lemma conductor_formula_int (D : Semimodule Γ) :
    (D.c : ℤ) = ((D.A : ℤ) - 1) * (Γ.mult : ℤ) + (D.s : ℤ) + 1 := by
  have hm := Γ.mult_pos
  have hMA : D.aperyM = Γ.mult * D.A + D.s := D.aperyM_eq_A
  have hMge : Γ.mult - 1 ≤ D.aperyM := D.mult_sub_one_le_M
  have hslt : D.s < Γ.mult := D.s_lt_mult
  have hc := D.c_eq_M_add_one_sub_mult
  -- c + m = M + 1
  have hcadd : D.c + Γ.mult = D.aperyM + 1 := by omega
  have hcaddZ : (D.c : ℤ) + (Γ.mult : ℤ) = (D.aperyM : ℤ) + 1 := by
    exact_mod_cast hcadd
  have hMAZ : (D.aperyM : ℤ) = (Γ.mult : ℤ) * (D.A : ℤ) + (D.s : ℤ) := by
    exact_mod_cast hMA
  rw [hMAZ] at hcaddZ
  linarith

/-! ### Counting gaps in each residue class: `delta = c - sum a_r` -/

/-- The `a_r` gaps of `Δ` in residue class `r` below `c(Δ)`. -/
lemma fiber_card (D : Semimodule Γ) (r : Fin Γ.mult) :
    ((Finset.range D.c).filter
      (fun x => x % Γ.mult = r.1 ∧ x ∉ D)).card = D.a r := by
  classical
  have hm := Γ.mult_pos
  have hrlt : r.1 < Γ.mult := r.2
  set F : Finset ℕ := (Finset.range D.c).filter
      (fun x => x % Γ.mult = r.1 ∧ x ∉ D)
  set I : Finset ℕ := (Finset.range (D.a r)).image (fun k => r.1 + Γ.mult * k)
  have hI : I = F := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hklt : k < D.a r := Finset.mem_range.mp hk
      have hmod : (r.1 + Γ.mult * k) % Γ.mult = r.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      have hv : D.aperyV r = r.1 + Γ.mult * D.a r := D.aperyV_eq_a r
      have hxltv : r.1 + Γ.mult * k < D.aperyV r := by
        rw [hv]
        have hk1 : k + 1 ≤ D.a r := Nat.succ_le_of_lt hklt
        have hmul : Γ.mult * (k + 1) ≤ Γ.mult * D.a r :=
          Nat.mul_le_mul_left _ hk1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      have hxleM : r.1 + Γ.mult * k ≤ D.aperyM := by
        have h := Finset.le_sup (s := Finset.range Γ.mult) (f := D.aperyVNat)
          (b := r.1) (Finset.mem_range.mpr hrlt)
        have hvn : D.aperyVNat r.1 = D.aperyV r := by
          rw [D.aperyVNat_of_lt hrlt]
        rw [hvn, hv] at h
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left Γ.mult (Nat.le_of_lt hklt)) r.1) h
      have hxc : r.1 + Γ.mult * k < D.c := by
        have hbig : r.1 + Γ.mult * k + Γ.mult ≤ D.aperyM := by
          have h := Finset.le_sup (s := Finset.range Γ.mult) (f := D.aperyVNat)
            (b := r.1) (Finset.mem_range.mpr hrlt)
          have hvn : D.aperyVNat r.1 = D.aperyV r := by
            rw [D.aperyVNat_of_lt hrlt]
          rw [hvn, hv] at h
          have h1 : Γ.mult * (k + 1) ≤ Γ.mult * D.a r :=
            Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hklt)
          rw [Nat.mul_add, Nat.mul_one] at h1
          have h2 : r.1 + Γ.mult * k + Γ.mult ≤ r.1 + Γ.mult * D.a r := by omega
          exact le_trans h2 h
        have hle' : r.1 + Γ.mult * k ≤ D.aperyM - Γ.mult :=
          Nat.le_sub_of_add_le' (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbig)
        have hMge : Γ.mult ≤ D.aperyM :=
          le_trans (Nat.le_add_left Γ.mult (r.1 + Γ.mult * k)) hbig
        have hcEq := D.c_eq_M_add_one_sub_mult
        have hcpos : D.c = D.aperyM - Γ.mult + 1 := by
          rw [hcEq]
          omega
        rw [hcpos]
        exact Nat.lt_of_le_of_lt hle' (Nat.lt_succ_self _)
      have hxnmem : r.1 + Γ.mult * k ∉ D := by
        intro hmem
        have hle := (D.mem_iff_aperyVNat_le).1 hmem
        have hveq : D.aperyVNat ((r.1 + Γ.mult * k) % Γ.mult) = D.aperyV r := by
          rw [hmod]
          exact D.aperyVNat_of_lt hrlt
        rw [hveq] at hle
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxc, hmod, hxnmem⟩
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxc, hmodx, hxnot⟩
      have hxltc : x < D.c := Finset.mem_range.mp hxc
      set q := x / Γ.mult
      have hxq : x = q * Γ.mult + r.1 := by
        have h := Nat.div_add_mod x Γ.mult
        rw [hmodx] at h
        rw [Nat.mul_comm] at h
        exact h.symm
      have hqlt : q < D.a r := by
        by_contra hqge
        have hqle : D.a r ≤ q := Nat.le_of_not_gt hqge
        have hmul : Γ.mult * D.a r ≤ Γ.mult * q := Nat.mul_le_mul_left _ hqle
        have hvle : D.aperyV r ≤ x := by
          rw [D.aperyV_eq_a r, hxq]
          calc r.1 + Γ.mult * D.a r ≤ r.1 + Γ.mult * q :=
                Nat.add_le_add_left hmul r.1
            _ = q * Γ.mult + r.1 := by ring
        have hmem : x ∈ D := by
          rw [D.mem_iff_aperyVNat_le]
          have hrx : x % Γ.mult < Γ.mult := Nat.mod_lt x hm
          rw [hmodx, D.aperyVNat_of_lt hrlt]
          exact hvle
        exact hxnot hmem
      refine Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hqlt, ?_⟩
      rw [hxq]
      ring
  rw [← hI]
  have hinj : Function.Injective (fun k : ℕ => r.1 + Γ.mult * k) := by
    intro a b hab
    have hmul : Γ.mult * a = Γ.mult * b := Nat.add_left_cancel hab
    exact Nat.eq_of_mul_eq_mul_left hm hmul
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- `δ(Δ) + ∑ a_r = c(Δ)`. -/
lemma delta_add_sum_a (D : Semimodule Γ) :
    D.delta + (∑ r : Fin Γ.mult, D.a r) = D.c := by
  classical
  have hm := Γ.mult_pos
  set G : Finset ℕ := (Finset.range D.c).filter (fun x => x ∉ D)
  have hGcard : G.card = ∑ r : Fin Γ.mult, D.a r := by
    have hfiber := Finset.card_eq_sum_card_fiberwise
      (f := fun x : ℕ => (⟨x % Γ.mult, Nat.mod_lt x hm⟩ : Fin Γ.mult))
      (s := G) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)
    rw [hfiber]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hset : G.filter
        (fun x => (⟨x % Γ.mult, Nat.mod_lt x hm⟩ : Fin Γ.mult) = r) =
        (Finset.range D.c).filter (fun x => x % Γ.mult = r.1 ∧ x ∉ D) := by
      ext x
      simp [G, Fin.ext_iff]
      tauto
    rw [hset]
    exact D.fiber_card r
  have h := D.delta_add_gap_card
  change D.delta + G.card = D.c at h
  rw [hGcard] at h
  exact h

/-- Length identity of Lemma `lem:aperymodule`:
`δ(Δ) = m A - ∑ a_r - (m - 1 - s)`. -/
lemma delta_formula_int (D : Semimodule Γ) :
    (D.delta : ℤ) =
      (Γ.mult : ℤ) * (D.A : ℤ) -
        (∑ r : Fin Γ.mult, (D.a r : ℤ)) -
        ((Γ.mult - 1 - D.s : ℕ) : ℤ) := by
  have hm := Γ.mult_pos
  have hslt : D.s < Γ.mult := D.s_lt_mult
  have hsum := D.delta_add_sum_a
  have hsumZ : (D.delta : ℤ) + (∑ r : Fin Γ.mult, (D.a r : ℤ)) = (D.c : ℤ) := by
    have : ((D.delta + ∑ r : Fin Γ.mult, D.a r : ℕ) : ℤ) = (D.c : ℤ) := by
      exact_mod_cast hsum
    push_cast at this
    exact this
  have hc := D.conductor_formula_int
  have hMA : D.aperyM = Γ.mult * D.A + D.s := D.aperyM_eq_A
  have hMge : Γ.mult - 1 ≤ D.aperyM := D.mult_sub_one_le_M
  -- rewrite c formula via M and A,s
  have hc' : (D.c : ℤ) = (D.aperyM : ℤ) + 1 - (Γ.mult : ℤ) := by
    have h := D.c_eq_M_add_one_sub_mult
    have hadd : D.c + Γ.mult = D.aperyM + 1 := by omega
    have haddZ : (D.c : ℤ) + (Γ.mult : ℤ) = (D.aperyM : ℤ) + 1 := by exact_mod_cast hadd
    linarith
  have hMAZ : (D.aperyM : ℤ) = (Γ.mult : ℤ) * (D.A : ℤ) + (D.s : ℤ) := by
    exact_mod_cast hMA
  have hsubZ : ((Γ.mult - 1 - D.s : ℕ) : ℤ) =
      (Γ.mult : ℤ) - 1 - (D.s : ℤ) := by
    have hle : D.s ≤ Γ.mult - 1 := by omega
    have : Γ.mult - 1 - D.s + D.s = Γ.mult - 1 := Nat.sub_add_cancel hle
    have hcast : ((Γ.mult - 1 - D.s : ℕ) : ℤ) + (D.s : ℤ) = (Γ.mult - 1 : ℕ) := by
      exact_mod_cast this
    have hcast2 : ((Γ.mult - 1 : ℕ) : ℤ) = (Γ.mult : ℤ) - 1 := by
      have hpos := Γ.mult_pos
      have : (Γ.mult - 1) + 1 = Γ.mult := Nat.sub_add_cancel hpos
      have hZ : ((Γ.mult - 1 : ℕ) : ℤ) + 1 = (Γ.mult : ℤ) := by exact_mod_cast this
      linarith
    linarith
  linarith

/-! ## The universal threshold `c(Δ) ≤ m δ(Δ)` -/

/-- Theorem `thm:semimodulethreshold`: every `Γ`-semimodule `Δ ⊆ ℕ`
containing `0` satisfies `c(Δ) ≤ m δ(Δ)`. -/
theorem semimodule_threshold (D : Semimodule Γ) :
    D.c ≤ Γ.mult * D.delta := by
  classical
  by_cases hc0 : D.c = 0
  · rw [hc0]
    exact Nat.zero_le _
  · have hcpos : 0 < D.c := Nat.pos_of_ne_zero hc0
    have hm := Γ.mult_pos
    set Q : ℕ := (D.c + Γ.mult - 1) / Γ.mult with hQdef
    have hdiv : Γ.mult * Q + (D.c + Γ.mult - 1) % Γ.mult = D.c + Γ.mult - 1 := by
      rw [hQdef]
      exact Nat.div_add_mod _ _
    have hmodlt : (D.c + Γ.mult - 1) % Γ.mult < Γ.mult :=
      Nat.mod_lt (D.c + Γ.mult - 1) hm
    have hQpos : 0 < Q := by
      by_contra h
      have hQ0 : Q = 0 := Nat.eq_zero_of_not_pos h
      rw [hQ0] at hdiv
      omega
    have hQeq : Q = (Q - 1) + 1 := (Nat.sub_add_cancel hQpos).symm
    have hmulQ : Γ.mult * Q = Γ.mult * (Q - 1) + Γ.mult := by
      calc Γ.mult * Q = Γ.mult * ((Q - 1) + 1) := congrArg (fun t => Γ.mult * t) hQeq
        _ = Γ.mult * (Q - 1) + Γ.mult := by rw [Nat.mul_add, Nat.mul_one]
    have hc_le_mQ : D.c ≤ Γ.mult * Q := by omega
    have hmQ_le : Γ.mult * Q ≤ D.c + Γ.mult - 1 := by omega
    have hmulQ_sub : (Q - 1) * Γ.mult = Γ.mult * Q - Γ.mult := by
      rw [Nat.mul_comm (Q - 1) Γ.mult]
      have hle1 : Γ.mult ≤ Γ.mult * Q := by
        calc Γ.mult = Γ.mult * 1 := (Nat.mul_one _).symm
          _ ≤ Γ.mult * Q := Nat.mul_le_mul_left _ hQpos
      omega
    have hpred_lt : (Q - 1) * Γ.mult < D.c := by
      rw [hmulQ_sub]
      have hle1 : Γ.mult ≤ Γ.mult * Q := by
        calc Γ.mult = Γ.mult * 1 := (Nat.mul_one _).symm
          _ ≤ Γ.mult * Q := Nat.mul_le_mul_left _ hQpos
      omega
    set S : Finset ℕ := (Finset.range Q).image (fun k => k * Γ.mult)
    have hSsub : S ⊆ (Finset.range D.c).filter (fun x => x ∈ D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkQ : k < Q := Finset.mem_range.mp hk
      have hkle : k ≤ Q - 1 := by omega
      have hxc : k * Γ.mult < D.c := by
        calc k * Γ.mult ≤ (Q - 1) * Γ.mult := Nat.mul_le_mul_right _ hkle
          _ < D.c := hpred_lt
      have hxmem : k * Γ.mult ∈ D := by
        have hg : k * Γ.mult ∈ Γ := by
          simpa [Nat.mul_comm] using Γ.mul_mult_mem k
        exact D.gamma_mem hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxc, hxmem⟩
    have hcardS : S.card = Q := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range Q
      · intro a b hab
        exact Nat.eq_of_mul_eq_mul_right hm hab
    have hQle : Q ≤ D.delta := by
      have h := Finset.card_le_card hSsub
      simpa [delta, hcardS] using h
    exact le_trans hc_le_mQ (Nat.mul_le_mul_left Γ.mult hQle)

/-! ## The extremal semimodule `Δ_min = {0} ∪ [m, ∞)` -/

/-- The universal semimodule `{0} ∪ [m,∞)` of Corollary `cor:semimodulethreshold`. -/
noncomputable def deltaMin (Γ : NS) : Semimodule Γ where
  carrier := {n : ℕ | n = 0 ∨ Γ.mult ≤ n}
  zero_mem := by simp
  add_mem := by
    intro x g hx hg
    change x + g = 0 ∨ Γ.mult ≤ x + g
    rcases hx with rfl | hxge
    · have hg0 : g = 0 ∨ Γ.mult ≤ g := by
        by_cases h0 : g = 0
        · exact Or.inl h0
        · exact Or.inr (Γ.mult_le hg (Nat.pos_of_ne_zero h0))
      simpa using hg0
    · right
      omega

lemma mem_deltaMin_iff (Γ : NS) {n : ℕ} :
    n ∈ deltaMin Γ ↔ n = 0 ∨ Γ.mult ≤ n := Iff.rfl

/-- Every numerical semigroup has multiplicity at least `2`. -/
lemma two_le_mult (Γ : NS) : 2 ≤ Γ.mult := by
  have hm := Γ.mult_pos
  by_contra hlt
  have hm1 : Γ.mult = 1 := by omega
  have h1 : 1 ∈ Γ := by
    have h := Γ.mult_mem
    rwa [hm1] at h
  have hall : ∀ n : ℕ, 1 ≤ n → n ∈ Γ := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simpa using h1
        · have hk1 : 1 ≤ k := hk
          have hadd := Γ.add_mem (ih hk1) h1
          change k + 1 ∈ Γ.carrier
          exact hadd
  have hFpos : 1 ≤ Γ.frob := by
    by_contra h
    have h0 : Γ.frob = 0 := by omega
    apply Γ.frob_not_mem
    rw [h0]
    change 0 ∈ Γ.carrier
    exact Γ.zero_mem
  exact Γ.frob_not_mem (hall Γ.frob hFpos)

lemma c_deltaMin (Γ : NS) : (deltaMin Γ).c = Γ.mult := by
  classical
  have hm := Γ.mult_pos
  have hm2 := two_le_mult Γ
  have htail : ∀ n : ℕ, Γ.mult ≤ n → n ∈ deltaMin Γ := by
    intro n hn
    exact (mem_deltaMin_iff Γ).2 (Or.inr hn)
  have hc_le : (deltaMin Γ).c ≤ Γ.mult := Nat.find_min' (deltaMin Γ).exists_tail htail
  apply le_antisymm hc_le
  by_contra hnotle
  have hgt : (deltaMin Γ).c < Γ.mult := Nat.lt_of_not_ge hnotle
  have hcle : (deltaMin Γ).c ≤ Γ.mult - 1 := by omega
  have hmem := (deltaMin Γ).mem_of_c_le hcle
  rw [mem_deltaMin_iff] at hmem
  omega

lemma delta_deltaMin (Γ : NS) : (deltaMin Γ).delta = 1 := by
  classical
  have hm := Γ.mult_pos
  have hm2 := two_le_mult Γ
  unfold Semimodule.delta
  rw [c_deltaMin]
  have hset : (Finset.range Γ.mult).filter (fun n => n ∈ deltaMin Γ) = {0} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hxlt, hxmem⟩
      rw [mem_deltaMin_iff] at hxmem
      omega
    · rintro rfl
      exact ⟨hm, (mem_deltaMin_iff Γ).2 (Or.inl rfl)⟩
  rw [hset, Finset.card_singleton]

/-- The Wilf function `W_Δ(k) = k δ(Δ) - c(Δ)` evaluated at `Δ_min`
is `k - m`. In particular `W_{Δ_min}(k) < 0` for `k < m` and `= 0` at `k = m`. -/
lemma wilf_deltaMin (Γ : NS) (k : ℕ) :
    (k : ℤ) * ((deltaMin Γ).delta : ℤ) - ((deltaMin Γ).c : ℤ) =
      (k : ℤ) - (Γ.mult : ℤ) := by
  rw [delta_deltaMin, c_deltaMin]
  ring

/-- Sharpness of the semimodule threshold: `Δ_min` attains `c = m δ`. -/
lemma threshold_sharp (Γ : NS) :
    (deltaMin Γ).c = Γ.mult * (deltaMin Γ).delta := by
  rw [c_deltaMin, delta_deltaMin, Nat.mul_one]

/-! ## Irreducible elements, embedding dimension and the Wilf number of a semimodule -/

/-- An element `x ∈ Δ` is irreducible (a minimal generator) if it cannot be
written as `y + γ` with `y ∈ Δ` and `γ ∈ Γ`, `γ > 0`. -/
def IsIrreducible (D : Semimodule Γ) (x : ℕ) : Prop :=
  x ∈ D ∧ ∀ y : ℕ, y ∈ D → ∀ γ : ℕ, γ ∈ Γ → 0 < γ → x ≠ y + γ

/-- The finite set of irreducible elements / minimal generators of `Δ`.
It is finite because every nonzero irreducible is a gap of `Γ`. -/
noncomputable def irreducibles (D : Semimodule Γ) : Finset ℕ := by
  classical
  exact insert 0 (Γ.gapsFinset.filter (fun x => D.IsIrreducible x))

lemma mem_irreducibles (D : Semimodule Γ) {x : ℕ} :
    x ∈ D.irreducibles ↔ D.IsIrreducible x := by
  classical
  unfold irreducibles
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with h0 | hgap
    · rw [h0]
      refine ⟨D.mem_zero, ?_⟩
      intro y hy γ hγ hpos hEq
      omega
    · exact (Finset.mem_filter.mp hgap).2
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨?_, hx⟩
      rw [Γ.mem_gapsFinset]
      intro hxΓ
      have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      exact hx.2 0 D.mem_zero x hxΓ hxpos (by omega)

/-- Every element of `Δ` is an irreducible element plus an element of `Γ`. -/
lemma mem_irreducibles_add (D : Semimodule Γ) {x : ℕ} (hx : x ∈ D) :
    ∃ i ∈ D.irreducibles, ∃ γ : ℕ, γ ∈ Γ ∧ x = i + γ := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hirr : D.IsIrreducible x
    · refine ⟨x, (D.mem_irreducibles).2 hirr, 0, Γ.zero_mem, ?_⟩
      omega
    · have hnot : ¬ (∀ y : ℕ, y ∈ D → ∀ γ : ℕ, γ ∈ Γ → 0 < γ → x ≠ y + γ) := by
        intro hprop
        exact hirr ⟨hx, hprop⟩
      push Not at hnot
      rcases hnot with ⟨y, hy, γ, hγ, hγpos, hEq⟩
      have hylt : y < x := by omega
      rcases ih y hylt hy with ⟨i, hi, γ', hγ', hEq'⟩
      refine ⟨i, hi, γ' + γ, ?_, ?_⟩
      · exact Γ.add_mem hγ' hγ
      · omega

lemma mem_iff_exists_irreducible_add (D : Semimodule Γ) {x : ℕ} :
    x ∈ D ↔ ∃ i ∈ D.irreducibles, ∃ γ : ℕ, γ ∈ Γ ∧ x = i + γ := by
  constructor
  · exact D.mem_irreducibles_add
  · rintro ⟨i, hi, γ, hγ, rfl⟩
    exact D.add_mem ((D.mem_irreducibles).1 hi).1 hγ

/-- A nonzero irreducible element is a gap of `Γ`. -/
lemma irreducible_gap (D : Semimodule Γ) {x : ℕ} (hx : x ∈ D.irreducibles) (hx0 : x ≠ 0) :
    x ∉ Γ := by
  have h := (D.mem_irreducibles).1 hx
  intro hxΓ
  have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
  exact h.2 0 D.mem_zero x hxΓ hxpos (by omega)

/-- Distinct irreducibles have difference which is a gap of `Γ`. -/
lemma irreducible_diff_not_mem (D : Semimodule Γ) {x y : ℕ}
    (hx : x ∈ D.irreducibles) (hy : y ∈ D.irreducibles) (hxy : x < y) :
    y - x ∉ Γ := by
  intro hdiff
  have hxmem := ((D.mem_irreducibles).1 hx).1
  have hpos : 0 < y - x := by omega
  have hEq : y = x + (y - x) := by omega
  exact ((D.mem_irreducibles).1 hy).2 x hxmem (y - x) hdiff hpos hEq

/-- Embedding dimension of a semimodule (number of minimal generators, including `0`). -/
noncomputable def eMod (D : Semimodule Γ) : ℕ := D.irreducibles.card

/-- A semimodule is proper if it strictly contains `Γ`
(equivalently, if some element of `Δ` is a gap of `Γ`). -/
def IsProper (D : Semimodule Γ) : Prop := ∃ x : ℕ, x ∈ D ∧ x ∉ Γ

/-- The Wilf number of a semimodule: `W(Δ) = e(Δ) δ(Δ) - c(Δ)`. -/
noncomputable def Wmod (D : Semimodule Γ) : ℤ :=
  (D.eMod : ℤ) * (D.delta : ℤ) - (D.c : ℤ)

lemma proper_iff_nonzero_irreducible (D : Semimodule Γ) :
    D.IsProper ↔ ∃ g ∈ D.irreducibles, g ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hxnotΓ⟩
    rcases D.mem_irreducibles_add hx with ⟨i, hi, γ, hγ, hEq⟩
    by_cases hi0 : i = 0
    · exfalso
      apply hxnotΓ
      rw [hEq, hi0, Nat.zero_add]
      exact hγ
    · exact ⟨i, hi, hi0⟩
  · rintro ⟨g, hg, hg0⟩
    exact ⟨g, ((D.mem_irreducibles).1 hg).1, D.irreducible_gap hg hg0⟩

/-! ## The Frobenius-gap semimodule `Δ_F = Γ ∪ {F}` -/

lemma ns_mem_of_frob_lt (Γ : NS) {n : ℕ} (hn : Γ.frob < n) : n ∈ Γ := by
  by_contra h
  have hle := Γ.le_frob h
  omega

lemma ns_frob_pos (Γ : NS) : 0 < Γ.frob := by
  by_contra h
  have h0 : Γ.frob = 0 := Nat.eq_zero_of_not_pos h
  apply Γ.frob_not_mem
  rw [h0]
  change 0 ∈ Γ.carrier
  exact Γ.zero_mem

/-- `Δ_F = Γ ∪ {F}`, the Frobenius-gap semimodule. -/
noncomputable def frobGapMod (Γ : NS) : Semimodule Γ where
  carrier := {n : ℕ | n ∈ Γ ∨ n = Γ.frob}
  zero_mem := Or.inl Γ.zero_mem
  add_mem := by
    intro x g hx hg
    change x + g ∈ Γ ∨ x + g = Γ.frob
    rcases hx with hxΓ | rfl
    · left
      change x + g ∈ Γ.carrier
      exact Γ.add_mem hxΓ hg
    · by_cases hg0 : g = 0
      · right
        subst hg0
        omega
      · left
        apply ns_mem_of_frob_lt
        have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
        omega

lemma mem_frobGapMod (Γ : NS) {x : ℕ} :
    x ∈ frobGapMod Γ ↔ x ∈ Γ ∨ x = Γ.frob := Iff.rfl

lemma irreducibles_frobGapMod (Γ : NS) :
    (frobGapMod Γ).irreducibles = {0, Γ.frob} := by
  classical
  have hFpos := ns_frob_pos Γ
  ext x
  rw [Semimodule.mem_irreducibles]
  constructor
  · intro hx
    by_contra hnot
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨hx0, hxF⟩
    rcases hx.1 with hxΓ | hxF'
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hEq : x = 0 + x := by omega
      exact hx.2 0 (frobGapMod Γ).mem_zero x hxΓ hxpos hEq
    · exact hxF hxF'
  · intro hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨?_, ?_⟩
      · left
        change 0 ∈ Γ.carrier
        exact Γ.zero_mem
      · intro y hy γ hγ hpos hEq
        omega
    · refine ⟨?_, ?_⟩
      · exact Or.inr rfl
      · intro y hy γ hγ hpos hEq
        rcases hy with hyΓ | hyF
        · apply Γ.frob_not_mem
          rw [hEq]
          change y + γ ∈ Γ.carrier
          exact Γ.add_mem hyΓ hγ
        · omega

lemma eMod_frobGapMod (Γ : NS) : (frobGapMod Γ).eMod = 2 := by
  classical
  have hFpos := ns_frob_pos Γ
  unfold eMod
  rw [irreducibles_frobGapMod]
  rw [Finset.card_pair]
  omega

lemma proper_frobGapMod (Γ : NS) : (frobGapMod Γ).IsProper := by
  refine ⟨Γ.frob, ?_, Γ.frob_not_mem⟩
  right
  rfl

/-! ## The sign of the Frobenius-gap Wilf number and the classification -/

/-- The set of positive elements of `Γ` below the Frobenius number:
`s ∈ Γ`, `1 ≤ s ≤ F`. -/
noncomputable def symSource (Γ : NS) : Finset ℕ :=
  (Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ ∧ 1 ≤ n)

lemma card_symSource_add_genus (Γ : NS) :
    (symSource Γ).card + Γ.genus = Γ.frob := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (Γ.frob + 1)) (p := fun n => n ∈ Γ)
  have hnot : (Finset.range (Γ.frob + 1)).filter (fun n => n ∉ Γ) =
      Γ.gapsFinset := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, Γ.mem_gapsFinset]
    constructor
    · intro h; exact h.2
    · intro hn; exact ⟨Nat.lt_succ_of_le (Γ.le_frob hn), hn⟩
  have hmem : ((Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ)).card +
      Γ.genus = Γ.frob + 1 := by
    have h := hpart
    rw [hnot, Finset.card_range] at h
    simpa [NumericalSemigroup.NS.genus] using h
  have hsymset : (Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ) =
      insert 0 (symSource Γ) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, symSource,
      Finset.mem_filter, Finset.mem_range]
    by_cases hx0 : x = 0
    · subst hx0
      have h0mem : (0 : ℕ) ∈ Γ := by
        change 0 ∈ Γ.carrier
        exact Γ.zero_mem
      simp [h0mem]
    · have hx1 : 1 ≤ x := by omega
      constructor
      · rintro ⟨hxle, hxΓ⟩
        right
        exact ⟨hxle, hxΓ, hx1⟩
      · rintro (rfl | ⟨hxle, hxΓ, _⟩)
        · exact absurd rfl hx0
        · exact ⟨hxle, hxΓ⟩
  have h0not : (0 : ℕ) ∉ symSource Γ := by
    rw [symSource, Finset.mem_filter]
    rintro ⟨_, _, h⟩
    omega
  have hcardins : (insert 0 (symSource Γ)).card = (symSource Γ).card + 1 :=
    Finset.card_insert_of_notMem h0not
  rw [hsymset, hcardins] at hmem
  omega

lemma phi_image_subset_gaps_erase (Γ : NS) :
    (symSource Γ).image (fun s => Γ.frob - s) ⊆ Γ.gapsFinset.erase Γ.frob := by
  classical
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  rw [symSource, Finset.mem_filter, Finset.mem_range] at hs
  rcases hs with ⟨hsrange, hsΓ, hs1⟩
  have hsle : s ≤ Γ.frob := by omega
  rw [Finset.mem_erase, Γ.mem_gapsFinset]
  constructor
  · intro hEq
    omega
  · intro hyΓ
    apply Γ.frob_not_mem
    change Γ.frob ∈ Γ.carrier
    have hsum : s + (Γ.frob - s) = Γ.frob := Nat.add_sub_cancel' hsle
    rw [← hsum]
    exact Γ.add_mem hsΓ hyΓ

lemma phi_image_card (Γ : NS) :
    ((symSource Γ).image (fun s => Γ.frob - s)).card = (symSource Γ).card := by
  classical
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ha' : a ∈ (Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ ∧ 1 ≤ n) := by
    simpa [symSource] using ha
  have hb' : b ∈ (Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ ∧ 1 ≤ n) := by
    simpa [symSource] using hb
  rcases Finset.mem_filter.mp ha' with ⟨harange, _⟩
  rcases Finset.mem_filter.mp hb' with ⟨hbrange, _⟩
  have haF : a ≤ Γ.frob := by
    have := Finset.mem_range.mp harange
    omega
  have hbF : b ≤ Γ.frob := by
    have := Finset.mem_range.mp hbrange
    omega
  dsimp only at hab
  omega

lemma symSource_card_le (Γ : NS) :
    (symSource Γ).card ≤ Γ.genus - 1 := by
  classical
  have hFmem : Γ.frob ∈ Γ.gapsFinset :=
    (Γ.mem_gapsFinset).2 Γ.frob_not_mem
  have herase : (Γ.gapsFinset.erase Γ.frob).card = Γ.genus - 1 := by
    rw [Finset.card_erase_of_mem hFmem]
    rfl
  have hle : ((symSource Γ).image (fun s => Γ.frob - s)).card ≤
      (Γ.gapsFinset.erase Γ.frob).card :=
    Finset.card_le_card (phi_image_subset_gaps_erase Γ)
  rw [phi_image_card, herase] at hle
  exact hle

lemma frob_le_two_genus_sub_one (Γ : NS) :
    Γ.frob ≤ 2 * Γ.genus - 1 := by
  have h1 := card_symSource_add_genus Γ
  have h2 := symSource_card_le Γ
  omega

/-- Genus one forces multiplicity two. -/
lemma genus_one_mult_two (Γ : NS) (hg : Γ.genus = 1) : Γ.mult = 2 := by
  classical
  have hcard : Γ.gapsFinset.card = 1 := hg
  have hFmem : Γ.frob ∈ Γ.gapsFinset := (Γ.mem_gapsFinset).2 Γ.frob_not_mem
  have h1gap : (1 : ℕ) ∈ Γ.gapsFinset := by
    rw [Γ.mem_gapsFinset]
    intro h1
    have hall : ∀ n : ℕ, 1 ≤ n → n ∈ Γ := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simpa using h1
          · have hadd := Γ.add_mem (ih hk) h1
            change k + 1 ∈ Γ.carrier
            exact hadd
    have hFpos : 1 ≤ Γ.frob := by
      by_contra h
      have h0 : Γ.frob = 0 := by omega
      apply Γ.frob_not_mem
      rw [h0]
      change 0 ∈ Γ.carrier
      exact Γ.zero_mem
    exact Γ.frob_not_mem (hall Γ.frob hFpos)
  have hF_eq_one : Γ.frob = 1 := by
    by_contra hne
    have hsub : ({1, Γ.frob} : Finset ℕ) ⊆ Γ.gapsFinset := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1gap
      · exact hFmem
    have hc2 : ({1, Γ.frob} : Finset ℕ).card = 2 := Finset.card_pair (by omega : (1 : ℕ) ≠ Γ.frob)
    have := Finset.card_le_card hsub
    omega
  have htwo_mem : (2 : ℕ) ∈ Γ := by
    by_contra h2not
    have h2gap : (2 : ℕ) ∈ Γ.gapsFinset := (Γ.mem_gapsFinset).2 h2not
    have hsub : ({1, 2} : Finset ℕ) ⊆ Γ.gapsFinset := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1gap
      · exact h2gap
    have hc2 : ({1, 2} : Finset ℕ).card = 2 := by decide
    have := Finset.card_le_card hsub
    omega
  have hmle : Γ.mult ≤ 2 := Γ.mult_le htwo_mem (by norm_num)
  have hmge := two_le_mult Γ
  omega

/-- In the symmetric range `F = 2g - 1` with `g ≥ 2`, one has `m ≤ F`. -/
lemma mult_le_frob_of_symm (Γ : NS) (hg : 2 ≤ Γ.genus)
    (hF : Γ.frob = 2 * Γ.genus - 1) : Γ.mult ≤ Γ.frob := by
  classical
  by_contra hnot
  have hFltm : Γ.frob < Γ.mult := Nat.lt_of_not_ge hnot
  have hsub : Finset.Icc 1 Γ.frob ⊆ Γ.gapsFinset := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Γ.mem_gapsFinset]
    intro hxΓ
    have hxpos : 0 < x := by omega
    have := Γ.mult_le hxΓ hxpos
    omega
  have hcard := Finset.card_le_card hsub
  have hcardI : (Finset.Icc 1 Γ.frob).card = Γ.frob := by
    rw [Nat.card_Icc]
    omega
  rw [hcardI] at hcard
  have hcard' : Γ.frob ≤ Γ.genus := by
    simpa [NumericalSemigroup.NS.genus] using hcard
  omega

/-- The second largest gap `G` of `Γ`, assuming there are at least two gaps. -/
noncomputable def secondGap (Γ : NS)
    (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) : ℕ :=
  (Γ.gapsFinset.erase Γ.frob).max' h

lemma secondGap_mem (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    secondGap Γ h ∈ Γ.gapsFinset.erase Γ.frob :=
  Finset.max'_mem _ h

lemma le_secondGap (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) {x : ℕ}
    (hx : x ∈ Γ.gapsFinset.erase Γ.frob) : x ≤ secondGap Γ h :=
  Finset.le_max' _ x hx

lemma secondGap_gap (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    secondGap Γ h ∉ Γ := by
  have hmem := secondGap_mem Γ h
  exact (Γ.mem_gapsFinset).1 (Finset.mem_of_mem_erase hmem)

lemma secondGap_ne_frob (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    secondGap Γ h ≠ Γ.frob :=
  (Finset.mem_erase.mp (secondGap_mem Γ h)).1

lemma secondGap_lt_frob (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    secondGap Γ h < Γ.frob := by
  have hnotΓ := secondGap_gap Γ h
  have hle := Γ.le_frob hnotΓ
  have hne := secondGap_ne_frob Γ h
  omega

lemma erase_gaps_card (Γ : NS) :
    (Γ.gapsFinset.erase Γ.frob).card = Γ.genus - 1 := by
  have hFmem : Γ.frob ∈ Γ.gapsFinset :=
    (Γ.mem_gapsFinset).2 Γ.frob_not_mem
  rw [Finset.card_erase_of_mem hFmem]
  rfl

lemma erase_gaps_nonempty (Γ : NS) (hg : 2 ≤ Γ.genus) :
    (Γ.gapsFinset.erase Γ.frob).Nonempty := by
  apply Finset.card_pos.mp
  rw [erase_gaps_card]
  omega

lemma c_frobGapMod (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    (frobGapMod Γ).c = secondGap Γ h + 1 := by
  classical
  set G := secondGap Γ h
  have hGmem := secondGap_mem Γ h
  have hGgap : G ∉ Γ := secondGap_gap Γ h
  have hGne : G ≠ Γ.frob := secondGap_ne_frob Γ h
  have hGlt : G < Γ.frob := secondGap_lt_frob Γ h
  have htail : ∀ n : ℕ, G + 1 ≤ n → n ∈ frobGapMod Γ := by
    intro n hn
    rw [mem_frobGapMod]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnΓ, hnF⟩
    have hngap : n ∈ Γ.gapsFinset := (Γ.mem_gapsFinset).2 hnΓ
    have hmemerase : n ∈ Γ.gapsFinset.erase Γ.frob :=
      Finset.mem_erase.mpr ⟨hnF, hngap⟩
    have hnle := le_secondGap Γ h hmemerase
    omega
  have hc_le : (frobGapMod Γ).c ≤ G + 1 :=
    Nat.find_min' (frobGapMod Γ).exists_tail htail
  have hGnot : G ∉ frobGapMod Γ := by
    rw [mem_frobGapMod]
    push Not
    exact ⟨hGgap, hGne⟩
  have hGltc : G < (frobGapMod Γ).c := by
    by_contra hnot
    have hcle : (frobGapMod Γ).c ≤ G := Nat.le_of_not_gt hnot
    exact hGnot ((frobGapMod Γ).mem_of_c_le hcle)
  omega

lemma delta_frobGapMod_aux (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    (frobGapMod Γ).delta + (Γ.genus - 1) = secondGap Γ h + 1 := by
  classical
  set G := secondGap Γ h
  have hGlt : G < Γ.frob := secondGap_lt_frob Γ h
  have hc := c_frobGapMod Γ h
  unfold Semimodule.delta
  rw [hc]
  have hfilt : (Finset.range (G + 1)).filter (fun n => n ∈ frobGapMod Γ) =
      (Finset.range (G + 1)).filter (fun n => n ∈ Γ) := by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_filter.mp hn with ⟨hran, hmem⟩
      have hnlt : n < G + 1 := Finset.mem_range.mp hran
      rw [mem_frobGapMod] at hmem
      refine Finset.mem_filter.mpr ⟨hran, ?_⟩
      rcases hmem with h | h
      · exact h
      · exfalso
        omega
    · intro hn
      rcases Finset.mem_filter.mp hn with ⟨hran, hmem⟩
      exact Finset.mem_filter.mpr ⟨hran, (mem_frobGapMod Γ).2 (Or.inl hmem)⟩
  rw [hfilt]
  have hcomp : (Finset.range (G + 1)).filter (fun n => n ∉ Γ) =
      Γ.gapsFinset.erase Γ.frob := by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_filter.mp hn with ⟨hran, hnnot⟩
      have hnlt : n < G + 1 := Finset.mem_range.mp hran
      have hngap : n ∈ Γ.gapsFinset := (Γ.mem_gapsFinset).2 hnnot
      have hnne : n ≠ Γ.frob := by
        intro hEq
        have : Γ.frob < G + 1 := by omega
        omega
      exact Finset.mem_erase.mpr ⟨hnne, hngap⟩
    · intro hn
      have hnne : n ≠ Γ.frob := (Finset.mem_erase.mp hn).1
      have hngapmem : n ∈ Γ.gapsFinset := (Finset.mem_erase.mp hn).2
      have hnnot : n ∉ Γ := (Γ.mem_gapsFinset).1 hngapmem
      have hnle : n ≤ G := le_secondGap Γ h hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnnot⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (G + 1)) (p := fun n => n ∈ Γ)
  rw [hcomp, erase_gaps_card, Finset.card_range] at hpart
  simpa [G] using hpart

lemma delta_frobGapMod (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    (frobGapMod Γ).delta = secondGap Γ h + 2 - Γ.genus := by
  have hGne := erase_gaps_nonempty
  have hcardpos : 0 < (Γ.gapsFinset.erase Γ.frob).card := Finset.card_pos.mpr h
  have hg2 : 2 ≤ Γ.genus := by
    rw [erase_gaps_card] at hcardpos
    omega
  have hsum := delta_frobGapMod_aux Γ h
  omega

lemma Wmod_frobGapMod (Γ : NS) (h : (Γ.gapsFinset.erase Γ.frob).Nonempty) :
    (frobGapMod Γ).Wmod =
      (secondGap Γ h : ℤ) + 3 - 2 * (Γ.genus : ℤ) := by
  have hsum := delta_frobGapMod_aux Γ h
  have hgle : Γ.genus ≤ secondGap Γ h + 2 := by omega
  unfold Semimodule.Wmod
  rw [eMod_frobGapMod]
  have hcZ : ((frobGapMod Γ).c : ℤ) = (secondGap Γ h : ℤ) + 1 := by
    have hc := c_frobGapMod Γ h
    exact_mod_cast hc
  have hdZ : ((frobGapMod Γ).delta : ℤ) =
      (secondGap Γ h : ℤ) + 2 - (Γ.genus : ℤ) := by
    have hd := delta_frobGapMod Γ h
    rw [hd]
    exact Nat.cast_sub hgle
  rw [hcZ, hdZ]
  ring

lemma symSource_props (Γ : NS) {s : ℕ} (hs : s ∈ symSource Γ) :
    s ∈ Γ ∧ 1 ≤ s ∧ s ≤ Γ.frob := by
  classical
  have hs' : s ∈ (Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ ∧ 1 ≤ n) := by
    simpa [symSource] using hs
  rcases Finset.mem_filter.mp hs' with ⟨hrange, hsΓ, hs1⟩
  have hsle : s ≤ Γ.frob := by
    have := Finset.mem_range.mp hrange
    omega
  exact ⟨hsΓ, hs1, hsle⟩

lemma image_phi_eq_erase_of_symm (Γ : NS) (hg : 2 ≤ Γ.genus)
    (hF : Γ.frob = 2 * Γ.genus - 1) :
    (symSource Γ).image (fun s => Γ.frob - s) = Γ.gapsFinset.erase Γ.frob := by
  apply Finset.eq_of_subset_of_card_le (phi_image_subset_gaps_erase Γ)
  rw [phi_image_card]
  have hsrc := card_symSource_add_genus Γ
  have her := erase_gaps_card Γ
  omega

lemma secondGap_eq_frob_sub_mult_of_symm (Γ : NS) (hg : 2 ≤ Γ.genus)
    (hF : Γ.frob = 2 * Γ.genus - 1) :
    secondGap Γ (erase_gaps_nonempty Γ hg) = Γ.frob - Γ.mult := by
  classical
  set h := erase_gaps_nonempty Γ hg
  set G := secondGap Γ h
  have hmle : Γ.mult ≤ Γ.frob := mult_le_frob_of_symm Γ hg hF
  have hm_ne : Γ.frob - Γ.mult ≠ Γ.frob := by
    have hmpos := Γ.mult_pos
    omega
  have hmem : Γ.frob - Γ.mult ∈ Γ.gapsFinset.erase Γ.frob := by
    rw [Finset.mem_erase, Γ.mem_gapsFinset]
    refine ⟨hm_ne, ?_⟩
    intro hmemΓ
    apply Γ.frob_not_mem
    change Γ.frob ∈ Γ.carrier
    have hsum : Γ.mult + (Γ.frob - Γ.mult) = Γ.frob := Nat.add_sub_cancel' hmle
    rw [← hsum]
    exact Γ.add_mem Γ.mult_mem hmemΓ
  have hle_all : ∀ x ∈ Γ.gapsFinset.erase Γ.frob, x ≤ Γ.frob - Γ.mult := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxne, hxgapmem⟩
    have hxgap : x ∉ Γ := (Γ.mem_gapsFinset).1 hxgapmem
    have hxle : x ≤ Γ.frob := Γ.le_frob hxgap
    have hxlt : x < Γ.frob := by omega
    have himg := image_phi_eq_erase_of_symm Γ hg hF
    have hxI : x ∈ (symSource Γ).image (fun s => Γ.frob - s) := by
      rw [himg]
      exact hx
    rcases Finset.mem_image.mp hxI with ⟨s, hs, hEq⟩
    rcases symSource_props Γ hs with ⟨hsΓ, hs1, hsF⟩
    have hsm : Γ.mult ≤ s := Γ.mult_le hsΓ (by omega)
    omega
  apply le_antisymm
  · exact hle_all G (secondGap_mem Γ h)
  · exact Finset.le_max' _ (Γ.frob - Γ.mult) hmem

lemma Wmod_frobGapMod_symm (Γ : NS) (hg : 2 ≤ Γ.genus)
    (hF : Γ.frob = 2 * Γ.genus - 1) :
    (frobGapMod Γ).Wmod = 2 - (Γ.mult : ℤ) := by
  let h := erase_gaps_nonempty Γ hg
  have hG : secondGap Γ h = Γ.frob - Γ.mult := by
    simpa [h] using secondGap_eq_frob_sub_mult_of_symm Γ hg hF
  have hmle : Γ.mult ≤ Γ.frob := mult_le_frob_of_symm Γ hg hF
  have hW := Wmod_frobGapMod Γ h
  rw [hG] at hW
  have hsubZ : ((Γ.frob - Γ.mult : ℕ) : ℤ) = (Γ.frob : ℤ) - (Γ.mult : ℤ) :=
    Nat.cast_sub hmle
  have hFZ : (Γ.frob : ℤ) = 2 * (Γ.genus : ℤ) - 1 := by
    have := hF
    omega
  rw [hsubZ, hFZ] at hW
  linarith

lemma nonsymm_eq_zero_imp_mult_three (Γ : NS) (hg : 2 ≤ Γ.genus)
    (hFeq : Γ.frob = 2 * Γ.genus - 2)
    (hGeq : secondGap Γ (erase_gaps_nonempty Γ hg) = Γ.frob - 1) :
    Γ.mult = 3 ∧ Γ.frob = 2 := by
  classical
  let h := erase_gaps_nonempty Γ hg
  set F := Γ.frob
  set T := Γ.gapsFinset.erase F
  set S := symSource Γ
  set I := S.image (fun s => F - s)
  have hIsub : I ⊆ T := phi_image_subset_gaps_erase Γ
  have hIcard : I.card = S.card := phi_image_card Γ
  have hScard : S.card + Γ.genus = F := card_symSource_add_genus Γ
  have hTcard : T.card = Γ.genus - 1 := erase_gaps_card Γ
  have hdiffcard : (T \ I).card = 1 := by
    rw [Finset.card_sdiff_of_subset hIsub, hTcard, hIcard]
    omega
  rcases Finset.card_eq_one.mp hdiffcard with ⟨q, hq⟩
  have hqmem : q ∈ T \ I := by
    rw [hq]
    simp
  have hqT : q ∈ T := (Finset.mem_sdiff.mp hqmem).1
  have hqnotI : q ∉ I := (Finset.mem_sdiff.mp hqmem).2
  have hqneF : q ≠ F := (Finset.mem_erase.mp hqT).1
  have hqgapmem : q ∈ Γ.gapsFinset := (Finset.mem_erase.mp hqT).2
  have hqgap : q ∉ Γ := (Γ.mem_gapsFinset).1 hqgapmem
  have hqpos : 0 < q := by
    by_contra hnot
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos hnot
    apply hqgap
    rw [hq0]
    change 0 ∈ Γ.carrier
    exact Γ.zero_mem
  have hqleF : q ≤ F := Γ.le_frob hqgap
  have hqltF : q < F := by omega
  have hFqgap : F - q ∉ Γ := by
    intro hFqΓ
    have hsS : F - q ∈ S := by
      have : F = Γ.frob := rfl
      change F - q ∈ (Finset.range (Γ.frob + 1)).filter (fun n => n ∈ Γ ∧ 1 ≤ n)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hFqΓ, by omega⟩
    apply hqnotI
    exact Finset.mem_image.mpr ⟨F - q, hsS, by omega⟩
  have hFqneF : F - q ≠ F := by omega
  have hFqT : F - q ∈ T := by
    rw [Finset.mem_erase, Γ.mem_gapsFinset]
    exact ⟨hFqneF, hFqgap⟩
  have hFqnotI : F - q ∉ I := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨s, hs, hEq⟩
    rcases symSource_props Γ hs with ⟨hsΓ, hs1, hsF⟩
    have hsq : s = q := by omega
    rw [hsq] at hsΓ
    exact hqgap hsΓ
  have hFqeq : F - q = q := by
    have hmem : F - q ∈ T \ I := Finset.mem_sdiff.mpr ⟨hFqT, hFqnotI⟩
    rw [hq] at hmem
    simpa using hmem
  have hF2q : F = q + q := by omega
  -- Show F = 2 by contradiction
  have hF_is_two : F = 2 := by
    by_contra hFne
    have hFgt2 : 2 < F := by
      have : 0 < q := hqpos
      omega
    have hFm1gap : F - 1 ∉ Γ := by
      have hGgap := secondGap_gap Γ h
      have hGeq' : secondGap Γ h = F - 1 := by simpa [F] using hGeq
      rwa [hGeq'] at hGgap
    have hFm1T : F - 1 ∈ T := by
      rw [Finset.mem_erase, Γ.mem_gapsFinset]
      refine ⟨?_, hFm1gap⟩
      intro hEq
      omega
    have hFm1I : F - 1 ∈ I := by
      by_contra hnot
      have hmem : F - 1 ∈ T \ I := Finset.mem_sdiff.mpr ⟨hFm1T, hnot⟩
      rw [hq] at hmem
      have hEq : F - 1 = q := by simpa using hmem
      omega
    rcases Finset.mem_image.mp hFm1I with ⟨s, hs, hEq⟩
    rcases symSource_props Γ hs with ⟨hsΓ, hs1, hsF⟩
    have hs_eq_one : s = 1 := by omega
    have h1Γ : (1 : ℕ) ∈ Γ := by rw [← hs_eq_one]; exact hsΓ
    have hmle : Γ.mult ≤ 1 := Γ.mult_le h1Γ (by norm_num)
    have hmge := two_le_mult Γ
    omega
  have hF' : Γ.frob = 2 := by simpa [F] using hF_is_two
  constructor
  · -- mult = 3
    have h3mem : (3 : ℕ) ∈ Γ := by
      have hc : Γ.conductor = 3 := by
        unfold NumericalSemigroup.NS.conductor
        rw [hF']
      have h := Γ.conductor_mem
      rwa [hc] at h
    have hmle : Γ.mult ≤ 3 := Γ.mult_le h3mem (by norm_num)
    have h1gap : (1 : ℕ) ∉ Γ := by
      intro h1
      have hmle1 : Γ.mult ≤ 1 := Γ.mult_le h1 (by norm_num)
      have hmge := two_le_mult Γ
      omega
    have h2gap : (2 : ℕ) ∉ Γ := by
      rw [← hF']
      exact Γ.frob_not_mem
    have hmge3 : 3 ≤ Γ.mult := by
      by_contra hnot
      have hm2 := two_le_mult Γ
      have hmle2 : Γ.mult ≤ 2 := by omega
      rcases Nat.lt_or_eq_of_le hmle2 with hlt | hEq
      · omega -- m = ? need m≥2; if m=2 then 2∈Γ contradiction h2gap
      · -- m=2 -> 2∈Γ
        have : (2 : ℕ) ∈ Γ := by
          have h := Γ.mult_mem
          rwa [hEq] at h
        exact h2gap this
    omega
  · exact hF'

lemma cast_two_genus_sub_two (Γ : NS) (hg : 2 ≤ Γ.genus) :
    ((2 * Γ.genus - 2 : ℕ) : ℤ) = 2 * (Γ.genus : ℤ) - 2 := by
  have h : 2 ≤ 2 * Γ.genus := by omega
  rw [Nat.cast_sub h]
  push_cast
  ring

lemma Wmod_frobGapMod_eq_zero_imp_exceptional (Γ : NS)
    (hW0 : (frobGapMod Γ).Wmod = 0) :
    Γ.mult = 2 ∨ (Γ.mult = 3 ∧ Γ.frob = 2) := by
  by_cases hg2 : 2 ≤ Γ.genus
  · let h := erase_gaps_nonempty Γ hg2
    have hW := Wmod_frobGapMod Γ h
    have hFle := frob_le_two_genus_sub_one Γ
    by_cases hsym : Γ.frob = 2 * Γ.genus - 1
    · left
      have hWs := Wmod_frobGapMod_symm Γ hg2 hsym
      have hmZ : (Γ.mult : ℤ) = 2 := by linarith
      exact_mod_cast hmZ
    · right
      have hFle2 : Γ.frob ≤ 2 * Γ.genus - 2 := by omega
      have hGlt := secondGap_lt_frob Γ h
      have hGleF : secondGap Γ h + 1 ≤ Γ.frob := by omega
      have hGZle : (secondGap Γ h : ℤ) + 1 ≤ (Γ.frob : ℤ) := by exact_mod_cast hGleF
      have hFZle : (Γ.frob : ℤ) ≤ 2 * (Γ.genus : ℤ) - 2 := by
        calc (Γ.frob : ℤ) ≤ ((2 * Γ.genus - 2 : ℕ) : ℤ) := by exact_mod_cast hFle2
          _ = 2 * (Γ.genus : ℤ) - 2 := cast_two_genus_sub_two Γ hg2
      have hWval : (secondGap Γ h : ℤ) + 3 - 2 * (Γ.genus : ℤ) = 0 := by linarith
      have hGeqZ : (secondGap Γ h : ℤ) + 1 = (Γ.frob : ℤ) := by linarith
      have hFeqZ : (Γ.frob : ℤ) = 2 * (Γ.genus : ℤ) - 2 := by linarith
      have hGeqNat : secondGap Γ h + 1 = Γ.frob := by exact_mod_cast hGeqZ
      have hFeq : Γ.frob = 2 * Γ.genus - 2 := by
        have hZ : (Γ.frob : ℤ) = ((2 * Γ.genus - 2 : ℕ) : ℤ) := by
          rw [cast_two_genus_sub_two Γ hg2]
          exact hFeqZ
        exact_mod_cast hZ
      have hGeq : secondGap Γ h = Γ.frob - 1 := by omega
      exact nonsymm_eq_zero_imp_mult_three Γ hg2 hFeq hGeq
  · left
    have hgpos : 0 < Γ.genus := Finset.card_pos.mpr Γ.gapsFinset_nonempty
    have hg1 : Γ.genus = 1 := by omega
    exact genus_one_mult_two Γ hg1

theorem frobGapMod_Wmod_neg (Γ : NS)
    (hnot : ¬ (Γ.mult = 2 ∨ (Γ.mult = 3 ∧ Γ.frob = 2))) :
    (frobGapMod Γ).Wmod < 0 := by
  have hg2 : 2 ≤ Γ.genus := by
    by_contra h
    have hgpos : 0 < Γ.genus := Finset.card_pos.mpr Γ.gapsFinset_nonempty
    have hg1 : Γ.genus = 1 := by omega
    exact hnot (Or.inl (genus_one_mult_two Γ hg1))
  let h := erase_gaps_nonempty Γ hg2
  have hFle := frob_le_two_genus_sub_one Γ
  by_cases hsym : Γ.frob = 2 * Γ.genus - 1
  · have hWs := Wmod_frobGapMod_symm Γ hg2 hsym
    have hmge := two_le_mult Γ
    have hmne : Γ.mult ≠ 2 := fun hm => hnot (Or.inl hm)
    have hmgt : 2 < Γ.mult := by omega
    have hmgtZ : (2 : ℤ) < (Γ.mult : ℤ) := by exact_mod_cast hmgt
    linarith
  · have hFle2 : Γ.frob ≤ 2 * Γ.genus - 2 := by omega
    have hW := Wmod_frobGapMod Γ h
    have hGlt := secondGap_lt_frob Γ h
    have hGleF : secondGap Γ h + 1 ≤ Γ.frob := by omega
    have hGZle : (secondGap Γ h : ℤ) + 1 ≤ (Γ.frob : ℤ) := by exact_mod_cast hGleF
    have hFZle : (Γ.frob : ℤ) ≤ 2 * (Γ.genus : ℤ) - 2 := by
      calc (Γ.frob : ℤ) ≤ ((2 * Γ.genus - 2 : ℕ) : ℤ) := by exact_mod_cast hFle2
        _ = 2 * (Γ.genus : ℤ) - 2 := cast_two_genus_sub_two Γ hg2
    have hWle : (frobGapMod Γ).Wmod ≤ 0 := by rw [hW]; linarith
    rcases lt_or_eq_of_le hWle with hlt | heq
    · exact hlt
    · exfalso
      exact hnot (Wmod_frobGapMod_eq_zero_imp_exceptional Γ heq)

lemma mem_of_mult3_frob2 (Γ : NS) (hm : Γ.mult = 3) (hF : Γ.frob = 2) {n : ℕ} :
    n ∈ Γ ↔ n = 0 ∨ 3 ≤ n := by
  constructor
  · intro hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · right
      have hnpos : 0 < n := Nat.pos_of_ne_zero h0
      have hle := Γ.mult_le hn hnpos
      omega
  · rintro (rfl | h3)
    · change 0 ∈ Γ.carrier
      exact Γ.zero_mem
    · have hc : Γ.conductor = 3 := by
        unfold NumericalSemigroup.NS.conductor
        rw [hF]
      have hcl : Γ.conductor ≤ n := by omega
      exact Γ.mem_of_conductor_le hcl


end Semimodule

end Paper28
