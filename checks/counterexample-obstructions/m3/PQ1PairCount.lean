import NumericalSemigroup.AperyDiagram

/-!
# Additive level-9 pair-count obstruction for `p_q = 1`

Formalizes the additive pair-count lemma used in
`results/counterexample-construction-3.md` §15 and
`.ultramath/smxxj5jxq/m3/REPORT.md` §1.3:

At depth `q = 9` (and more generally at any depth `j`), every decomposable
Apéry residue of level `j` is the mod-`m` sum of an unordered pair of
nonzero Apéry residues whose levels sum to `j-1`, `j`, or `j+1`.  Hence
the number of decomposable level-`j` residues is at most the number of
unordered pairs of nonzero residues with level sum in `{j-1, j, j+1}`.

Only standard Mathlib axioms are used.
-/

namespace NumericalSemigroup
namespace PQ1PairCount

open NS

variable {S : NS}

/-! ## Kunz coefficient and levels -/

/-- Finite-division helper: if `x < 2m` then `x / m ≤ 1`. -/
lemma div_le_one_of_lt_two_mul (m x : ℕ) (hm : 0 < m) (hx : x < 2 * m) :
    x / m ≤ 1 := by
  rw [Nat.div_le_iff_le_mul hm]
  omega

/-- If `m ≤ x < 2m` then `x / m = 1`. -/
lemma div_eq_one_of_le_lt_two_mul (m x : ℕ) (hl : m ≤ x) (hx : x < 2 * m) :
    x / m = 1 := by
  exact Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)

/-- The Kunz coefficient `k_r = (w_r - r) / m`. -/
noncomputable def kcoef (S : NS) (r : Fin S.mult) : ℕ :=
  (S.aperyRep r - r.1) / S.mult

/-- The `δ` indicator `δ_r = ⌊(r + ρ)/m⌋ ∈ {0,1}`. -/
noncomputable def del (S : NS) (r : Fin S.mult) : ℕ :=
  (r.1 + S.rho) / S.mult

/-- The level `ℓ_r = ⌊(w_r + ρ)/m⌋ = (w_r + ρ)/m` of an Apéry representative. -/
noncomputable def lev (S : NS) (r : Fin S.mult) : ℕ :=
  (S.aperyRep r + S.rho) / S.mult

lemma le_aperyRep (S : NS) (r : Fin S.mult) : r.1 ≤ S.aperyRep r := by
  by_cases h0 : r.1 = 0
  · omega
  · by_contra h
    have hr : r.1 < S.mult := r.2
    have hlt : S.aperyRep r < S.mult := by omega
    have hzero : S.aperyRep r = 0 :=
      S.eq_zero_of_mem_lt_mult (S.aperyRep_spec r).1 hlt
    have hmod := S.aperyRep_mod r
    rw [hzero, Nat.zero_mod] at hmod
    omega

lemma aperyRep_eq_kcoef (S : NS) (r : Fin S.mult) :
    S.aperyRep r = r.1 + S.mult * kcoef S r := by
  unfold kcoef
  have hle := le_aperyRep S r
  have hmod := S.aperyRep_mod r
  have hdiv := Nat.div_add_mod (S.aperyRep r) S.mult
  rw [hmod] at hdiv
  have hsub : S.aperyRep r - r.1 = S.mult * (S.aperyRep r / S.mult) := by omega
  rw [hsub, Nat.mul_div_cancel_left _ S.mult_pos, Nat.add_comm]
  exact hdiv.symm

lemma aperyRep_zero (S : NS) : S.aperyRep ⟨0, S.mult_pos⟩ = 0 := by
  have hex : 0 ∈ {n : ℕ | n ∈ S ∧ n % S.mult = 0} :=
    ⟨S.zero_mem, by simp⟩
  have hle : S.aperyRep ⟨0, S.mult_pos⟩ ≤ 0 :=
    S.aperyRep_le ⟨0, S.mult_pos⟩ S.zero_mem (by simp)
  omega

lemma del_eq_zero_iff (S : NS) (r : Fin S.mult) :
    del S r = 0 ↔ r.1 + S.rho < S.mult := by
  unfold del
  constructor
  · intro h
    by_contra hge
    push_neg at hge
    have hx : r.1 + S.rho < 2 * S.mult := by
      have := r.2; have := S.rho_lt_mult; omega
    have : (r.1 + S.rho) / S.mult = 1 :=
      div_eq_one_of_le_lt_two_mul S.mult (r.1 + S.rho) hge hx
    omega
  · intro h
    exact Nat.div_eq_of_lt h

lemma del_eq_one_iff (S : NS) (r : Fin S.mult) :
    del S r = 1 ↔ S.mult ≤ r.1 + S.rho := by
  unfold del
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have : (r.1 + S.rho) / S.mult = 0 := Nat.div_eq_of_lt hlt
    omega
  · intro hge
    have hx : r.1 + S.rho < 2 * S.mult := by
      have := r.2; have := S.rho_lt_mult; omega
    exact div_eq_one_of_le_lt_two_mul S.mult (r.1 + S.rho) hge hx

lemma del_le_one (S : NS) (r : Fin S.mult) : del S r ≤ 1 := by
  unfold del
  apply div_le_one_of_lt_two_mul
  · exact S.mult_pos
  · have := r.2; have := S.rho_lt_mult; omega

lemma lev_eq_kcoef_add_del (S : NS) (r : Fin S.mult) :
    lev S r = kcoef S r + del S r := by
  unfold lev del
  calc (S.aperyRep r + S.rho) / S.mult
      = (r.1 + S.mult * kcoef S r + S.rho) / S.mult := by
          rw [aperyRep_eq_kcoef S r]
    _ = ((r.1 + S.rho) + S.mult * kcoef S r) / S.mult := by
          congr 1; omega
    _ = (r.1 + S.rho) / S.mult + kcoef S r :=
          Nat.add_mul_div_left (r.1 + S.rho) (kcoef S r) S.mult_pos
    _ = kcoef S r + (r.1 + S.rho) / S.mult := Nat.add_comm _ _

/-! ## Carry-zone arithmetic for levels -/

/-- Pure arithmetic carry inequality: for `A + B = C + ε m` with `A,B,C < m`,
`ε ≤ 1` and `ρ < m`, the `δ`-indicators satisfy
`|δ_A + δ_B - δ_C - ε| ≤ 1`. -/
lemma delta_carry_arith (m ρ A B C ε : ℕ) (hm : 0 < m) (hρ : ρ < m)
    (hA : A < m) (hB : B < m) (hC : C < m) (hε : ε ≤ 1)
    (hsum : A + B = C + ε * m) :
    (A + ρ) / m + (B + ρ) / m ≤ (C + ρ) / m + ε + 1 ∧
    (C + ρ) / m + ε ≤ (A + ρ) / m + (B + ρ) / m + 1 := by
  have hA2 : A + ρ < 2 * m := by omega
  have hB2 : B + ρ < 2 * m := by omega
  have hC2 : C + ρ < 2 * m := by omega
  have hε01 : ε = 0 ∨ ε = 1 := by omega
  by_cases hAc : A + ρ < m <;> by_cases hBc : B + ρ < m <;>
    by_cases hCc : C + ρ < m
  · have eA : (A + ρ) / m = 0 := Nat.div_eq_of_lt hAc
    have eB : (B + ρ) / m = 0 := Nat.div_eq_of_lt hBc
    have eC : (C + ρ) / m = 0 := Nat.div_eq_of_lt hCc
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 0 := Nat.div_eq_of_lt hAc
    have eB : (B + ρ) / m = 0 := Nat.div_eq_of_lt hBc
    have eC : (C + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (C + ρ) (by omega) hC2
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 0 := Nat.div_eq_of_lt hAc
    have eB : (B + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (B + ρ) (by omega) hB2
    have eC : (C + ρ) / m = 0 := Nat.div_eq_of_lt hCc
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 0 := Nat.div_eq_of_lt hAc
    have eB : (B + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (B + ρ) (by omega) hB2
    have eC : (C + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (C + ρ) (by omega) hC2
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (A + ρ) (by omega) hA2
    have eB : (B + ρ) / m = 0 := Nat.div_eq_of_lt hBc
    have eC : (C + ρ) / m = 0 := Nat.div_eq_of_lt hCc
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (A + ρ) (by omega) hA2
    have eB : (B + ρ) / m = 0 := Nat.div_eq_of_lt hBc
    have eC : (C + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (C + ρ) (by omega) hC2
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (A + ρ) (by omega) hA2
    have eB : (B + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (B + ρ) (by omega) hB2
    have eC : (C + ρ) / m = 0 := Nat.div_eq_of_lt hCc
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega
  · have eA : (A + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (A + ρ) (by omega) hA2
    have eB : (B + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (B + ρ) (by omega) hB2
    have eC : (C + ρ) / m = 1 :=
      div_eq_one_of_le_lt_two_mul m (C + ρ) (by omega) hC2
    rw [eA, eB, eC]
    rcases hε01 with rfl | rfl <;> omega

/-- Level carry inequality for equality decompositions of Apéry elements:
if `w_t = w_i + w_j` with `t ≡ i + j (mod m)`, then
`ℓ_t - 1 ≤ ℓ_i + ℓ_j ≤ ℓ_t + 1`. -/
lemma lev_carry {i j t : Fin S.mult} (ht : t.1 = (i.1 + j.1) % S.mult)
    (hsum : S.aperyRep t = S.aperyRep i + S.aperyRep j) :
    lev S i + lev S j ≤ lev S t + 1 ∧ lev S t ≤ lev S i + lev S j + 1 := by
  have hm : 0 < S.mult := S.mult_pos
  have hρ : S.rho < S.mult := S.rho_lt_mult
  have hA : i.1 < S.mult := i.2
  have hB : j.1 < S.mult := j.2
  have hC : t.1 < S.mult := t.2
  let ε := (i.1 + j.1) / S.mult
  have hε : ε ≤ 1 := by
    have hAB : i.1 + j.1 < 2 * S.mult := by omega
    exact div_le_one_of_lt_two_mul S.mult (i.1 + j.1) hm hAB
  have hεdef : ε = (i.1 + j.1) / S.mult := rfl
  have hAB : i.1 + j.1 = t.1 + ε * S.mult := by
    have hdm := Nat.div_add_mod (i.1 + j.1) S.mult
    rw [← hεdef] at hdm
    have hcomm : ε * S.mult = S.mult * ε := Nat.mul_comm _ _
    rw [ht]
    omega
  -- integer Kunz relation
  have hk : (kcoef S i : ℤ) + kcoef S j + ε = kcoef S t := by
    have h := hsum
    rw [aperyRep_eq_kcoef, aperyRep_eq_kcoef, aperyRep_eq_kcoef] at h
    have hZ : (t.1 : ℤ) + S.mult * kcoef S t =
        (i.1 : ℤ) + S.mult * kcoef S i + ((j.1 : ℤ) + S.mult * kcoef S j) := by
      exact_mod_cast h
    have hABZ : (i.1 : ℤ) + j.1 = t.1 + ε * S.mult := by exact_mod_cast hAB
    have hmZ : (S.mult : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    have hmul : (S.mult : ℤ) * kcoef S t =
        (S.mult : ℤ) * (kcoef S i + kcoef S j + ε) := by
      nlinarith [hZ, hABZ]
    have h' : (kcoef S t : ℤ) = (kcoef S i : ℤ) + kcoef S j + ε := by
      apply mul_left_cancel₀ hmZ
      simpa using hmul
    omega
  have harith := delta_carry_arith S.mult S.rho i.1 j.1 t.1 ε hm hρ hA hB hC hε hAB
  have hdelA : (del S i : ℤ) = ((i.1 + S.rho) / S.mult : ℕ) := by rfl
  have hdelB : (del S j : ℤ) = ((j.1 + S.rho) / S.mult : ℕ) := by rfl
  have hdelC : (del S t : ℤ) = ((t.1 + S.rho) / S.mult : ℕ) := by rfl
  have hdel1 : (del S i : ℤ) + del S j ≤ (del S t : ℤ) + ε + 1 := by
    exact_mod_cast harith.1
  have hdel2 : (del S t : ℤ) + ε ≤ (del S i : ℤ) + del S j + 1 := by
    exact_mod_cast harith.2
  have hlev_i : (lev S i : ℤ) = (kcoef S i : ℤ) + (del S i : ℤ) := by
    exact_mod_cast lev_eq_kcoef_add_del S i
  have hlev_j : (lev S j : ℤ) = (kcoef S j : ℤ) + (del S j : ℤ) := by
    exact_mod_cast lev_eq_kcoef_add_del S j
  have hlev_t : (lev S t : ℤ) = (kcoef S t : ℤ) + (del S t : ℤ) := by
    exact_mod_cast lev_eq_kcoef_add_del S t
  have hZ1 : (lev S i : ℤ) + lev S j ≤ (lev S t : ℤ) + 1 := by linarith
  have hZ2 : (lev S t : ℤ) ≤ (lev S i : ℤ) + lev S j + 1 := by linarith
  constructor
  · exact_mod_cast hZ1
  · exact_mod_cast hZ2


/-! ## Decomposition of a decomposable Apéry element into two Apéry elements -/

/-- If a nonzero Apéry element is not primitive, it is a sum of two nonzero
Apéry elements whose residues sum to its residue modulo `m`. -/
lemma decomp_apery_pair {t : Fin S.mult} (ht0 : t.1 ≠ 0)
    (htnprim : S.aperyRep t ∉ S.primitives) :
    ∃ i j : Fin S.mult, i.1 ≠ 0 ∧ j.1 ≠ 0 ∧
      (i.1 + j.1) % S.mult = t.1 ∧ S.aperyRep i + S.aperyRep j = S.aperyRep t := by
  classical
  set w := S.aperyRep t with hwdef
  have hwS : w ∈ S := (S.aperyRep_spec t).1
  have hwpos : 0 < w := by
    by_contra h0
    have hzero : w = 0 := by omega
    have hmod : w % S.mult = t.1 := by
      rw [hwdef]; exact S.aperyRep_mod t
    rw [hzero, Nat.zero_mod] at hmod
    exact ht0 hmod.symm
  have hwnprim : ¬ S.IsPrimitive w := by
    intro hp
    exact htnprim ((S.mem_primitives).2 hp)
  have hdec : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ w = y + z := by
    by_contra h
    apply hwnprim
    refine ⟨hwS, hwpos, ?_⟩
    intro y z hy hz hypos hzpos heq
    exact h ⟨y, z, hy, hz, hypos, hzpos, heq⟩
  obtain ⟨y, z, hyS, hzS, hypos, hzpos, hw_yz⟩ := hdec
  let i : Fin S.mult := ⟨y % S.mult, Nat.mod_lt y S.mult_pos⟩
  let j : Fin S.mult := ⟨z % S.mult, Nat.mod_lt z S.mult_pos⟩
  have hy_eq := eq_aperyRep_add_mul hyS
  have hz_eq := eq_aperyRep_add_mul hzS
  set a := (y - S.aperyRep i) / S.mult
  set b := (z - S.aperyRep j) / S.mult
  have hyw : y = S.aperyRep i + a * S.mult := hy_eq
  have hzw : z = S.aperyRep j + b * S.mult := hz_eq
  have hsum_eq : w = S.aperyRep i + S.aperyRep j + (a + b) * S.mult := by
    rw [hw_yz, hyw, hzw]
    ring
  have hwijS : S.aperyRep i + S.aperyRep j ∈ S :=
    S.add_mem (S.aperyRep_spec i).1 (S.aperyRep_spec j).1
  have h1 : (S.aperyRep i + S.aperyRep j) % S.mult = (i.1 + j.1) % S.mult := by
    rw [Nat.add_mod, S.aperyRep_mod i, S.aperyRep_mod j]
  have h3 : w % S.mult = (S.aperyRep i + S.aperyRep j) % S.mult := by
    rw [hsum_eq, Nat.add_mul_mod_self_right]
  have hres : (i.1 + j.1) % S.mult = t.1 := by
    rw [← h1, ← h3, S.aperyRep_mod t]
  have hres' : (S.aperyRep i + S.aperyRep j) % S.mult = t.1 := by
    rw [h1, hres]
  have hle : w ≤ S.aperyRep i + S.aperyRep j := S.aperyRep_le t hwijS hres'
  have heqsum : S.aperyRep i + S.aperyRep j = w := by omega
  have hi0 : i.1 ≠ 0 := by
    intro hiz
    have hi_eq : i = ⟨0, S.mult_pos⟩ := by
      apply Fin.ext
      exact hiz
    have hwi0 : S.aperyRep i = 0 := by
      rw [hi_eq]
      exact aperyRep_zero S
    have ha_pos : 0 < a := by
      have haM : 0 < a * S.mult := by
        rw [hyw, hwi0, zero_add] at hypos
        exact hypos
      by_contra h0a
      have ha0 : a = 0 := by omega
      rw [ha0, Nat.zero_mul] at haM
      omega
    have hwj : S.aperyRep j = w := by
      have h := heqsum
      rw [hwi0, zero_add] at h
      exact h
    have hpos : 0 < (a + b) * S.mult := Nat.mul_pos (by omega) S.mult_pos
    omega
  have hj0 : j.1 ≠ 0 := by
    intro hjz
    have hj_eq : j = ⟨0, S.mult_pos⟩ := by
      apply Fin.ext
      exact hjz
    have hwj0 : S.aperyRep j = 0 := by
      rw [hj_eq]
      exact aperyRep_zero S
    have hb_pos : 0 < b := by
      have hbM : 0 < b * S.mult := by
        rw [hzw, hwj0, zero_add] at hzpos
        exact hzpos
      by_contra h0b
      have hb0 : b = 0 := by omega
      rw [hb0, Nat.zero_mul] at hbM
      omega
    have hwi : S.aperyRep i = w := by
      have h := heqsum
      rw [hwj0, add_zero] at h
      exact h
    have hpos : 0 < (a + b) * S.mult := Nat.mul_pos (by omega) S.mult_pos
    omega
  refine ⟨i, j, hi0, hj0, hres, ?_⟩
  exact heqsum.trans hwdef


/-! ## The level-sum pair count -/

/-- Sum of levels over an unordered pair of residues. -/
noncomputable def levsum (S : NS) : Sym2 (Fin S.mult) → ℕ :=
  Sym2.lift ⟨fun i j => lev S i + lev S j, fun i j => Nat.add_comm _ _⟩

lemma levsum_mk (S : NS) (i j : Fin S.mult) :
    levsum S (Sym2.mk i j) = lev S i + lev S j := by
  exact Sym2.lift_mk ⟨fun i j => lev S i + lev S j, fun i j => Nat.add_comm _ _⟩ i j

/-- Unordered pairs of nonzero residues whose levels sum to `8`, `9` or `10`. -/
noncomputable def goodPairs (S : NS) : Finset (Sym2 (Fin S.mult)) :=
  (Finset.univ : Finset (Fin S.mult)).sym2.filter
    (fun z => (∀ r ∈ z, r.1 ≠ 0) ∧ levsum S z ∈ ({8, 9, 10} : Finset ℕ))

/-- Nonzero residues whose Apéry representative lies in level `9` and is not
primitive (i.e. decomposable level-9 Apéry elements). -/
noncomputable def decompLevel9 (S : NS) : Finset (Fin S.mult) :=
  Finset.univ.filter (fun t => t.1 ≠ 0 ∧ lev S t = 9 ∧ S.aperyRep t ∉ S.primitives)

/-- **Additive level-9 pair-count bound.**  The number of decomposable level-9
Apéry elements is at most the number of unordered pairs of nonzero residues
whose levels sum to `8`, `9`, or `10`. -/
theorem card_decompLevel9_le_goodPairs :
    (decompLevel9 S).card ≤ (goodPairs S).card := by
  classical
  have hex : ∀ t ∈ decompLevel9 S, ∃ p : Fin S.mult × Fin S.mult,
      p.1.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧
        (p.1.1 + p.2.1) % S.mult = t.1 ∧
        S.aperyRep p.1 + S.aperyRep p.2 = S.aperyRep t := by
    intro t ht
    rw [decompLevel9, Finset.mem_filter] at ht
    obtain ⟨i, j, hi, hj, hres, hsum⟩ := decomp_apery_pair ht.2.1 ht.2.2.2
    exact ⟨(i, j), hi, hj, hres, hsum⟩
  let φ : Fin S.mult → Sym2 (Fin S.mult) := fun t =>
    if ht : t ∈ decompLevel9 S then
      let p := Classical.choose (hex t ht)
      Sym2.mk p.1 p.2
    else Sym2.diag t
  have hφ_mem : ∀ t ∈ decompLevel9 S, φ t ∈ goodPairs S := by
    intro t ht
    have hspec := Classical.choose_spec (hex t ht)
    obtain ⟨hi0, hj0, hres, hsum⟩ := hspec
    have hlevt : lev S t = 9 := (Finset.mem_filter.mp ht).2.2.1
    have hcarry := lev_carry hres.symm hsum.symm
    have hsumlev :
        lev S (Classical.choose (hex t ht)).1 +
          lev S (Classical.choose (hex t ht)).2 ∈ ({8, 9, 10} : Finset ℕ) := by
      have h1 := hcarry.1
      have h2 := hcarry.2
      rw [hlevt] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [goodPairs, Finset.mem_filter, Finset.mem_sym2_iff]
    dsimp only [φ]
    rw [dif_pos ht]
    refine ⟨by intro r hr; exact Finset.mem_univ r, ?_, ?_⟩
    · intro r hr
      have hmem := Sym2.mem_iff.mp hr
      rcases hmem with h | h
      · rw [h]; exact hi0
      · rw [h]; exact hj0
    · rw [levsum_mk]
      exact hsumlev
  have hφ_inj : Set.InjOn φ (decompLevel9 S : Set (Fin S.mult)) := by
    intro t1 ht1 t2 ht2 heq
    change t1 ∈ decompLevel9 S at ht1
    change t2 ∈ decompLevel9 S at ht2
    have h1 := Classical.choose_spec (hex t1 ht1)
    have h2 := Classical.choose_spec (hex t2 ht2)
    have heq' : Sym2.mk (Classical.choose (hex t1 ht1)).1
          (Classical.choose (hex t1 ht1)).2 =
        Sym2.mk (Classical.choose (hex t2 ht2)).1
          (Classical.choose (hex t2 ht2)).2 := by
      simpa only [φ, dif_pos ht1, dif_pos ht2] using heq
    have hmodEq :
        ((Classical.choose (hex t1 ht1)).1.1 +
            (Classical.choose (hex t1 ht1)).2.1) % S.mult =
          ((Classical.choose (hex t2 ht2)).1.1 +
            (Classical.choose (hex t2 ht2)).2.1) % S.mult := by
      rcases Sym2.eq_iff.mp heq' with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB]
      · rw [hA, hB, Nat.add_comm]
    have ht1mod := h1.2.2.1
    have ht2mod := h2.2.2.1
    apply Fin.ext
    rw [← ht1mod, ← ht2mod, hmodEq]
  have hcard := Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
  simpa using hcard


/-! ## Identification with the level-9 decomposable Apéry set -/

lemma lev_zero (S : NS) : lev S ⟨0, S.mult_pos⟩ = 0 := by
  rw [lev_eq_kcoef_add_del]
  have hk : kcoef S ⟨0, S.mult_pos⟩ = 0 := by
    unfold kcoef
    rw [aperyRep_zero]
    simp
  have hd : del S ⟨0, S.mult_pos⟩ = 0 := by
    rw [del_eq_zero_iff]
    simpa using S.rho_lt_mult
  rw [hk, hd]

lemma lev_eq_nine_iff (hq : S.q = 9) (t : Fin S.mult) :
    lev S t = 9 ↔ S.inLevel 9 (S.aperyRep t) := by
  have hwle : S.aperyRep t ≤ S.frob + S.mult :=
    S.apery_le_frob_add_mult ((S.mem_apery).2 (S.aperyRep_apery t))
  have hc : S.conductor = 9 * S.mult - S.rho := by
    rw [S.conductor_eq_q_mul_sub_rho, hq]
  have hupper : S.aperyRep t + S.rho < 10 * S.mult := by
    have hρ := S.rho_lt_mult
    have hcf : S.conductor = S.frob + 1 := rfl
    omega
  have hiff : 9 ≤ (S.aperyRep t + S.rho) / S.mult ↔
      9 * S.mult ≤ S.aperyRep t + S.rho := by
    rw [Nat.le_div_iff_mul_le S.mult_pos]
  have hdivle : (S.aperyRep t + S.rho) / S.mult ≤ 9 := by
    have : (S.aperyRep t + S.rho) / S.mult < 10 := by
      rw [Nat.div_lt_iff_lt_mul S.mult_pos]
      exact hupper
    omega
  unfold lev
  constructor
  · intro h
    have hge : 9 * S.mult ≤ S.aperyRep t + S.rho := hiff.mp (by omega)
    change 9 * S.mult - S.rho ≤ S.aperyRep t ∧
      S.aperyRep t < (9 + 1) * S.mult - S.rho
    omega
  · intro hin
    have hin' : 9 * S.mult - S.rho ≤ S.aperyRep t ∧
        S.aperyRep t < (9 + 1) * S.mult - S.rho := hin
    have hge : 9 * S.mult ≤ S.aperyRep t + S.rho := by omega
    have hdivge : 9 ≤ (S.aperyRep t + S.rho) / S.mult := hiff.mpr hge
    omega

/-- At depth `q = 9`, `decompLevel9` has cardinality `|X_q \ P| = α_q`. -/
lemma card_decompLevel9_eq_XqMinusP (hq : S.q = 9) :
    (decompLevel9 S).card = (S.XqMinusP).card := by
  classical
  refine Finset.card_bij (fun t _ => S.aperyRep t) ?_ ?_ ?_
  · intro t ht
    rw [decompLevel9, Finset.mem_filter] at ht
    obtain ⟨ht0, htlev, htnp⟩ := ht.2
    change S.aperyRep t ∈ (S.Xlevel S.q).filter (fun y => y ∉ S.primitives)
    rw [Finset.mem_filter]
    refine ⟨?_, htnp⟩
    rw [S.mem_Xlevel]
    refine ⟨(S.mem_apery).2 (S.aperyRep_apery t), ?_⟩
    rw [hq]
    exact (lev_eq_nine_iff hq t).mp htlev
  · intro t1 ht1 t2 ht2 heq
    apply Fin.ext
    rw [← S.aperyRep_mod t1, heq, S.aperyRep_mod t2]
  · intro x hx
    have hx' : x ∈ (S.Xlevel S.q).filter (fun y => y ∉ S.primitives) := hx
    rw [Finset.mem_filter, S.mem_Xlevel] at hx'
    obtain ⟨⟨hxapery, hinlevel⟩, hxnp⟩ := hx'
    let t : Fin S.mult := ⟨x % S.mult, Nat.mod_lt x S.mult_pos⟩
    have ht_eq : S.aperyRep t = x := by
      have h := aperyRep_eq_of_mem_apery hxapery
      simpa [t] using h
    refine ⟨t, ?_, ht_eq⟩
    rw [decompLevel9, Finset.mem_filter]
    refine ⟨Finset.mem_univ t, ?_⟩
    constructor
    · intro ht0
      have hlev0 : lev S t = 0 := by
        have ht0' : t = ⟨0, S.mult_pos⟩ := by
          apply Fin.ext
          exact ht0
        rw [ht0']
        exact lev_zero S
      have hlev9 : lev S t = 9 := by
        apply (lev_eq_nine_iff hq t).mpr
        rwa [ht_eq, ← hq]
      omega
    · constructor
      · apply (lev_eq_nine_iff hq t).mpr
        rwa [ht_eq, ← hq]
      · rwa [ht_eq]

/-- **Level-9 additive pair-count bound** in the report's `α_q` notation:
if `q = 9`, then `α_q = |X_q \ P|` is at most the number of unordered pairs
of nonzero residues whose levels sum to `8`, `9`, or `10`. -/
theorem alpha_q_le_goodPairs (hq : S.q = 9) :
    (S.XqMinusP).card ≤ (goodPairs S).card := by
  rw [← card_decompLevel9_eq_XqMinusP hq]
  exact card_decompLevel9_le_goodPairs

end PQ1PairCount
end NumericalSemigroup
