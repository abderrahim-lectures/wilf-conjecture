import NumericalSemigroup.Q7BridgeCap

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

open scoped BigOperators
open NumericalSemigroup

namespace Q7Bridge

open GeneralProfilesD7

/-! ## Semantic cell list matching the checker cells -/

def semDefaultCell : Paper5Q7Sound.Cell :=
  { isOpen := false, ln := 0, ld := 1, un := 0, ud := 1, mn := 0, md := 1,
    en := 0, ed := 1 }

def semCellAt (i : Nat) : Paper5Q7Sound.Cell :=
  Paper5Q7Sound2.cells24.getD i semDefaultCell

lemma cells24_length : Paper5Q7Sound2.cells24.length = 24 := rfl

lemma semCellAt_mem (i : Nat) (hi : i < 24) :
    semCellAt i ∈ Paper5Q7Sound2.cells24 := by
  unfold semCellAt
  rw [List.getD_eq_getElem _ _ (by rw [cells24_length]; exact hi)]
  exact List.getElem_mem _

lemma semCellAt_eq_getElem (i : Nat) (hi : i < 24) :
    semCellAt i = Paper5Q7Sound2.cells24[i]'(by rw [cells24_length]; exact hi) := by
  unfold semCellAt
  exact List.getD_eq_getElem _ _ (by rw [cells24_length]; exact hi)

lemma semCellAt_compat_table :
    ((List.range 24).all (fun i =>
      let s := semCellAt i
      let q := cellAt i
      (s.isOpen == q.isOpen) && (s.ln == q.ln) && (s.ld == q.ld) &&
        (s.mn == q.mn) && (s.md == q.md) && (s.en == q.en) &&
        (s.ed == q.ed))) = true := by
  decide

lemma semCellAt_compat {i : Nat} (hi : i < 24) :
    (semCellAt i).isOpen = (cellAt i).isOpen ∧
    (semCellAt i).ln = (cellAt i).ln ∧
    (semCellAt i).ld = (cellAt i).ld ∧
    (semCellAt i).mn = (cellAt i).mn ∧
    (semCellAt i).md = (cellAt i).md ∧
    (semCellAt i).en = (cellAt i).en ∧
    (semCellAt i).ed = (cellAt i).ed := by
  have h := List.all_eq_true.mp semCellAt_compat_table i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## Rational floor/ceiling helpers -/

lemma int_ceil_div_nat (a b : Nat) (hb : 0 < b) :
    Int.ceil ((a : ℚ) / (b : ℚ)) = (((a + b - 1) / b : Nat) : ℤ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  let q : Nat := (a + b - 1) / b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hdiv : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 :=
    Nat.div_add_mod (a + b - 1) b
  have hqb : b * q ≤ a + b - 1 := by
    change b * ((a + b - 1) / b) ≤ a + b - 1
    omega
  have hqa : a ≤ b * q := by
    change a ≤ b * ((a + b - 1) / b)
    omega
  have hcast : ((a + b - 1 : Nat) : ℚ) = (a : ℚ) + (b : ℚ) - 1 := by
    have hb1 : 1 ≤ b := hb
    have hsplit : a + b - 1 = a + (b - 1) := by omega
    rw [hsplit, Nat.cast_add, Nat.cast_sub hb1]
    ring
  have hqcast : ((q : ℤ) : ℚ) = (q : ℚ) := by simp
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hbQ]
    rw [hqcast]
    have hqbQ : (q : ℚ) * (b : ℚ) ≤ ((a + b - 1 : Nat) : ℚ) := by
      have h' : ((b * q : Nat) : ℚ) ≤ ((a + b - 1 : Nat) : ℚ) := by
        exact_mod_cast hqb
      rw [Nat.cast_mul] at h'
      linarith
    have : (b : ℚ) = (a : ℚ) + (b : ℚ) - 1 - (a + (b : ℚ) - 1 - (b : ℚ)) := by ring
    nlinarith [hqbQ, hcast]
  · rw [div_le_iff₀ hbQ]
    rw [hqcast]
    have hqaQ : (a : ℚ) ≤ (q : ℚ) * (b : ℚ) := by
      have h' : (a : ℚ) ≤ ((b * q : Nat) : ℚ) := by exact_mod_cast hqa
      rw [Nat.cast_mul] at h'
      linarith
    linarith

lemma int_floor_div_nat (a b : Nat) (hb : 0 < b) :
    Int.floor ((a : ℚ) / (b : ℚ)) = ((a / b : Nat) : ℤ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  let q : Nat := a / b
  have hmod : a % b < b := Nat.mod_lt _ hb
  have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hqb : b * q ≤ a := by
    change b * (a / b) ≤ a
    omega
  have hqa : a < b * (q + 1) := by
    calc a = b * (a / b) + a % b := hdiv.symm
      _ < b * (a / b) + b := Nat.add_lt_add_left hmod _
      _ = b * (a / b + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = b * (q + 1) := rfl
  have hqcast : ((q : ℤ) : ℚ) = (q : ℚ) := by simp
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hbQ]
    rw [hqcast]
    have hqbQ : (q : ℚ) * (b : ℚ) ≤ (a : ℚ) := by
      have h' : ((b * q : Nat) : ℚ) ≤ (a : ℚ) := by exact_mod_cast hqb
      rw [Nat.cast_mul] at h'
      linarith
    linarith
  · rw [div_lt_iff₀ hbQ]
    rw [hqcast]
    have hqaQ : (a : ℚ) < ((q + 1 : Nat) : ℚ) * (b : ℚ) := by
      have h' : ((b * (q + 1) : Nat) : ℚ) > (a : ℚ) := by exact_mod_cast hqa
      rw [Nat.cast_mul] at h'
      linarith
    push_cast at hqaQ ⊢
    linarith

/-! ## Precomputed cell tables and their rational meaning -/

lemma ceilMult_table :
    ((List.range 24).all (fun i =>
      (List.range 6).all (fun k0 =>
        ceilMult (cellAt i) (k0 + 1) ==
          (((k0 + 1) * (cellAt i).mn + (cellAt i).md - 1) / (cellAt i).md)))) = true := by
  decide

lemma ceilMult_spec_nat {i k : Nat} (hi : i < 24) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    ceilMult (cellAt i) k =
      (k * (cellAt i).mn + (cellAt i).md - 1) / (cellAt i).md := by
  have h := List.all_eq_true.mp ceilMult_table i (List.mem_range.mpr hi)
  have hk0 : k - 1 < 6 := by omega
  have h2 := List.all_eq_true.mp h (k - 1) (List.mem_range.mpr hk0)
  have hk : k - 1 + 1 = k := by omega
  simpa [hk] using beq_iff_eq.mp h2

lemma tmaxOff_table :
    ((List.range 24).all (fun i =>
      (List.range 6).all (fun r0 =>
        let r := r0 + 2
        tmaxOff (cellAt i) r ==
          (r - 1 - ((r - 1) * (cellAt i).mn) / (cellAt i).md)))) = true := by
  decide

lemma tmaxOff_spec_nat {i r : Nat} (hi : i < 24) (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    tmaxOff (cellAt i) r =
      r - 1 - ((r - 1) * (cellAt i).mn) / (cellAt i).md := by
  have h := List.all_eq_true.mp tmaxOff_table i (List.mem_range.mpr hi)
  have hr0 : r - 2 < 6 := by omega
  have h2 := List.all_eq_true.mp h (r - 2) (List.mem_range.mpr hr0)
  have hr : r - 2 + 2 = r := by omega
  simpa [hr] using beq_iff_eq.mp h2

lemma semCellAt_md_pos {i : Nat} (hi : i < 24) : 0 < (semCellAt i).md := by
  have h := (semCellAt_compat hi).2.2.2.2.1
  rw [h]
  interval_cases i <;> decide

lemma semCellAt_mn_lt_md {i : Nat} (hi : i < 24) : (semCellAt i).mn < (semCellAt i).md := by
  have h := (semCellAt_compat hi).2.2.2.1
  have h2 := (semCellAt_compat hi).2.2.2.2.1
  rw [h, h2]
  interval_cases i <;> decide

lemma semCellAt_mu_nonneg (i : Nat) : 0 ≤ (semCellAt i).mu := by
  unfold Paper5Q7Sound.Cell.mu
  apply div_nonneg <;> positivity

lemma semCellAt_mu_lt_one {i : Nat} (hi : i < 24) : (semCellAt i).mu < 1 := by
  unfold Paper5Q7Sound.Cell.mu
  have hmd : (0 : ℚ) < ((semCellAt i).md : ℚ) := by
    exact_mod_cast semCellAt_md_pos hi
  rw [div_lt_one hmd]
  exact_mod_cast semCellAt_mn_lt_md hi

lemma semCellAt_mu_eq {i : Nat} (hi : i < 24) :
    (semCellAt i).mu = ((cellAt i).mn : ℚ) / ((cellAt i).md : ℚ) := by
  unfold Paper5Q7Sound.Cell.mu
  rw [(semCellAt_compat hi).2.2.2.1, (semCellAt_compat hi).2.2.2.2.1]


lemma ceilMult_rat_spec {i k : Nat} (hi : i < 24) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    ((ceilMult (cellAt i) k : Nat) : ℤ) =
      Int.ceil ((k : ℚ) * (semCellAt i).mu) := by
  rw [ceilMult_spec_nat hi hk1 hk6]
  rw [semCellAt_mu_eq hi]
  have hmd : 0 < (cellAt i).md := by
    rw [← (semCellAt_compat hi).2.2.2.2.1]
    exact semCellAt_md_pos hi
  rw [show (k : ℚ) * (((cellAt i).mn : ℚ) / ((cellAt i).md : ℚ)) =
      ((k * (cellAt i).mn : Nat) : ℚ) / ((cellAt i).md : ℚ) by push_cast; ring]
  rw [int_ceil_div_nat _ _ hmd]

lemma tmaxOff_rat_spec {i r : Nat} (hi : i < 24) (hr2 : 2 ≤ r) (hr7 : r ≤ 7) :
    ((tmaxOff (cellAt i) r : Nat) : ℤ) =
      (r : ℤ) - 1 - Int.floor (((r - 1 : Nat) : ℚ) * (semCellAt i).mu) := by
  rw [tmaxOff_spec_nat hi hr2 hr7]
  rw [semCellAt_mu_eq hi]
  have hmd : 0 < (cellAt i).md := by
    rw [← (semCellAt_compat hi).2.2.2.2.1]
    exact semCellAt_md_pos hi
  rw [show (((r - 1 : Nat) : ℚ) * (((cellAt i).mn : ℚ) / ((cellAt i).md : ℚ))) =
      ((((r - 1) * (cellAt i).mn : Nat) : ℚ) / ((cellAt i).md : ℚ)) by push_cast; ring]
  rw [int_floor_div_nat _ _ hmd]
  have hcastsub : (((r - 1 - ((r - 1) * (cellAt i).mn) / (cellAt i).md : Nat)) : ℤ) =
      (r : ℤ) - 1 - ((((r - 1) * (cellAt i).mn) / (cellAt i).md : Nat) : ℤ) := by
    have hle : ((r - 1) * (cellAt i).mn) / (cellAt i).md ≤ r - 1 := by
      apply Nat.div_le_of_le_mul
      have hmn : (cellAt i).mn ≤ (cellAt i).md := Nat.le_of_lt (by
        have h := semCellAt_mn_lt_md hi
        rw [(semCellAt_compat hi).2.2.2.1, (semCellAt_compat hi).2.2.2.2.1] at h
        exact h)
      calc (r - 1) * (cellAt i).mn ≤ (r - 1) * (cellAt i).md :=
            Nat.mul_le_mul_left _ hmn
        _ = (cellAt i).md * (r - 1) := Nat.mul_comm _ _
    have : 1 ≤ r := by omega
    have hsub : (r - 1 - ((r - 1) * (cellAt i).mn) / (cellAt i).md : Nat) + 1 =
        r - (((r - 1) * (cellAt i).mn) / (cellAt i).md : Nat) := by omega
    omega
  rw [hcastsub]

lemma sumLev_ge_rOf (τ : Paper5Q7Sound2.TypeIdx) :
    Paper5Q7Sound2.rOf τ ≤ Paper5Q7Sound2.sumLev τ := by
  unfold Paper5Q7Sound2.rOf Paper5Q7Sound2.idxSum Paper5Q7Sound2.sumLev
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [Paper5Q7Sound2.cnt]
  omega

lemma sumLev_eq_rOf_of_n1Of_eq (τ : Paper5Q7Sound2.TypeIdx)
    (h : Paper5Q7Sound2.n1Of τ = Paper5Q7Sound2.rOf τ) :
    Paper5Q7Sound2.sumLev τ = Paper5Q7Sound2.rOf τ := by
  have h' : (τ.1 0 : Nat) = (τ.1 0 : Nat) + (τ.1 1 : Nat) + (τ.1 2 : Nat) +
      (τ.1 3 : Nat) + (τ.1 4 : Nat) := by
    simpa [Paper5Q7Sound2.n1Of, Paper5Q7Sound2.rOf, Paper5Q7Sound2.idxSum,
      Paper5Q7Sound2.cnt, Fin.sum_univ_five] using h
  simp only [Paper5Q7Sound2.sumLev, Fin.sum_univ_five, Paper5Q7Sound2.cnt,
    Paper5Q7Sound2.rOf, Paper5Q7Sound2.idxSum]
  omega

lemma floor_sub_nat_mul_ceil {S k : Nat} {μ : ℚ} (hk : 1 ≤ k) :
    Int.floor ((S : ℚ) - (k : ℚ) * μ) =
      (S : ℤ) - Int.ceil ((k : ℚ) * μ) := by
  rw [Int.floor_eq_iff]
  constructor
  · push_cast
    nlinarith [Int.le_ceil ((k : ℚ) * μ)]
  · push_cast
    have hlt := (Int.ceil_eq_iff (z := Int.ceil ((k : ℚ) * μ))
      (a := (k : ℚ) * μ)).mp rfl |>.1
    nlinarith

lemma rawLo_eq_loOf {i : Nat} {τ : Paper5Q7Sound2.TypeIdx} {raw : Nat × Nat × Nat × Nat}
    (hi : i < 24)
    (hr : raw.1 = Paper5Q7Sound2.rOf τ)
    (hS : raw.2.1 = Paper5Q7Sound2.sumLev τ)
    (hn1 : raw.2.2.1 = Paper5Q7Sound2.n1Of τ) :
    rawLo (cellAt i) raw = Paper5Q7Sound2.loOf (semCellAt i) τ := by
  rcases raw with ⟨r, S, n1, cap⟩
  dsimp only at hr hS hn1
  subst hr; subst hS; subst hn1
  have hr2 : 2 ≤ Paper5Q7Sound2.rOf τ := Paper5Q7Sound2.rOf_ge_two τ
  have hr7 : Paper5Q7Sound2.rOf τ ≤ 7 := Paper5Q7Sound2.rOf_le_seven τ
  have hn1le : Paper5Q7Sound2.n1Of τ ≤ Paper5Q7Sound2.rOf τ :=
    Paper5Q7Sound2.n1Of_le_rOf τ
  have hSge : Paper5Q7Sound2.rOf τ ≤ Paper5Q7Sound2.sumLev τ := sumLev_ge_rOf τ
  have hmu0 : 0 ≤ (semCellAt i).mu := semCellAt_mu_nonneg i
  have hmu1 : (semCellAt i).mu < 1 := semCellAt_mu_lt_one hi
  unfold rawLo Paper5Q7Sound2.loOf
  dsimp only
  by_cases hcase : Paper5Q7Sound2.n1Of τ + 1 ≥ Paper5Q7Sound2.rOf τ
  · -- n1 is r or r-1
    have hn1_eq : Paper5Q7Sound2.n1Of τ = Paper5Q7Sound2.rOf τ ∨
        Paper5Q7Sound2.n1Of τ + 1 = Paper5Q7Sound2.rOf τ := by omega
    rcases hn1_eq with hEq | hEq
    · have hsumr : Paper5Q7Sound2.sumLev τ = Paper5Q7Sound2.rOf τ :=
        sumLev_eq_rOf_of_n1Of_eq τ hEq
      have hfloor : Int.floor ((Paper5Q7Sound2.sumLev τ : ℚ) +
          ((Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1) *
            (semCellAt i).mu) = (Paper5Q7Sound2.rOf τ : ℤ) := by
        have hcoeff : (Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1 = 1 := by
          rw [hEq]; ring
        rw [hcoeff, hsumr]
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      have htmin : (if Paper5Q7Sound2.n1Of τ + 1 ≥ Paper5Q7Sound2.rOf τ
            then Paper5Q7Sound2.sumLev τ
            else Paper5Q7Sound2.sumLev τ -
              ceilMult (cellAt i) (Paper5Q7Sound2.rOf τ - (Paper5Q7Sound2.n1Of τ + 1))) =
          Paper5Q7Sound2.sumLev τ := by rw [if_pos hcase]
      rw [htmin, hfloor]
      have hnonneg : (0 : ℤ) ≤ (Paper5Q7Sound2.rOf τ : ℤ) := by omega
      rw [Int.toNat_natCast]
      have : Paper5Q7Sound2.rOf τ = Paper5Q7Sound2.sumLev τ := hsumr.symm
      rw [this]
      have hr2' : 2 ≤ Paper5Q7Sound2.sumLev τ := by omega
      simp [Nat.max_eq_left hr2']
    · -- n1 = r - 1
      have hcoeff : (Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1 = 0 := by
        have hZ : (Paper5Q7Sound2.n1Of τ : ℤ) - (Paper5Q7Sound2.rOf τ : ℤ) + 1 = 0 := by
          omega
        exact_mod_cast hZ
      have hfloor : Int.floor ((Paper5Q7Sound2.sumLev τ : ℚ) +
          ((Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1) *
            (semCellAt i).mu) = (Paper5Q7Sound2.sumLev τ : ℤ) := by
        rw [hcoeff]; simp
      have htmin : (if Paper5Q7Sound2.n1Of τ + 1 ≥ Paper5Q7Sound2.rOf τ
            then Paper5Q7Sound2.sumLev τ
            else Paper5Q7Sound2.sumLev τ -
              ceilMult (cellAt i) (Paper5Q7Sound2.rOf τ - (Paper5Q7Sound2.n1Of τ + 1))) =
          Paper5Q7Sound2.sumLev τ := by rw [if_pos hcase]
      rw [htmin, hfloor]
      have hnonneg : (0 : ℤ) ≤ (Paper5Q7Sound2.sumLev τ : ℤ) := by omega
      rw [Int.toNat_natCast]
      have hmax : max (Paper5Q7Sound2.rOf τ) (Paper5Q7Sound2.sumLev τ) =
          Paper5Q7Sound2.sumLev τ := Nat.max_eq_right hSge
      rw [Nat.max_eq_left hr2, hmax, if_pos hSge]
  · -- n1 + 1 < r
    have hlt : Paper5Q7Sound2.n1Of τ + 1 < Paper5Q7Sound2.rOf τ := by omega
    let k : Nat := Paper5Q7Sound2.rOf τ - (Paper5Q7Sound2.n1Of τ + 1)
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hk6 : k ≤ 6 := by dsimp only [k]; omega
    have hcoeff : (Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1 =
        -(k : ℚ) := by
      have hkZ : (k : ℤ) = (Paper5Q7Sound2.rOf τ : ℤ) - (Paper5Q7Sound2.n1Of τ : ℤ) - 1 := by
        dsimp only [k]; omega
      have hQ : (k : ℚ) = (Paper5Q7Sound2.rOf τ : ℚ) -
          (Paper5Q7Sound2.n1Of τ : ℚ) - 1 := by exact_mod_cast hkZ
      rw [hQ]; ring
    have hceil := ceilMult_rat_spec hi hk1 hk6
    have hfloor : Int.floor ((Paper5Q7Sound2.sumLev τ : ℚ) +
        ((Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1) *
          (semCellAt i).mu) =
        (Paper5Q7Sound2.sumLev τ : ℤ) - (ceilMult (cellAt i) k : ℤ) := by
      have harg : (Paper5Q7Sound2.sumLev τ : ℚ) +
          ((Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1) *
            (semCellAt i).mu =
          (Paper5Q7Sound2.sumLev τ : ℚ) - (k : ℚ) * (semCellAt i).mu := by
        rw [hcoeff]; ring
      rw [harg, floor_sub_nat_mul_ceil hk1, hceil]
    simp only [if_neg hcase]
    have htoNat : (Int.floor ((Paper5Q7Sound2.sumLev τ : ℚ) +
        ((Paper5Q7Sound2.n1Of τ : ℚ) - (Paper5Q7Sound2.rOf τ : ℚ) + 1) *
          (semCellAt i).mu)).toNat =
        Paper5Q7Sound2.sumLev τ - ceilMult (cellAt i) k := by
      rw [hfloor]
      exact Int.toNat_sub _ _
    rw [htoNat]
    rw [show (Paper5Q7Sound2.rOf τ - (Paper5Q7Sound2.n1Of τ + 1)) = k from rfl]
    have hmax : max (Paper5Q7Sound2.rOf τ) (Paper5Q7Sound2.sumLev τ - ceilMult (cellAt i) k) =
        if Paper5Q7Sound2.rOf τ ≤ Paper5Q7Sound2.sumLev τ - ceilMult (cellAt i) k
        then Paper5Q7Sound2.sumLev τ - ceilMult (cellAt i) k
        else Paper5Q7Sound2.rOf τ := by
      by_cases h : Paper5Q7Sound2.rOf τ ≤ Paper5Q7Sound2.sumLev τ - ceilMult (cellAt i) k
      · rw [if_pos h, Nat.max_eq_right h]
      · rw [if_neg h, Nat.max_eq_left (by omega)]
    rw [Nat.max_eq_left hr2]
    exact hmax.symm

lemma rawHi_eq_hiOf {i : Nat} {τ : Paper5Q7Sound2.TypeIdx} {raw : Nat × Nat × Nat × Nat}
    (hi : i < 24)
    (hr : raw.1 = Paper5Q7Sound2.rOf τ)
    (hS : raw.2.1 = Paper5Q7Sound2.sumLev τ) :
    rawHi (cellAt i) raw = Paper5Q7Sound2.hiOf (semCellAt i) τ := by
  rcases raw with ⟨r, S, n1, cap⟩
  dsimp only at hr hS
  subst hr; subst hS
  have hr2 : 2 ≤ Paper5Q7Sound2.rOf τ := Paper5Q7Sound2.rOf_ge_two τ
  have hr7 : Paper5Q7Sound2.rOf τ ≤ 7 := Paper5Q7Sound2.rOf_le_seven τ
  have hmu0 : 0 ≤ (semCellAt i).mu := semCellAt_mu_nonneg i
  have hmu1 : (semCellAt i).mu < 1 := semCellAt_mu_lt_one hi
  let F : Nat := ((Paper5Q7Sound2.rOf τ - 1) * (cellAt i).mn) / (cellAt i).md
  have hfloor : Int.floor ((((Paper5Q7Sound2.rOf τ - 1 : Nat) : ℚ)) *
      (semCellAt i).mu) = (F : ℤ) := by
    dsimp only [F]
    rw [semCellAt_mu_eq hi]
    have hmd : 0 < (cellAt i).md := by
      rw [← (semCellAt_compat hi).2.2.2.2.1]
      exact semCellAt_md_pos hi
    rw [show (((Paper5Q7Sound2.rOf τ - 1 : Nat) : ℚ) *
        (((cellAt i).mn : ℚ) / ((cellAt i).md : ℚ))) =
        ((((Paper5Q7Sound2.rOf τ - 1) * (cellAt i).mn : Nat) : ℚ) /
          ((cellAt i).md : ℚ)) by push_cast; ring]
    rw [int_floor_div_nat _ _ hmd]
  have hceil : Int.ceil ((Paper5Q7Sound2.sumLev τ : ℚ) +
      (Paper5Q7Sound2.rOf τ : ℚ) -
        ((Paper5Q7Sound2.rOf τ : ℚ) - 1) * (semCellAt i).mu) =
      (Paper5Q7Sound2.sumLev τ : ℤ) + (Paper5Q7Sound2.rOf τ : ℤ) - (F : ℤ) := by
    have hrew : (Paper5Q7Sound2.sumLev τ : ℚ) + (Paper5Q7Sound2.rOf τ : ℚ) -
        ((Paper5Q7Sound2.rOf τ : ℚ) - 1) * (semCellAt i).mu =
        (-(((Paper5Q7Sound2.rOf τ - 1 : Nat) : ℚ) * (semCellAt i).mu)) +
          ((Paper5Q7Sound2.sumLev τ : ℤ) + (Paper5Q7Sound2.rOf τ : ℤ) : ℤ) := by
      have hcast : ((Paper5Q7Sound2.rOf τ - 1 : Nat) : ℚ) =
          (Paper5Q7Sound2.rOf τ : ℚ) - 1 := by
        have h1 : 1 ≤ Paper5Q7Sound2.rOf τ := by omega
        rw [Nat.cast_sub h1]; norm_num
      push_cast
      rw [hcast]
      ring
    rw [hrew, Int.ceil_add_intCast, Int.ceil_neg, hfloor]
    ring
  have htmax : tmaxOff (cellAt i) (Paper5Q7Sound2.rOf τ) =
      Paper5Q7Sound2.rOf τ - 1 - F := by
    dsimp only [F]
    rw [tmaxOff_spec_nat hi hr2 hr7]
  have hnonneg : 0 ≤ (Paper5Q7Sound2.sumLev τ : ℤ) + (Paper5Q7Sound2.rOf τ : ℤ) - (F : ℤ) - 1 := by
    have hFS : F ≤ Paper5Q7Sound2.rOf τ - 1 := by
      dsimp only [F]
      apply Nat.div_le_of_le_mul
      have hmn : (cellAt i).mn ≤ (cellAt i).md := Nat.le_of_lt (by
        have h := semCellAt_mn_lt_md hi
        rw [(semCellAt_compat hi).2.2.2.1, (semCellAt_compat hi).2.2.2.2.1] at h
        exact h)
      calc (Paper5Q7Sound2.rOf τ - 1) * (cellAt i).mn ≤
            (Paper5Q7Sound2.rOf τ - 1) * (cellAt i).md := Nat.mul_le_mul_left _ hmn
        _ = (cellAt i).md * (Paper5Q7Sound2.rOf τ - 1) := Nat.mul_comm _ _
    omega
  have htoNat : (Int.ceil ((Paper5Q7Sound2.sumLev τ : ℚ) +
      (Paper5Q7Sound2.rOf τ : ℚ) -
        ((Paper5Q7Sound2.rOf τ : ℚ) - 1) * (semCellAt i).mu) - 1).toNat =
      Paper5Q7Sound2.sumLev τ + tmaxOff (cellAt i) (Paper5Q7Sound2.rOf τ) := by
    rw [hceil, htmax]
    have hval : (Paper5Q7Sound2.sumLev τ : ℤ) + (Paper5Q7Sound2.rOf τ : ℤ) - (F : ℤ) - 1 =
        ((Paper5Q7Sound2.sumLev τ + (Paper5Q7Sound2.rOf τ - 1 - F) : Nat) : ℤ) := by
      have hFS : F ≤ Paper5Q7Sound2.rOf τ - 1 := by
        dsimp only [F]
        apply Nat.div_le_of_le_mul
        have hmn : (cellAt i).mn ≤ (cellAt i).md := Nat.le_of_lt (by
          have h := semCellAt_mn_lt_md hi
          rw [(semCellAt_compat hi).2.2.2.1, (semCellAt_compat hi).2.2.2.2.1] at h
          exact h)
        calc (Paper5Q7Sound2.rOf τ - 1) * (cellAt i).mn ≤
              (Paper5Q7Sound2.rOf τ - 1) * (cellAt i).md := Nat.mul_le_mul_left _ hmn
          _ = (cellAt i).md * (Paper5Q7Sound2.rOf τ - 1) := Nat.mul_comm _ _
      have h1 : 1 ≤ Paper5Q7Sound2.rOf τ := by omega
      rw [Nat.cast_add, Nat.cast_sub (by omega : F ≤ Paper5Q7Sound2.rOf τ - 1)]
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [hval, Int.toNat_natCast]
  unfold rawHi Paper5Q7Sound2.hiOf
  dsimp only
  rw [htoNat]
  have hmin : min 7 (Paper5Q7Sound2.sumLev τ + tmaxOff (cellAt i) (Paper5Q7Sound2.rOf τ)) =
      if Paper5Q7Sound2.sumLev τ + tmaxOff (cellAt i) (Paper5Q7Sound2.rOf τ) ≤ 7
      then Paper5Q7Sound2.sumLev τ + tmaxOff (cellAt i) (Paper5Q7Sound2.rOf τ) else 7 := by
    by_cases h : Paper5Q7Sound2.sumLev τ + tmaxOff (cellAt i) (Paper5Q7Sound2.rOf τ) ≤ 7
    · rw [if_pos h, Nat.min_eq_right h]
    · rw [if_neg h, Nat.min_eq_left (by omega)]
  exact hmin.symm

end Q7Bridge
