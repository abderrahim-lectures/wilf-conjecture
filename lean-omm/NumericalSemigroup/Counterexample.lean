import NumericalSemigroup.Basic

/-!
# The counterexample `S = <14,22,23> ∪ [56,∞)`

This file constructs the numerical semigroup of the refutation of Conjecture A
inside the library and checks `q = 4`, profile `(3,0,0)`, `W₀ = -1`, `W = 35`.
-/

namespace NumericalSemigroup

open scoped BigOperators

/-- The elements below the conductor `56`. -/
def CounterMemBelow (n : ℕ) : Prop :=
  n = 0 ∨ n = 14 ∨ n = 22 ∨ n = 23 ∨ n = 28 ∨ n = 36 ∨ n = 37 ∨
    n = 42 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 50 ∨ n = 51

lemma counterMemBelow_lt56 {n : ℕ} (h : CounterMemBelow n) : n < 56 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  norm_num

lemma counterMemBelow_ge14 {n : ℕ} (h : CounterMemBelow n) (hpos : 0 < n) : 14 ≤ n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (exfalso; norm_num at hpos; done) | (norm_num; done)

lemma counterMemBelow_closed :
    ∀ x, CounterMemBelow x → ∀ y, CounterMemBelow y →
      CounterMemBelow (x + y) ∨ 56 ≤ x + y := by
  intro x hx y hy
  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
  rcases hy with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] <;>
  first | (left; norm_num [CounterMemBelow]; done) | (right; norm_num; done)

/-- The numerical semigroup `S = <14,22,23> ∪ [56,∞)`. -/
def CounterS : NS where
  carrier := fun n => CounterMemBelow n ∨ 56 ≤ n
  zero_mem := Or.inl (by norm_num [CounterMemBelow])
  add_mem := by
    intro a b ha hb
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · rcases counterMemBelow_closed a ha b hb with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact Or.inr (Nat.le_trans hb (Nat.le_add_left b a))
    · exact Or.inr (Nat.le_trans ha (Nat.le_add_right a b))
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio 56)
    intro n hn
    exact Nat.lt_of_not_ge (fun hge => hn (Or.inr hge))
  exists_gap := by
    refine ⟨55, ?_⟩
    intro h
    rcases h with h | h
    · norm_num [CounterMemBelow] at h
    · norm_num at h

lemma counter_mem_iff (n : ℕ) :
    n ∈ CounterS ↔ CounterMemBelow n ∨ 56 ≤ n := Iff.rfl

lemma counter_ge14 {n : ℕ} (hn : n ∈ CounterS) (hpos : 0 < n) : 14 ≤ n := by
  rcases (counter_mem_iff n).1 hn with h | h
  · exact counterMemBelow_ge14 h hpos
  · exact Nat.le_trans (by norm_num) h

/-- `belowFinset` is the set of elements of `S` below `c = 56`. -/
def belowFinset : Finset ℕ :=
  {0, 14, 22, 23, 28, 36, 37, 42, 44, 45, 46, 50, 51}

lemma mem_belowFinset_iff (n : ℕ) :
    n ∈ belowFinset ↔ CounterMemBelow n := by
  unfold belowFinset CounterMemBelow
  repeat rw [Finset.mem_insert]
  rw [Finset.mem_singleton]

lemma counter_mult_eq : CounterS.mult = 14 := by
  apply le_antisymm
  · apply CounterS.mult_le
    · exact Or.inl (by norm_num [CounterMemBelow])
    · norm_num
  · exact counter_ge14 CounterS.mult_mem CounterS.mult_pos

lemma counter_frob_eq : CounterS.frob = 55 := by
  have hgap : (55 : ℕ) ∉ CounterS := by
    intro h
    rcases (counter_mem_iff 55).1 h with h | h
    · norm_num [CounterMemBelow] at h
    · norm_num at h
  have hbound : ∀ n : ℕ, n ∉ CounterS → n ≤ 55 := by
    intro n hn
    by_contra hle
    have h56 : 56 ≤ n := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hle)
    exact hn (Or.inr h56)
  apply le_antisymm
  · exact hbound CounterS.frob CounterS.frob_not_mem
  · exact CounterS.le_frob hgap

lemma counter_conductor_eq : CounterS.conductor = 56 := by
  unfold NS.conductor
  rw [counter_frob_eq]

lemma counter_L_eq : CounterS.L = belowFinset := by
  ext n
  rw [CounterS.mem_L, counter_conductor_eq, mem_belowFinset_iff]
  constructor
  · intro hnL
    rcases hnL.1 with hmem | htail
    · exact hmem
    · exact absurd hnL.2 (Nat.not_lt_of_ge htail)
  · intro h
    exact ⟨Or.inl h, counterMemBelow_lt56 h⟩

lemma counter_L_card : CounterS.L.card = 13 := by
  rw [counter_L_eq]
  rfl

lemma counter_q_eq : CounterS.q = 4 := by
  unfold NS.q
  rw [counter_conductor_eq, counter_mult_eq]

lemma counter_rho_eq : CounterS.rho = 0 := by
  unfold NS.rho
  rw [counter_q_eq, counter_mult_eq, counter_conductor_eq]

/-! ## Apéry set and primitives of the counterexample -/

def CounterMemApery (n : ℕ) : Prop :=
  n = 0 ∨ n = 22 ∨ n = 23 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 57 ∨
    n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69

def aperyFinset : Finset ℕ :=
  {0, 22, 23, 44, 45, 46, 57, 61, 62, 63, 66, 67, 68, 69}

lemma mem_aperyFinset_iff (n : ℕ) :
    n ∈ aperyFinset ↔ CounterMemApery n := by
  unfold aperyFinset CounterMemApery
  repeat rw [Finset.mem_insert]
  rw [Finset.mem_singleton]

lemma counterMemApery_lt70 {n : ℕ} (h : CounterMemApery n) : n < 70 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  norm_num

lemma counter_isApery_iff (n : ℕ) :
    CounterS.IsApery n ↔ CounterMemApery n := by
  unfold NS.IsApery
  rw [counter_mem_iff, counter_mult_eq, counter_mem_iff (n - 14)]
  by_cases h : n < 70
  · interval_cases n <;>
      norm_num [CounterMemBelow, CounterMemApery]
  · have hge : 70 ≤ n := Nat.le_of_not_gt h
    have hnotA : ¬ ((CounterMemBelow n ∨ 56 ≤ n) ∧
        (n < 14 ∨ ¬ (CounterMemBelow (n - 14) ∨ 56 ≤ n - 14))) := by
      intro ha
      rcases ha.2 with hlt | hnot
      · exact (Nat.not_lt_of_ge (Nat.le_trans (by norm_num) hge)) hlt
      · apply hnot
        right
        exact Nat.le_sub_of_add_le' (Nat.le_trans (by norm_num) hge)
    have hnotM : ¬ CounterMemApery n := by
      intro hm
      exact (Nat.not_lt_of_ge hge) (counterMemApery_lt70 hm)
    constructor
    · intro ha
      exact absurd ha hnotA
    · intro hm
      exact absurd hm hnotM

lemma counter_apery_eq : CounterS.apery = aperyFinset := by
  ext n
  rw [CounterS.mem_apery, counter_isApery_iff, mem_aperyFinset_iff]


def CounterMemDecomp (n : ℕ) : Prop :=
  n = 28 ∨ n = 36 ∨ n = 37 ∨ n = 42 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨
    n = 50 ∨ n = 51 ∨ n = 56 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 64 ∨
    n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69

lemma decomp_witness {n y z : ℕ}
    (hy : CounterMemBelow y) (hz : CounterMemBelow z)
    (hyp : 0 < y) (hzp : 0 < z) (h : n = y + z) :
    ∃ y' z', CounterMemBelow y' ∧ CounterMemBelow z' ∧ 0 < y' ∧ 0 < z' ∧ n = y' + z' :=
  ⟨y, z, hy, hz, hyp, hzp, h⟩

lemma counterMemDecomp_witness {n : ℕ} (h : CounterMemDecomp n) :
    ∃ y z, CounterMemBelow y ∧ CounterMemBelow z ∧ 0 < y ∧ 0 < z ∧ n = y + z := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decomp_witness (y := 14) (z := 14) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 22) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 23) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 28) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 22) (z := 22) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 22) (z := 23) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 23) (z := 23) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 36) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 37) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 42) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 44) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 45) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 46) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 50) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 14) (z := 51) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 22) (z := 44) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 22) (z := 45) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 22) (z := 46) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)
  · exact decomp_witness (y := 23) (z := 46) (by norm_num [CounterMemBelow]) (by norm_num [CounterMemBelow]) (by norm_num) (by norm_num) (by norm_num)

lemma memBelow_add_of_decomp {n : ℕ} (h : CounterMemDecomp n) :
    ∃ y z, CounterMemBelow y ∧ CounterMemBelow z ∧ 0 < y ∧ 0 < z ∧ n = y + z :=
  counterMemDecomp_witness h


def CounterMemPrim (n : ℕ) : Prop :=
  n = 14 ∨ n = 22 ∨ n = 23 ∨ n = 57 ∨ n = 61 ∨ n = 62 ∨ n = 63

lemma counterMemPrim_lt70 {n : ℕ} (h : CounterMemPrim n) : n < 70 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma no_sum_small_primes {y z : ℕ}
    (hy : CounterMemBelow y) (hz : CounterMemBelow z)
    (hyp : 0 < y) (hzp : 0 < z) :
    y + z ≠ 57 ∧ y + z ≠ 61 ∧ y + z ≠ 62 ∧ y + z ≠ 63 := by
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd hyp (Nat.lt_irrefl 0) | exact absurd hzp (Nat.lt_irrefl 0) |
    norm_num

lemma primitive_small {x : ℕ} (hx : x = 14 ∨ x = 22 ∨ x = 23) :
    CounterS.IsPrimitive x := by
  rcases hx with rfl | rfl | rfl
  · refine ⟨Or.inl (by norm_num [CounterMemBelow]), by norm_num, ?_⟩
    intro y z hy hz hyp hzp heq
    have hy14 : 14 ≤ y := counter_ge14 hy hyp
    have hz14 : 14 ≤ z := counter_ge14 hz hzp
    have hsum : 28 ≤ y + z := Nat.le_trans (by norm_num) (Nat.add_le_add hy14 hz14)
    rw [← heq] at hsum
    norm_num at hsum
  · refine ⟨Or.inl (by norm_num [CounterMemBelow]), by norm_num, ?_⟩
    intro y z hy hz hyp hzp heq
    have hy14 : 14 ≤ y := counter_ge14 hy hyp
    have hz14 : 14 ≤ z := counter_ge14 hz hzp
    have hsum : 28 ≤ y + z := Nat.le_trans (by norm_num) (Nat.add_le_add hy14 hz14)
    rw [← heq] at hsum
    norm_num at hsum
  · refine ⟨Or.inl (by norm_num [CounterMemBelow]), by norm_num, ?_⟩
    intro y z hy hz hyp hzp heq
    have hy14 : 14 ≤ y := counter_ge14 hy hyp
    have hz14 : 14 ≤ z := counter_ge14 hz hzp
    have hsum : 28 ≤ y + z := Nat.le_trans (by norm_num) (Nat.add_le_add hy14 hz14)
    rw [← heq] at hsum
    norm_num at hsum

lemma primitive_large_aux {x : ℕ} (hx : x = 57 ∨ x = 61 ∨ x = 62 ∨ x = 63) :
    CounterS.IsPrimitive x := by
  have hxlt70 : x < 70 := by
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hxS : x ∈ CounterS := by
    rcases hx with rfl | rfl | rfl | rfl <;> exact Or.inr (by norm_num)
  have hxpos : 0 < x := by
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨hxS, hxpos, ?_⟩
  intro y z hyS hzS hyp hzp heq
  have hy_lt56 : y < 56 := by
    by_contra hyge
    have h56 : 56 ≤ y := Nat.le_of_not_gt hyge
    have hz14 : 14 ≤ z := counter_ge14 hzS hzp
    have h70 : 70 ≤ y + z :=
      Nat.le_trans (by norm_num) (Nat.add_le_add h56 hz14)
    have h70x : 70 ≤ x := by
      rw [heq]
      exact h70
    exact (Nat.not_lt_of_ge h70x) hxlt70
  have hz_lt56 : z < 56 := by
    by_contra hzge
    have h56 : 56 ≤ z := Nat.le_of_not_gt hzge
    have hy14 : 14 ≤ y := counter_ge14 hyS hyp
    have h70 : 70 ≤ y + z :=
      Nat.le_trans (by norm_num) (Nat.add_le_add hy14 h56)
    have h70x : 70 ≤ x := by
      rw [heq]
      exact h70
    exact (Nat.not_lt_of_ge h70x) hxlt70
  have hyb : CounterMemBelow y := by
    rcases (counter_mem_iff y).1 hyS with h | h
    · exact h
    · exact absurd hy_lt56 (Nat.not_lt_of_ge h)
  have hzb : CounterMemBelow z := by
    rcases (counter_mem_iff z).1 hzS with h | h
    · exact h
    · exact absurd hz_lt56 (Nat.not_lt_of_ge h)
  have hno := no_sum_small_primes hyb hzb hyp hzp
  rcases hx with rfl | rfl | rfl | rfl
  · exact hno.1 heq.symm
  · exact hno.2.1 heq.symm
  · exact hno.2.2.1 heq.symm
  · exact hno.2.2.2 heq.symm

lemma counter_isPrimitive_iff (n : ℕ) :
    CounterS.IsPrimitive n ↔ CounterMemPrim n := by
  by_cases h70 : n < 70
  · constructor
    · intro hp
      by_contra hnot
      have hS : n ∈ CounterS := hp.1
      rw [counter_mem_iff] at hS
      have hdec : CounterMemDecomp n := by
        interval_cases n <;>
          first | (exfalso; exact (Nat.lt_irrefl 0) hp.2.1) |
            (exfalso; norm_num [CounterMemBelow] at hS; done) |
            (exfalso; norm_num [CounterMemPrim] at hnot; done) |
            (norm_num [CounterMemBelow, CounterMemDecomp, CounterMemPrim]; done)
      rcases counterMemDecomp_witness hdec with ⟨y, z, hyb, hzb, hyp, hzp, heq⟩
      exact hp.2.2 y z (Or.inl hyb) (Or.inl hzb) hyp hzp heq
    · intro hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact primitive_small (Or.inl rfl)
      · exact primitive_small (Or.inr (Or.inl rfl))
      · exact primitive_small (Or.inr (Or.inr rfl))
      · exact primitive_large_aux (Or.inl rfl)
      · exact primitive_large_aux (Or.inr (Or.inl rfl))
      · exact primitive_large_aux (Or.inr (Or.inr (Or.inl rfl)))
      · exact primitive_large_aux (Or.inr (Or.inr (Or.inr rfl)))
  · have hge : 70 ≤ n := Nat.le_of_not_gt h70
    have hnotP : ¬ CounterS.IsPrimitive n := by
      intro hp
      have hb := CounterS.primitive_lt_conductor_add_mult hp
      rw [counter_conductor_eq, counter_mult_eq] at hb
      exact (Nat.not_lt_of_ge hge) hb
    have hnotM : ¬ CounterMemPrim n := by
      intro hm
      exact (Nat.not_lt_of_ge hge) (counterMemPrim_lt70 hm)
    exact ⟨fun hp => absurd hp hnotP, fun hm => absurd hm hnotM⟩

def primitivesFinset : Finset ℕ := {14, 22, 23, 57, 61, 62, 63}

lemma mem_primitivesFinset_iff (n : ℕ) :
    n ∈ primitivesFinset ↔ CounterMemPrim n := by
  unfold primitivesFinset CounterMemPrim
  repeat rw [Finset.mem_insert]
  rw [Finset.mem_singleton]

lemma counter_primitives_eq : CounterS.primitives = primitivesFinset := by
  ext n
  rw [CounterS.mem_primitives, counter_isPrimitive_iff, mem_primitivesFinset_iff]


lemma mem_triple_iff (n : ℕ) :
    n ∈ ({14, 22, 23} : Finset ℕ) ↔ n = 14 ∨ n = 22 ∨ n = 23 := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

lemma mem_quad_iff (n : ℕ) :
    n ∈ ({57, 61, 62, 63} : Finset ℕ) ↔ n = 57 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

lemma counter_inLevel_iff (j n : ℕ) :
    CounterS.inLevel j n ↔ j * 14 ≤ n ∧ n < (j + 1) * 14 := by
  unfold NS.inLevel
  rw [counter_mult_eq, counter_rho_eq, Nat.sub_zero, Nat.sub_zero]

lemma counter_Pleft_eq : CounterS.Pleft = {14, 22, 23} := by
  ext n
  rw [CounterS.mem_Pleft, counter_primitives_eq, mem_primitivesFinset_iff,
    counter_conductor_eq, mem_triple_iff]
  constructor
  · intro h
    rcases h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num [CounterMemPrim] at h; done) | (norm_num; done)
  · intro h
    rcases h with rfl | rfl | rfl <;>
    exact ⟨by norm_num [CounterMemPrim], by norm_num⟩

lemma counter_Pleft_card : CounterS.Pleft.card = 3 := by
  rw [counter_Pleft_eq]
  rfl

lemma counter_Plevel_one_eq : CounterS.Plevel 1 = {14, 22, 23} := by
  ext n
  rw [CounterS.mem_Plevel, counter_primitives_eq, mem_primitivesFinset_iff,
    counter_inLevel_iff, mem_triple_iff]
  constructor
  · intro h
    rcases h.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num [CounterMemPrim] at h; done) | (norm_num; done)
  · intro h
    rcases h with rfl | rfl | rfl <;>
    exact ⟨Or.inl (by norm_num [CounterMemBelow]), by norm_num, by norm_num [CounterMemPrim]⟩

lemma counter_Plevel_two_eq : CounterS.Plevel 2 = ∅ := by
  ext n
  rw [CounterS.mem_Plevel, counter_primitives_eq, mem_primitivesFinset_iff,
    counter_inLevel_iff]
  constructor
  · intro h
    rcases h.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at h
  · intro h
    exact absurd h (Finset.notMem_empty n)

lemma counter_Plevel_three_eq : CounterS.Plevel 3 = ∅ := by
  ext n
  rw [CounterS.mem_Plevel, counter_primitives_eq, mem_primitivesFinset_iff,
    counter_inLevel_iff]
  constructor
  · intro h
    rcases h.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at h
  · intro h
    exact absurd h (Finset.notMem_empty n)

lemma counter_Plevel_four_eq : CounterS.Plevel 4 = {57, 61, 62, 63} := by
  ext n
  rw [CounterS.mem_Plevel, counter_primitives_eq, mem_primitivesFinset_iff,
    counter_inLevel_iff, mem_quad_iff]
  constructor
  · intro h
    rcases h.2.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num [CounterMemPrim] at h; done) | (norm_num; done)
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨Or.inr (by norm_num), by norm_num, by norm_num [CounterMemPrim]⟩

lemma counter_p_one : CounterS.p 1 = 3 := by
  unfold NS.p
  rw [counter_Plevel_one_eq]
  rfl

lemma counter_p_two : CounterS.p 2 = 0 := by
  unfold NS.p
  rw [counter_Plevel_two_eq]
  rfl

lemma counter_p_three : CounterS.p 3 = 0 := by
  unfold NS.p
  rw [counter_Plevel_three_eq]
  rfl

lemma counter_p_four : CounterS.p 4 = 4 := by
  unfold NS.p
  rw [counter_Plevel_four_eq]
  rfl


lemma mem_446_iff (n : ℕ) :
    n ∈ ({44, 45, 46} : Finset ℕ) ↔ n = 44 ∨ n = 45 ∨ n = 46 := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

lemma mem_X4list_iff (n : ℕ) :
    n ∈ ({57, 61, 62, 63, 66, 67, 68, 69} : Finset ℕ) ↔
      n = 57 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 := by
  repeat rw [Finset.mem_insert]
  rw [Finset.mem_singleton]

lemma mem_6669_iff (n : ℕ) :
    n ∈ ({66, 67, 68, 69} : Finset ℕ) ↔ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

lemma counter_Xlevel_two_eq : CounterS.Xlevel 2 = ∅ := by
  ext n
  rw [CounterS.mem_Xlevel, counter_apery_eq, mem_aperyFinset_iff, counter_inLevel_iff]
  constructor
  · intro h
    rcases h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at h
  · intro h
    exact absurd h (Finset.notMem_empty n)

lemma counter_Xlevel_three_eq : CounterS.Xlevel 3 = {44, 45, 46} := by
  ext n
  rw [CounterS.mem_Xlevel, counter_apery_eq, mem_aperyFinset_iff, counter_inLevel_iff,
    mem_446_iff]
  constructor
  · intro h
    rcases h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num [CounterMemApery] at h; done) | (norm_num; done)
  · intro h
    rcases h with rfl | rfl | rfl <;>
    exact ⟨by norm_num [CounterMemApery], by norm_num⟩

lemma counter_Xlevel_four_eq :
    CounterS.Xlevel 4 = {57, 61, 62, 63, 66, 67, 68, 69} := by
  ext n
  rw [CounterS.mem_Xlevel, counter_apery_eq, mem_aperyFinset_iff, counter_inLevel_iff,
    mem_X4list_iff]
  constructor
  · intro h
    rcases h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num [CounterMemApery] at h; done) | (norm_num; done)
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num [CounterMemApery], by norm_num⟩

lemma counter_XqMinusP_eq : CounterS.XqMinusP = {66, 67, 68, 69} := by
  ext n
  unfold NS.XqMinusP
  rw [Finset.mem_filter, counter_q_eq, counter_Xlevel_four_eq,
    counter_primitives_eq, mem_primitivesFinset_iff, mem_6669_iff, mem_X4list_iff]
  constructor
  · intro h
    rcases h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exfalso; norm_num [CounterMemPrim] at h; done) | (norm_num; done)
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num [CounterMemPrim]⟩

lemma counter_alpha_two : CounterS.alpha 2 = 0 := by
  unfold NS.alpha
  rw [counter_q_eq]
  have h : (2 : ℕ) < 4 := by norm_num
  rw [if_pos h, counter_Xlevel_two_eq]
  rfl

lemma counter_alpha_three : CounterS.alpha 3 = 3 := by
  unfold NS.alpha
  rw [counter_q_eq]
  have h : (3 : ℕ) < 4 := by norm_num
  rw [if_pos h, counter_Xlevel_three_eq]
  rfl

lemma counter_alpha_four : CounterS.alpha 4 = 4 := by
  unfold NS.alpha
  rw [counter_q_eq]
  have h : ¬ (4 : ℕ) < 4 := by norm_num
  rw [if_neg h]
  rw [if_pos rfl, counter_XqMinusP_eq]
  rfl

lemma counter_dq : CounterS.dq = 10 := by
  have h := CounterS.p_q_add_dq
  rw [counter_q_eq, counter_p_four, counter_mult_eq] at h
  have h14 : (4 : ℕ) + 10 = 14 := by norm_num
  rw [← h14] at h
  exact Nat.add_left_cancel h

lemma counter_embeddingDim_eq : CounterS.embeddingDim = 7 := by
  rw [CounterS.embeddingDim_eq_Pleft_add_pq,
    counter_Pleft_card, counter_q_eq, counter_p_four]

lemma counter_W0_eq : CounterS.W0 = -1 := by
  unfold NS.W0
  rw [counter_Pleft_card, counter_L_card, counter_q_eq, counter_dq, counter_rho_eq]
  norm_num

lemma counter_W_eq : CounterS.W = 35 := by
  unfold NS.W
  rw [counter_embeddingDim_eq, counter_L_card, counter_conductor_eq]
  norm_num

lemma counter_profile_zero :
    CounterS.profile ⟨0, by rw [counter_q_eq]; norm_num⟩ = 3 := by
  unfold NS.profile
  change CounterS.p (0 + 1) = 3
  exact counter_p_one

lemma counter_profile_one :
    CounterS.profile ⟨1, by rw [counter_q_eq]; norm_num⟩ = 0 := by
  unfold NS.profile
  change CounterS.p (1 + 1) = 0
  exact counter_p_two

lemma counter_profile_two :
    CounterS.profile ⟨2, by rw [counter_q_eq]; norm_num⟩ = 0 := by
  unfold NS.profile
  change CounterS.p (2 + 1) = 0
  exact counter_p_three

/-- Complete verification of the counterexample to Conjecture A. -/
theorem counterexample_conjecture_A :
    CounterS.mult = 14 ∧ CounterS.conductor = 56 ∧ CounterS.q = 4 ∧
    CounterS.rho = 0 ∧
    CounterS.profile ⟨0, by rw [counter_q_eq]; norm_num⟩ = 3 ∧
    CounterS.profile ⟨1, by rw [counter_q_eq]; norm_num⟩ = 0 ∧
    CounterS.profile ⟨2, by rw [counter_q_eq]; norm_num⟩ = 0 ∧
    CounterS.p 4 = 4 ∧ CounterS.dq = 10 ∧
    CounterS.alpha 2 = 0 ∧ CounterS.alpha 3 = 3 ∧ CounterS.alpha 4 = 4 ∧
    CounterS.L.card = 13 ∧ CounterS.embeddingDim = 7 ∧
    CounterS.W0 = -1 ∧ CounterS.W = 35 := by
  refine ⟨counter_mult_eq, counter_conductor_eq, counter_q_eq, counter_rho_eq,
    counter_profile_zero, counter_profile_one, counter_profile_two,
    counter_p_four, counter_dq, counter_alpha_two, counter_alpha_three,
    counter_alpha_four, counter_L_card, counter_embeddingDim_eq,
    counter_W0_eq, counter_W_eq⟩

#print axioms counterexample_conjecture_A

end NumericalSemigroup
