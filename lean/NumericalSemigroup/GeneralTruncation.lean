import NumericalSemigroup.Basic
import NumericalSemigroup.Prop45
import NumericalSemigroup.Section5
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.GeneralQ4Reductions

/-!
# Conductor truncation at arbitrary depth (Paper 5, `lem:truncate`, `lem:gaprec`)

For a numerical semigroup `S` of depth `q ≥ 4` with no primitive element in
the last left level `I_{q-1}` (`p_{q-1} = 0`), we construct
`T = (S ∩ [0,c-m)) ∪ [c-m,∞)` as a numerical semigroup (`truncNS`) and prove
all the invariant comparisons of `lem:truncate` and the exact gap recurrence
of `lem:gaprec`.  All proofs are axiom-free (only standard Lean axioms).

The construction uses the carrier predicate `n < c-m → n ∈ S`.  Below the new
conductor `c-m` the two semigroups agree; the new conductor is checked via
`c-m-1 ∉ S` (if `c-m-1 ∈ S`, adding `m` gives `c-1 ∈ S`), and the new top
strip `[c-m,c)` is filled.  Primitives, Apéry elements and levels `j ≤ q-2`
are compared pointwise below `c-m`.  At the top level `I_{q-1}`, the new
Apéry elements not in `S` are exactly the new primitive elements of `T`, so
`X_q(T) \ P(T)` equals the old `X_{q-1}(S)`; this gives `alpha_i(T)=alpha_i(S)`
for `0 ≤ i ≤ q-1`.  Proposition 4.5 (`N2Assembly.dq_eq_sum_alpha` and
`L_card_eq_sum_alpha`) then yields the exact `|L|`, `d_q` and `W_0` differences,
and `Phi_succ` gives the gap recurrence.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace GeneralTruncation

/-- The universal profile bound
`Phi_q(n) = -C(n,3) - sum_{r=4}^{q-1} C(n+r-2,r)`.
This is syntactically the same definition as `ConcentratedTruncation.phi`. -/
noncomputable def Phi (q n : ℕ) : ℤ :=
  -(Nat.choose n 3 : ℤ) -
    ∑ r ∈ Finset.range q,
      if 4 ≤ r then (Nat.choose (n + r - 2) r : ℤ) else 0

/-- Depth recurrence `Phi_{k+1}(n) = Phi_k(n) - C(n+k-2,k)` for `k ≥ 4`. -/
lemma Phi_succ (k n : ℕ) (hk : 4 ≤ k) :
    Phi (k + 1) n = Phi k n - (Nat.choose (n + k - 2) k : ℤ) := by
  simp [Phi, Finset.sum_range_succ, hk]
  ring

/-! ## Carrier and elementary properties -/

/-- Carrier of the conductor truncation `T = (S ∩ [0,c-m)) ∪ [c-m,∞)`.
An element belongs to `T` iff every value below the new conductor `c-m`
already belongs to `S`; values at least `c-m` are automatically included. -/
def truncCarrier (S : NS) : Set ℕ :=
  {n | n < S.conductor - S.mult → n ∈ S}

lemma mem_truncCarrier {S : NS} {n : ℕ} :
    n ∈ truncCarrier S ↔ n < S.conductor - S.mult → n ∈ S := Iff.rfl

/-- Pointwise characterization of the truncation carrier. -/
lemma mem_truncCarrier_iff (S : NS) (n : ℕ) :
    n ∈ truncCarrier S ↔
      (n < S.conductor - S.mult ∧ n ∈ S) ∨
        S.conductor - S.mult ≤ n := by
  constructor
  · intro h
    by_cases hlt : n < S.conductor - S.mult
    · exact Or.inl ⟨hlt, h hlt⟩
    · exact Or.inr (Nat.le_of_not_gt hlt)
  · rintro (⟨hlt, hmem⟩ | hge) hlt'
    · exact hmem
    · omega

/-- The new conductor `c-m` is positive at depth at least two. -/
lemma conductor_sub_mult_pos (S : NS) (hq : 2 ≤ S.q) :
    0 < S.conductor - S.mult := by
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  omega

/-- At depth at least three the old multiplicity lies strictly below the new
conductor `c-m`. -/
lemma mult_lt_conductor_sub_mult (S : NS) (hq : 3 ≤ S.q) :
    S.mult < S.conductor - S.mult := by
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hqm : 3 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  omega


lemma zero_mem_truncCarrier (S : NS) (hq : 2 ≤ S.q) :
    0 ∈ truncCarrier S := by
  have hcut := conductor_sub_mult_pos S hq
  rw [mem_truncCarrier_iff]
  exact Or.inl ⟨hcut, S.zero_mem⟩

lemma truncCarrier_add {S : NS} {a b : ℕ}
    (ha : a ∈ truncCarrier S) (hb : b ∈ truncCarrier S) :
    a + b ∈ truncCarrier S := by
  rw [mem_truncCarrier_iff] at ha hb ⊢
  by_cases hsum : a + b < S.conductor - S.mult
  · have halt : a < S.conductor - S.mult := by omega
    have hblt : b < S.conductor - S.mult := by omega
    have haS : a ∈ S := by
      rcases ha with ⟨_, h⟩ | hge
      · exact h
      · omega
    have hbS : b ∈ S := by
      rcases hb with ⟨_, h⟩ | hge
      · exact h
      · omega
    exact Or.inl ⟨hsum, S.add_mem haS hbS⟩
  · exact Or.inr (Nat.le_of_not_gt hsum)

/-- The predecessor `c-m-1` of the new conductor is always a gap of `S`
(namely `c-1-m`), hence also a gap of the truncation. -/
lemma conductor_sub_mult_sub_one_notMem (S : NS) (hq : 2 ≤ S.q) :
    S.conductor - S.mult - 1 ∉ truncCarrier S := by
  have hcut := conductor_sub_mult_pos S hq
  have hm := S.mult_pos
  have hc2 : 2 ≤ S.conductor := by
    -- `1` is a gap: every positive element of `S` is at least `m ≥ 2`.
    have hm2 := GeneralQ4Reductions.mult_ge_two S
    by_contra h
    have hc1 : S.conductor = 1 := by
      have := S.conductor_pos
      omega
    have h1mem : 1 ∈ S := by
      rw [← hc1]
      exact S.conductor_mem
    have : S.mult ≤ 1 := S.mult_le h1mem (by norm_num)
    omega
  intro h
  rw [mem_truncCarrier_iff] at h
  have hyS : S.conductor - S.mult - 1 ∈ S := by
    rcases h with ⟨_, hS⟩ | hge
    · exact hS
    · omega
  have hstep : (S.conductor - S.mult - 1) + S.mult = S.conductor - 1 := by omega
  have hmem : S.conductor - 1 ∈ S := by
    rw [← hstep]
    exact S.add_mem hyS S.mult_mem
  have hf : S.conductor - 1 = S.frob := by
    unfold NS.conductor
    omega
  rw [hf] at hmem
  exact S.frob_not_mem hmem

/-- The conductor truncation as a numerical semigroup, for depth at least 4. -/
noncomputable def truncNS (S : NS) (hq : 4 ≤ S.q) : NS where
  carrier := truncCarrier S
  zero_mem := zero_mem_truncCarrier S (by omega)
  add_mem := fun {_ _} ha hb => truncCarrier_add ha hb
  finite_compl := by
    have hsub : {n : ℕ | n ∉ truncCarrier S} ⊆ {n : ℕ | n ∉ S} := by
      intro n hn hS
      have hnotge : ¬ (S.conductor - S.mult ≤ n) := by
        intro hge
        exact hn (by rw [mem_truncCarrier_iff]; exact Or.inr hge)
      exact hn (by
        rw [mem_truncCarrier_iff]
        exact Or.inl ⟨Nat.lt_of_not_ge hnotge, hS⟩)
    exact S.finite_compl.subset hsub
  exists_gap :=
    ⟨S.conductor - S.mult - 1,
      conductor_sub_mult_sub_one_notMem S (by omega)⟩

@[simp] lemma mem_truncNS {S : NS} (hq : 4 ≤ S.q) {n : ℕ} :
    n ∈ truncNS S hq ↔ n ∈ truncCarrier S := Iff.rfl

/-- Membership in the truncation, unfolded to the paper's two pieces. -/
lemma mem_truncNS_iff {S : NS} (hq : 4 ≤ S.q) (n : ℕ) :
    n ∈ truncNS S hq ↔
      (n < S.conductor - S.mult ∧ n ∈ S) ∨
        S.conductor - S.mult ≤ n :=
  mem_truncCarrier_iff S n

/-- Below the new conductor `c-m`, the truncation agrees with `S`. -/
lemma truncNS_eq_of_lt {S : NS} (hq : 4 ≤ S.q) {n : ℕ}
    (hn : n < S.conductor - S.mult) :
    (n ∈ truncNS S hq ↔ n ∈ S) := by
  rw [mem_truncNS_iff]
  constructor
  · rintro (⟨_, h⟩ | hge)
    · exact h
    · omega
  · intro h
    exact Or.inl ⟨hn, h⟩

/-- Above the new conductor `c-m`, every integer belongs to the truncation. -/
lemma truncNS_mem_of_cut_le {S : NS} (hq : 4 ≤ S.q) {n : ℕ}
    (hn : S.conductor - S.mult ≤ n) : n ∈ truncNS S hq := by
  rw [mem_truncNS_iff]
  exact Or.inr hn

/-! ## Conductor, multiplicity, depth and `rho` -/

/-- `c-m = (q-1)m - rho` at depth at least two. -/
lemma conductor_sub_mult_eq (S : NS) (hq : 2 ≤ S.q) :
    S.conductor - S.mult = (S.q - 1) * S.mult - S.rho := by
  have hq1 : 1 ≤ S.q := by omega
  have hsum := S.conductor_add_rho
  have hm := S.mult_pos
  have hmul : (S.q - 1) * S.mult + S.mult = S.q * S.mult := by
    calc
      (S.q - 1) * S.mult + S.mult
          = (S.q - 1) * S.mult + 1 * S.mult := by rw [Nat.one_mul]
      _ = ((S.q - 1) + 1) * S.mult := by rw [Nat.add_mul]
      _ = S.q * S.mult := by rw [Nat.sub_add_cancel hq1]
  have hr := S.rho_lt_mult
  omega

lemma truncNS_conductor (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).conductor = S.conductor - S.mult := by
  apply GeneralQ4Reductions.conductor_eq_of_tail
  · exact conductor_sub_mult_pos S (by omega)
  · intro n hn
    exact truncNS_mem_of_cut_le hq hn
  · exact conductor_sub_mult_sub_one_notMem S (by omega)

lemma truncNS_mult (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).mult = S.mult := by
  set T := truncNS S hq
  have hcutpos := conductor_sub_mult_pos S (by omega)
  have hSm_lt : S.mult < S.conductor - S.mult :=
    mult_lt_conductor_sub_mult S (by omega)
  have hmT : S.mult ∈ T :=
    (truncNS_eq_of_lt (S := S) (hq := hq) (n := S.mult) hSm_lt).2 S.mult_mem
  apply le_antisymm
  · exact T.mult_le hmT S.mult_pos
  · have hTm : T.mult ∈ T := T.mult_mem
    have hTpos : 0 < T.mult := T.mult_pos
    by_cases hlt : T.mult < S.conductor - S.mult
    · exact S.mult_le ((truncNS_eq_of_lt hq hlt).1 hTm) hTpos
    · exact le_trans (le_of_lt hSm_lt) (le_of_not_gt hlt)

lemma truncNS_q (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).q = S.q - 1 := by
  rw [show (truncNS S hq).q =
      ((truncNS S hq).conductor + (truncNS S hq).mult - 1) /
        (truncNS S hq).mult from rfl]
  rw [truncNS_conductor, truncNS_mult]
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have hq1 : 2 ≤ S.q := by omega
  have hcm : S.mult ≤ S.conductor := by
    have hqm : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq1
    omega
  have hnum : S.conductor - S.mult + S.mult - 1 = S.conductor - 1 := by
    rw [Nat.sub_add_cancel hcm]
  rw [hnum]
  refine Nat.div_eq_of_lt_le (k := S.q - 1) (n := S.mult)
    (m := S.conductor - 1) ?_ ?_
  · have hmul : (S.q - 1) * S.mult = S.q * S.mult - S.mult := by
      rw [Nat.sub_mul, Nat.one_mul]
    omega
  · have hqeq : (S.q - 1) + 1 = S.q := Nat.sub_add_cancel (by omega : 1 ≤ S.q)
    have hc_le : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
    rw [hqeq]
    omega

lemma truncNS_rho (S : NS) (hq : 4 ≤ S.q) :
    (truncNS S hq).rho = S.rho := by
  rw [show (truncNS S hq).rho =
      ((truncNS S hq).q * (truncNS S hq).mult -
        (truncNS S hq).conductor) from rfl]
  rw [truncNS_q, truncNS_mult, truncNS_conductor]
  have hcut := conductor_sub_mult_eq S (by omega)
  have hq1 : 2 ≤ S.q := by omega
  have hm := S.mult_pos
  have hr := S.rho_lt_mult
  have hmul : S.mult ≤ (S.q - 1) * S.mult := by
    have h1 : 1 ≤ S.q - 1 := by omega
    simpa using Nat.mul_le_mul_right S.mult h1
  have hcutle : S.rho ≤ (S.q - 1) * S.mult :=
    le_trans (Nat.le_of_lt hr) hmul
  rw [hcut]
  exact Nat.sub_sub_self hcutle

/-! ## Primitives, Apéry elements and levels below the new conductor -/

/-- A point strictly below the new conductor `c-m` has the same primitivity
status in `S` and in the truncation `T`. -/
lemma isPrimitive_truncNS_of_lt (S : NS) (hq : 4 ≤ S.q) {x : ℕ}
    (hx : x < S.conductor - S.mult) :
    (truncNS S hq).IsPrimitive x ↔ S.IsPrimitive x := by
  constructor
  · rintro ⟨hxT, hpos, hno⟩
    have hxS : x ∈ S := (truncNS_eq_of_lt hq hx).1 hxT
    refine ⟨hxS, hpos, ?_⟩
    intro y z hy hz hyp hzp heq
    have hyx : y < x := by omega
    have hzx : z < x := by omega
    have hyT : y ∈ truncNS S hq :=
      (truncNS_eq_of_lt (S := S) (hq := hq) (n := y) (lt_trans hyx hx)).2 hy
    have hzT : z ∈ truncNS S hq :=
      (truncNS_eq_of_lt (S := S) (hq := hq) (n := z) (lt_trans hzx hx)).2 hz
    exact hno y z hyT hzT hyp hzp heq
  · rintro ⟨hxS, hpos, hno⟩
    have hxT : x ∈ truncNS S hq :=
      (truncNS_eq_of_lt (S := S) (hq := hq) (n := x) hx).2 hxS
    refine ⟨hxT, hpos, ?_⟩
    intro y z hyT hzT hyp hzp heq
    have hyx : y < x := by omega
    have hzx : z < x := by omega
    have hyS : y ∈ S :=
      (truncNS_eq_of_lt (S := S) (hq := hq) (n := y) (lt_trans hyx hx)).1 hyT
    have hzS : z ∈ S :=
      (truncNS_eq_of_lt (S := S) (hq := hq) (n := z) (lt_trans hzx hx)).1 hzT
    exact hno y z hyS hzS hyp hzp heq

/-- The subtraction `x - m` preserves being below the new conductor. -/
lemma sub_mult_lt_cut (S : NS) (hq : 2 ≤ S.q) {x : ℕ}
    (hx : x < S.conductor - S.mult) :
    x - S.mult < S.conductor - S.mult := by
  by_cases hle : x < S.mult
  · have h0 : x - S.mult = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hle)
    rw [h0]
    exact conductor_sub_mult_pos S hq
  · have hge : S.mult ≤ x := Nat.le_of_not_gt hle
    have hposx : 0 < x := lt_of_lt_of_le S.mult_pos hge
    have hsub : x - S.mult < x := Nat.sub_lt hposx S.mult_pos
    omega

/-- Apéry membership is unchanged below the new conductor. -/
lemma isApery_truncNS_of_lt (S : NS) (hq : 4 ≤ S.q) {x : ℕ}
    (hx : x < S.conductor - S.mult) :
    (truncNS S hq).IsApery x ↔ S.IsApery x := by
  set T := truncNS S hq
  have hmT : T.mult = S.mult := truncNS_mult S hq
  have hxm : x - S.mult < S.conductor - S.mult := sub_mult_lt_cut S (by omega) hx
  constructor
  · rintro ⟨hxT, hcond⟩
    have hxS : x ∈ S := (truncNS_eq_of_lt hq hx).1 hxT
    rw [hmT] at hcond
    refine ⟨hxS, ?_⟩
    rcases hcond with hlt | hnot
    · exact Or.inl hlt
    · exact Or.inr (fun hxmS => hnot ((truncNS_eq_of_lt hq hxm).2 hxmS))
  · rintro ⟨hxS, hcond⟩
    have hxT : x ∈ T := (truncNS_eq_of_lt hq hx).2 hxS
    refine ⟨hxT, ?_⟩
    rw [hmT]
    rcases hcond with hlt | hnot
    · exact Or.inl hlt
    · exact Or.inr (fun hxmT => hnot ((truncNS_eq_of_lt hq hxm).1 hxmT))

/-- The top level `I_{q-1}` of `S` is precisely `[c-m,c)`. -/
lemma inLevel_pred_q_iff (S : NS) (hq : 2 ≤ S.q) {x : ℕ} :
    S.inLevel (S.q - 1) x ↔
      S.conductor - S.mult ≤ x ∧ x < S.conductor := by
  unfold NS.inLevel
  rw [Nat.sub_add_cancel (by omega : 1 ≤ S.q)]
  have hcut := conductor_sub_mult_eq S hq
  have hc := S.conductor_eq_q_mul_sub_rho
  rw [← hcut, ← hc]

/-- Membership in any level `j ≤ q-2` lies strictly below the truncation
conductor `c-m`. -/
lemma inLevel_lt_cut_of_le_q_sub_two (S : NS) (hq : 4 ≤ S.q) {j x : ℕ}
    (hj : j ≤ S.q - 2) (h : S.inLevel j x) :
    x < S.conductor - S.mult := by
  unfold NS.inLevel at h
  have hstep : j + 1 ≤ S.q - 1 := by omega
  have hmul : (j + 1) * S.mult ≤ (S.q - 1) * S.mult :=
    Nat.mul_le_mul_right S.mult hstep
  have hsub : (j + 1) * S.mult - S.rho ≤
      (S.q - 1) * S.mult - S.rho :=
    Nat.sub_le_sub_right hmul S.rho
  have hcut := conductor_sub_mult_eq S (by omega)
  omega

/-- A nonmember of `S` in the top strip `[c-m,c)` is a primitive element of
the truncation where that whole strip is filled. -/
lemma truncNS_isPrimitive_of_top_notMem (S : NS) (hq : 4 ≤ S.q) {x : ℕ}
    (hxge : S.conductor - S.mult ≤ x) (hxlt : x < S.conductor)
    (hxnotS : x ∉ S) :
    (truncNS S hq).IsPrimitive x := by
  set T := truncNS S hq
  have hcutpos := conductor_sub_mult_pos S (by omega)
  have hcpos := S.conductor_pos
  have hcm : S.mult ≤ S.conductor := by omega
  have hcut_add : S.conductor - S.mult + S.mult = S.conductor :=
    Nat.sub_add_cancel hcm
  have hxT : x ∈ T := truncNS_mem_of_cut_le hq hxge
  have hxpos : 0 < x := lt_of_lt_of_le hcutpos hxge
  refine ⟨hxT, hxpos, ?_⟩
  intro y z hyT hzT hyp hzp heq
  have hyge_m : S.mult ≤ y := by
    have := T.mult_le hyT hyp
    rwa [truncNS_mult] at this
  have hzge_m : S.mult ≤ z := by
    have := T.mult_le hzT hzp
    rwa [truncNS_mult] at this
  by_cases hyge_cut : S.conductor - S.mult ≤ y
  · have hsum_ge : S.conductor ≤ y + z := by omega
    omega
  · have hylt : y < S.conductor - S.mult := Nat.lt_of_not_ge hyge_cut
    by_cases hzge_cut : S.conductor - S.mult ≤ z
    · have hsum_ge : S.conductor ≤ y + z := by omega
      omega
    · have hzlt : z < S.conductor - S.mult := Nat.lt_of_not_ge hzge_cut
      have hyS : y ∈ S := (truncNS_eq_of_lt hq hylt).1 hyT
      have hzS : z ∈ S := (truncNS_eq_of_lt hq hzlt).1 hzT
      exact hxnotS (heq ▸ S.add_mem hyS hzS)

/-- Left-primitive elements are preserved by conductor truncation when
`p_{q-1}=0`. -/
lemma truncNS_Pleft (S : NS) (hq : 4 ≤ S.q) (hplast : S.p (S.q - 1) = 0) :
    (truncNS S hq).Pleft = S.Pleft := by
  classical
  ext x
  constructor
  · intro hxT
    have hxT' := ((truncNS S hq).mem_Pleft).1 hxT
    have hxprimT := ((truncNS S hq).mem_primitives).1 hxT'.1
    have hxcT : x < (truncNS S hq).conductor := hxT'.2
    rw [truncNS_conductor] at hxcT
    have hxprimS := (isPrimitive_truncNS_of_lt S hq hxcT).1 hxprimT
    have hcut_lt_c : S.conductor - S.mult < S.conductor :=
      Nat.sub_lt S.conductor_pos S.mult_pos
    exact (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hxprimS, by omega⟩
  · intro hxS
    have hxS' := (S.mem_Pleft).1 hxS
    have hxprimS := (S.mem_primitives).1 hxS'.1
    have hxcS : x < S.conductor := hxS'.2
    have hxltcut : x < S.conductor - S.mult := by
      by_contra hnot
      have hge : S.conductor - S.mult ≤ x := Nat.le_of_not_gt hnot
      have hlev : S.inLevel (S.q - 1) x :=
        (inLevel_pred_q_iff S (by omega)).2 ⟨hge, hxcS⟩
      have hmemP : x ∈ S.Plevel (S.q - 1) :=
        (S.mem_Plevel).2
          ⟨hxprimS.1, hlev, (S.mem_primitives).2 hxprimS⟩
      have hcardpos : 0 < (S.Plevel (S.q - 1)).card :=
        Finset.card_pos.mpr ⟨x, hmemP⟩
      unfold NS.p at hplast
      rw [hplast] at hcardpos
      omega
    have hxprimT := (isPrimitive_truncNS_of_lt S hq hxltcut).2 hxprimS
    have hxcT : x < (truncNS S hq).conductor := by
      rw [truncNS_conductor]
      exact hxltcut
    exact ((truncNS S hq).mem_Pleft).2
      ⟨((truncNS S hq).mem_primitives).2 hxprimT, hxcT⟩

/-- Levels `j ≤ q-2` have the same primitive elements in `S` and `T`. -/
lemma truncNS_Plevel_eq (S : NS) (hq : 4 ≤ S.q) {j : ℕ}
    (hj : j ≤ S.q - 2) :
    (truncNS S hq).Plevel j = S.Plevel j := by
  classical
  set T := truncNS S hq
  ext x
  rw [T.mem_Plevel, S.mem_Plevel]
  constructor
  · rintro ⟨hxT, hlevT, hprimT⟩
    have hlevS : S.inLevel j x := by
      unfold NS.inLevel at hlevT ⊢
      rwa [truncNS_mult, truncNS_rho] at hlevT
    have hxlt := inLevel_lt_cut_of_le_q_sub_two S hq hj hlevS
    have hxS := (truncNS_eq_of_lt hq hxlt).1 hxT
    have hprimT' : (truncNS S hq).IsPrimitive x :=
      ((truncNS S hq).mem_primitives).1 hprimT
    have hprimS := (isPrimitive_truncNS_of_lt S hq hxlt).1 hprimT' 
    exact ⟨hxS, hlevS, (S.mem_primitives).2 hprimS⟩
  · rintro ⟨hxS, hlevS, hprimMem⟩
    have hprimS := (S.mem_primitives).1 hprimMem
    have hxlt := inLevel_lt_cut_of_le_q_sub_two S hq hj hlevS
    have hxT := (truncNS_eq_of_lt hq hxlt).2 hxS
    have hlevT : T.inLevel j x := by
      unfold NS.inLevel at hlevS ⊢
      rwa [truncNS_mult, truncNS_rho]
    have hprimT := (isPrimitive_truncNS_of_lt S hq hxlt).2 hprimS
    exact ⟨hxT, hlevT, (T.mem_primitives).2 hprimT⟩

/-- Profile entries below the last level are unchanged. -/
lemma truncNS_p_eq (S : NS) (hq : 4 ≤ S.q) {j : ℕ}
    (hj : j ≤ S.q - 2) :
    (truncNS S hq).p j = S.p j := by
  unfold NS.p
  rw [truncNS_Plevel_eq S hq hj]

/-- Apéry levels `j ≤ q-2` are unchanged. -/
lemma truncNS_Xlevel_eq (S : NS) (hq : 4 ≤ S.q) {j : ℕ}
    (hj : j ≤ S.q - 2) :
    (truncNS S hq).Xlevel j = S.Xlevel j := by
  classical
  set T := truncNS S hq
  ext x
  rw [T.mem_Xlevel, S.mem_Xlevel]
  constructor
  · rintro ⟨hapT, hlevT⟩
    have hlevS : S.inLevel j x := by
      unfold NS.inLevel at hlevT ⊢
      rwa [truncNS_mult, truncNS_rho] at hlevT
    have hxlt := inLevel_lt_cut_of_le_q_sub_two S hq hj hlevS
    have hapT' : (truncNS S hq).IsApery x :=
      ((truncNS S hq).mem_apery).1 hapT
    have hapS := (isApery_truncNS_of_lt S hq hxlt).1 hapT' 
    exact ⟨(S.mem_apery).2 hapS, hlevS⟩
  · rintro ⟨hapS, hlevS⟩
    have hxlt := inLevel_lt_cut_of_le_q_sub_two S hq hj hlevS
    have hapT := (isApery_truncNS_of_lt S hq hxlt).2 ((S.mem_apery).1 hapS)
    have hlevT : T.inLevel j x := by
      unfold NS.inLevel at hlevS ⊢
      rwa [truncNS_mult, truncNS_rho]
    exact ⟨(T.mem_apery).2 hapT, hlevT⟩

/-- `c-m+m = c` at depth at least two. -/
lemma conductor_sub_mult_add_mult (S : NS) (hq : 2 ≤ S.q) :
    S.conductor - S.mult + S.mult = S.conductor := by
  have hcm : S.mult ≤ S.conductor := by
    have hcutpos := conductor_sub_mult_pos S hq
    omega
  exact Nat.sub_add_cancel hcm

/-- Top decomposable Apéry elements of the truncation are exactly the old
top Apéry elements of `S` (this is the heart of `lem:truncate`). -/
lemma truncNS_XqMinusP_eq_Xlevel_pred (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    (truncNS S hq).XqMinusP = S.Xlevel (S.q - 1) := by
  classical
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have hcutadd := conductor_sub_mult_add_mult S (by omega)
  ext x
  constructor
  · intro hx
    have hx' : x ∈ T.Xlevel T.q ∧ x ∉ T.primitives := by
      unfold NS.XqMinusP at hx
      exact Finset.mem_filter.mp hx
    have hxlT := (T.mem_Xlevel).1 hx'.1
    have hapT := hxlT.1
    have hlevT := hxlT.2
    rw [T.inLevel_q_iff, truncNS_conductor, truncNS_mult] at hlevT
    have hxge : S.conductor - S.mult ≤ x := hlevT.1
    have hxltS : x < S.conductor := by
      have := hlevT.2
      rwa [hcutadd] at this
    have hxS : x ∈ S := by
      by_contra hxnotS
      exact hx'.2 ((T.mem_primitives).2
        (truncNS_isPrimitive_of_top_notMem S hq hxge hxltS hxnotS))
    have hlevS : S.inLevel (S.q - 1) x :=
      (inLevel_pred_q_iff S (by omega)).2 ⟨hxge, hxltS⟩
    have hapS : S.IsApery x := by
      have hapT' := (T.mem_apery).1 hapT
      unfold NS.IsApery at hapT'
      rw [show T.mult = S.mult from truncNS_mult S hq] at hapT'
      refine ⟨hxS, ?_⟩
      rcases hapT'.2 with hlt | hnot
      · exact Or.inl hlt
      · right
        intro hxmS
        have hxm_lt : x - S.mult < S.conductor - S.mult := by
          by_cases hxmcase : x < S.mult
          · have h0 : x - S.mult = 0 :=
              Nat.sub_eq_zero_of_le (Nat.le_of_lt hxmcase)
            rw [h0]
            exact conductor_sub_mult_pos S (by omega)
          · have hge : S.mult ≤ x := Nat.le_of_not_gt hxmcase
            have hposx : 0 < x := lt_of_lt_of_le S.mult_pos hge
            have hsub : x - S.mult < x := Nat.sub_lt hposx S.mult_pos
            omega
        exact hnot ((truncNS_eq_of_lt hq hxm_lt).2 hxmS)
    exact (S.mem_Xlevel).2 ⟨(S.mem_apery).2 hapS, hlevS⟩
  · intro hx
    have hx' := (S.mem_Xlevel).1 hx
    have hapS := hx'.1
    have hapS' := (S.mem_apery).1 hapS
    have hlevS := hx'.2
    have hiler := (inLevel_pred_q_iff S (by omega)).1 hlevS
    rcases hiler with ⟨hxge, hxltS⟩
    have hxTapery : x ∈ T.apery := by
      rw [T.mem_apery]
      unfold NS.IsApery
      refine ⟨truncNS_mem_of_cut_le hq hxge, ?_⟩
      rw [show T.mult = S.mult from truncNS_mult S hq]
      rcases hapS'.2 with hlt | hnot
      · exact Or.inl hlt
      · right
        intro hxmT
        have hxm_lt : x - S.mult < S.conductor - S.mult := by
          by_cases hxmcase : x < S.mult
          · have h0 : x - S.mult = 0 :=
              Nat.sub_eq_zero_of_le (Nat.le_of_lt hxmcase)
            rw [h0]
            exact conductor_sub_mult_pos S (by omega)
          · have hge : S.mult ≤ x := Nat.le_of_not_gt hxmcase
            have hposx : 0 < x := lt_of_lt_of_le S.mult_pos hge
            have hsub : x - S.mult < x := Nat.sub_lt hposx S.mult_pos
            have hcut := conductor_sub_mult_eq S (by omega)
            omega
        exact hnot ((truncNS_eq_of_lt hq hxm_lt).1 hxmT)
    have hlevT : T.inLevel T.q x := by
      rw [T.inLevel_q_iff, truncNS_conductor, truncNS_mult]
      exact ⟨hxge, by rwa [hcutadd]⟩
    have hxTlevel : x ∈ T.Xlevel T.q :=
      (T.mem_Xlevel).2 ⟨hxTapery, hlevT⟩
    have hxnotprimT : x ∉ T.primitives := by
      intro hprimTmem
      have hprimT := (T.mem_primitives).1 hprimTmem
      have hprimS : S.IsPrimitive x := by
        refine ⟨hapS'.1, hprimT.2.1, ?_⟩
        intro y z hy hz hyp hzp heq
        have hyge_m : S.mult ≤ y := S.mult_le hy hyp
        have hzge_m : S.mult ≤ z := S.mult_le hz hzp
        have hylt : y < S.conductor - S.mult := by
          by_contra hnot
          have hygecut : S.conductor - S.mult ≤ y := Nat.le_of_not_gt hnot
          have hsum : S.conductor ≤ y + z := by omega
          omega
        have hzlt : z < S.conductor - S.mult := by
          by_contra hnot
          have hzgecut : S.conductor - S.mult ≤ z := Nat.le_of_not_gt hnot
          have hsum : S.conductor ≤ y + z := by omega
          omega
        have hyT := (truncNS_eq_of_lt hq hylt).2 hy
        have hzT := (truncNS_eq_of_lt hq hzlt).2 hz
        exact hprimT.2.2 y z hyT hzT hyp hzp heq
      have hmemP : x ∈ S.Plevel (S.q - 1) :=
        (S.mem_Plevel).2
          ⟨hapS'.1, hlevS, (S.mem_primitives).2 hprimS⟩
      have hcardpos : 0 < (S.Plevel (S.q - 1)).card :=
        Finset.card_pos.mpr ⟨x, hmemP⟩
      unfold NS.p at hplast
      rw [hplast] at hcardpos
      omega
    unfold NS.XqMinusP
    exact Finset.mem_filter.mpr ⟨hxTlevel, hxnotprimT⟩

/-- All Apéry counts `alpha_i` for `0 ≤ i ≤ q-1` are preserved. -/
lemma truncNS_alpha_eq (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) {i : ℕ} (hi : i ≤ S.q - 1) :
    (truncNS S hq).alpha i = S.alpha i := by
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  by_cases htop : i = S.q - 1
  · subst i
    have hTalpha : T.alpha (S.q - 1) = T.XqMinusP.card := by
      unfold NS.alpha
      rw [hTq]
      simp
    have hSalpha : S.alpha (S.q - 1) = (S.Xlevel (S.q - 1)).card := by
      unfold NS.alpha
      rw [ite_eq_left (by omega : S.q - 1 < S.q)]
    rw [hTalpha, hSalpha, truncNS_XqMinusP_eq_Xlevel_pred S hq hplast]
  · have hi_lt : i ≤ S.q - 2 := by omega
    have hTalpha : T.alpha i = (T.Xlevel i).card := by
      have hiltT : i < T.q := by omega
      unfold NS.alpha
      rw [ite_eq_left hiltT]
    have hSalpha : S.alpha i = (S.Xlevel i).card := by
      unfold NS.alpha
      rw [ite_eq_left (by omega : i < S.q)]
    rw [hTalpha, hSalpha, truncNS_Xlevel_eq S hq hi_lt]

/-! ## Arithmetic consequences: `|L|`, `d_q`, `W_0` and the gap recurrence -/

/-- Exact difference of left-part cardinalities under truncation:
`|L(S)| - |L(T)| = sum_{i=0}^{q-1} alpha_i(S)`. -/
lemma truncNS_L_card_diff (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    (S.L.card : ℤ) - ((truncNS S hq).L.card : ℤ) =
      ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ) := by
  set T := truncNS S hq
  have hq1 : 2 ≤ S.q := by omega
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have hqpos : 1 ≤ S.q := by omega
  have hLS := N2Assembly.L_card_eq_sum_alpha S hq1
  have hLT := N2Assembly.L_card_eq_sum_alpha T (by rw [hTq]; omega)
  rw [hTq] at hLT
  have hα : ∀ i ∈ Finset.range (S.q - 1), T.alpha i = S.alpha i := by
    intro i hi
    have hi_le : i ≤ S.q - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact truncNS_alpha_eq S hq hplast hi_le
  have hLSZ : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q, ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hLS, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ S.q := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_mul, Nat.cast_sub hi_le]
  have hLTZ : (T.L.card : ℤ) =
      ∑ i ∈ Finset.range (S.q - 1),
        (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (T.alpha i : ℤ) := by
    rw [hLT, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ S.q - 1 := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hcoef : (((S.q - 1) - i : ℕ) : ℤ) =
        ((S.q - 1 : ℕ) : ℤ) - (i : ℤ) := Nat.cast_sub hi_le
    rw [Nat.cast_mul, hcoef]
  have hLTZ' : (T.L.card : ℤ) =
      ∑ i ∈ Finset.range (S.q - 1),
        (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [hLTZ]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hα i hi]
  have hqsub : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    rw [Nat.cast_sub hqpos]
    norm_num
  have hsum_split :
      (∑ i ∈ Finset.range S.q, ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
        = (∑ i ∈ Finset.range (S.q - 1),
              ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
          + 1 * (S.alpha (S.q - 1) : ℤ) := by
    rw [show Finset.range S.q = Finset.range ((S.q - 1) + 1) by
      rw [Nat.sub_add_cancel hqpos]]
    rw [Finset.sum_range_succ]
    congr 1
    have hcoef : (S.q : ℤ) - ((S.q - 1 : ℕ) : ℤ) = 1 := by
      rw [hqsub]
      ring
    rw [hcoef]
  have hdiff :
      (∑ i ∈ Finset.range (S.q - 1),
          ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)) -
        (∑ i ∈ Finset.range (S.q - 1),
          (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
        = ∑ i ∈ Finset.range (S.q - 1), (S.alpha i : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hqsub]
    ring
  have hRsplit :
      (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ))
        = (∑ i ∈ Finset.range (S.q - 1), (S.alpha i : ℤ))
          + (S.alpha (S.q - 1) : ℤ) := by
    rw [show Finset.range S.q = Finset.range ((S.q - 1) + 1) by
      rw [Nat.sub_add_cancel hqpos]]
    rw [Finset.sum_range_succ]
  rw [hLSZ, hLTZ', hsum_split]
  have harr :
      (∑ i ∈ Finset.range (S.q - 1),
          ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
        + 1 * (S.alpha (S.q - 1) : ℤ)
        - (∑ i ∈ Finset.range (S.q - 1),
          (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
      = ((∑ i ∈ Finset.range (S.q - 1),
            ((S.q : ℤ) - (i : ℤ)) * (S.alpha i : ℤ))
          - (∑ i ∈ Finset.range (S.q - 1),
            (((S.q - 1 : ℕ) : ℤ) - (i : ℤ)) * (S.alpha i : ℤ)))
        + (S.alpha (S.q - 1) : ℤ) := by ring
  rw [harr, hdiff, hRsplit]

/-- The truncation's `d_q` is `sum_{i=0}^{q-1} alpha_i(S)`. -/
lemma truncNS_dq_eq (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    (truncNS S hq).dq = ∑ i ∈ Finset.range S.q, S.alpha i := by
  set T := truncNS S hq
  have hTq : T.q = S.q - 1 := truncNS_q S hq
  have h := N2Assembly.dq_eq_sum_alpha T (by rw [hTq]; omega)
  rw [hTq, Nat.sub_add_cancel (by omega : 1 ≤ S.q)] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_le : i ≤ S.q - 1 := by
    have := Finset.mem_range.mp hi
    omega
  exact truncNS_alpha_eq S hq hplast hi_le

/-- Exact `W_0` difference under conductor truncation (`lem:gaprec`, first
identity). -/
lemma truncNS_W0_sub (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    S.W0 - (truncNS S hq).W0 =
      ((S.Pleft.card : ℤ) - 1) *
          (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) := by
  set T := truncNS S hq
  set C : ℤ := ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)
  set nZ : ℤ := (S.Pleft.card : ℤ)
  set qZ : ℤ := (S.q : ℤ)
  set aq : ℤ := (S.alpha S.q : ℤ)
  have hqpos : 1 ≤ S.q := by omega
  have hL : (S.L.card : ℤ) - (T.L.card : ℤ) = C :=
    truncNS_L_card_diff S hq hplast
  have hLS_eq : (S.L.card : ℤ) = (T.L.card : ℤ) + C := by linarith
  have hP : (T.Pleft.card : ℤ) = nZ := by
    simp only [nZ]
    rw [truncNS_Pleft S hq hplast]
  have hQ : (T.q : ℤ) = qZ - 1 := by
    simp only [qZ]
    rw [truncNS_q S hq]
    rw [Nat.cast_sub hqpos]
    norm_num
  have hRho : (T.rho : ℤ) = (S.rho : ℤ) := by rw [truncNS_rho S hq]
  have hTdq : (T.dq : ℤ) = C := by
    rw [truncNS_dq_eq S hq hplast]
    simp only [C]
    rw [Nat.cast_sum]
  have hSdq0 := N2Assembly.dq_eq_sum_alpha S (by omega : 2 ≤ S.q)
  have hSdqNat : S.dq = (∑ i ∈ Finset.range S.q, S.alpha i) + S.alpha S.q := by
    rw [hSdq0, Finset.sum_range_succ]
  have hSdq : (S.dq : ℤ) = C + aq := by
    rw [hSdqNat]
    simp only [C, aq]
    rw [Nat.cast_add, Nat.cast_sum]
  unfold NS.W0
  rw [hP, hQ, hRho, hTdq, hSdq, hLS_eq]
  simp only [C, nZ, qZ, aq]
  ring

/-- The paper's gap `G_q(S) = W_0(S) - Phi_q(|P ∩ L|)`. -/
noncomputable def gapG (S : NS) : ℤ :=
  S.W0 - Phi S.q S.Pleft.card

/-- The truncation defect `R_q` of `lem:gaprec`. -/
noncomputable def truncDefect (S : NS) : ℤ :=
  ((S.Pleft.card : ℤ) - 1) *
      (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) -
    (S.q : ℤ) * (S.alpha S.q : ℤ) +
    (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ)

/-- Exact gap recurrence `G_q(S) = G_{q-1}(T) + R_q` of `lem:gaprec`
(the paper's depth reduction; valid for `q ≥ 5` where `Phi_{q-1}` is in the
range `q-1 ≥ 4` of the definition of `Phi`). -/
lemma truncNS_gap_rec (S : NS) (hq : 5 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    gapG S = gapG (truncNS S (by omega : 4 ≤ S.q)) + truncDefect S := by
  set T := truncNS S (by omega : 4 ≤ S.q)
  have hq4 : 4 ≤ S.q := by omega
  have hW := truncNS_W0_sub S hq4 hplast
  have hTq : T.q = S.q - 1 := truncNS_q S hq4
  have hP : T.Pleft.card = S.Pleft.card := by
    rw [truncNS_Pleft S hq4 hplast]
  have hqpos : 1 ≤ S.q := by omega
  have hTq5 : 4 ≤ S.q - 1 := by omega
  have hphi := Phi_succ (S.q - 1) S.Pleft.card hTq5
  rw [Nat.sub_add_cancel hqpos] at hphi
  have hchoose : S.Pleft.card + (S.q - 1) - 2 =
      S.Pleft.card + S.q - 3 := by omega
  rw [hchoose] at hphi
  unfold gapG truncDefect
  rw [hTq, hP]
  linear_combination hW - hphi

/-- Nonnegative truncated gap plus nonnegative defect implies the original
depth-`q` gap is nonnegative. -/
lemma truncNS_gap_nonneg (S : NS) (hq : 5 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0)
    (hT : 0 ≤ gapG (truncNS S (by omega : 4 ≤ S.q)))
    (hR : 0 ≤ truncDefect S) :
    0 ≤ gapG S := by
  rw [truncNS_gap_rec S hq hplast]
  linarith

/-- Profile comparison in the exact indexing of `NS.profile`: the profile of
`T` is `(p_1,...,p_{q-2})`. -/
lemma truncNS_profile_eq (S : NS) (hq : 4 ≤ S.q)
    (_hplast : S.p (S.q - 1) = 0) (i : Fin (S.q - 2)) :
    (truncNS S hq).profile
        ⟨i.1, by rw [truncNS_q S hq]; omega⟩ =
      S.profile ⟨i.1, by have := i.2; omega⟩ := by
  unfold NS.profile
  exact truncNS_p_eq S hq (by omega : i.1 + 1 ≤ S.q - 2)

/-- **Lemma `lem:truncate`**: the conductor truncation of a depth-`q ≥ 4`
semigroup with `p_{q-1}=0` has the same multiplicity, conductor `c-m`,
depth `q-1`, the same `rho`, the same `n = |P ∩ L|`, profile
`(p_1,...,p_{q-2})`, and the same Apéry counts `alpha_i` for `0 ≤ i ≤ q-1`. -/
theorem lem_truncate (S : NS) (hq : 4 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    let T := truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    T.Pleft = S.Pleft ∧
    T.Pleft.card = S.Pleft.card ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ S.q - 2 → T.p j = S.p j) ∧
    (∀ i : ℕ, i ≤ S.q - 1 → T.alpha i = S.alpha i) := by
  intro T
  refine ⟨truncNS_mult S hq, truncNS_conductor S hq, truncNS_q S hq,
    truncNS_rho S hq, truncNS_Pleft S hq hplast, ?_, ?_, ?_⟩
  · rw [truncNS_Pleft S hq hplast]
  · intro j _ hj
    exact truncNS_p_eq S hq hj
  · intro i hi
    exact truncNS_alpha_eq S hq hplast hi

/-- **Lemma `lem:gaprec`**: exact `W_0` difference and gap recurrence under
conductor truncation.  The first identity holds for `q ≥ 4`; the recurrence
`G_q(S) = G_{q-1}(T) + R_q` is stated for `q ≥ 5` (so that `Phi_{q-1}` is in
its defining range `q-1 ≥ 4`). -/
theorem lem_gaprec (S : NS) (hq : 5 ≤ S.q)
    (hplast : S.p (S.q - 1) = 0) :
    let T := truncNS S (by omega : 4 ≤ S.q)
    let C : ℤ := ∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)
    S.W0 - T.W0 = ((S.Pleft.card : ℤ) - 1) * C -
      (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
    gapG S = gapG T + truncDefect S ∧
    truncDefect S = ((S.Pleft.card : ℤ) - 1) * C -
      (S.q : ℤ) * (S.alpha S.q : ℤ) +
      (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) := by
  intro T C
  refine ⟨truncNS_W0_sub S (by omega) hplast, truncNS_gap_rec S hq hplast, ?_⟩
  unfold truncDefect
  rfl

end GeneralTruncation
end NumericalSemigroup

/-! ## Axiom audit -/

#print axioms NumericalSemigroup.GeneralTruncation.lem_truncate
#print axioms NumericalSemigroup.GeneralTruncation.lem_gaprec
#print axioms NumericalSemigroup.GeneralTruncation.truncNS_gap_rec
#print axioms NumericalSemigroup.GeneralTruncation.truncNS_W0_sub
#print axioms NumericalSemigroup.GeneralTruncation.truncNS_dq_eq
#print axioms NumericalSemigroup.GeneralTruncation.truncNS_L_card_diff
#print axioms NumericalSemigroup.GeneralTruncation.truncNS_alpha_eq
#print axioms NumericalSemigroup.GeneralTruncation.truncNS_XqMinusP_eq_Xlevel_pred
