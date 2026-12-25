import NumericalSemigroup.MonomialQuotient
import NumericalSemigroup.Depth5GenBand

/-!
# Paper 30 `def:notation` conformance layer

This module gives a single canonical vocabulary for the objects introduced in
Definition `def:notation` of `papers/wilf-monomial-apery.tex`, together with
definitional/equivalence lemmas linking them to the existing
`NumericalSemigroup` base (`NS.mult`, `NS.conductor`, `NS.L`, `NS.primitives`,
`NS.embeddingDim`, `NS.apery`, `NS.q`, `NS.rho`, `NS.p`, `NS.alpha`, `NS.dq`,
`NS.W`, `NS.W0`) and to the cumulative-ideal definitions in
`NumericalSemigroup.Section5`.

No theorem of Paper 30 is proved here: this is the exact API layer that the
paper's statements can be phrased against.
-/

namespace NumericalSemigroup
namespace Paper30Notation

open scoped BigOperators
open Section5

/-! ## Numerical-semigroup invariants of `def:notation` -/

/-- `m(S)`: multiplicity. -/
noncomputable abbrev m (S : NS) : ℕ := S.mult
/-- `F(S)`: Frobenius number. -/
noncomputable abbrev F (S : NS) : ℕ := S.frob
/-- `c = F(S) + 1`: conductor. -/
noncomputable abbrev c (S : NS) : ℕ := S.conductor
/-- `L = S ∩ [0, c)`: the left part. -/
noncomputable abbrev L (S : NS) : Finset ℕ := S.L
/-- `ℓ = |L|`. -/
noncomputable abbrev ell (S : NS) : ℕ := (L S).card
/-- `P`: the minimal generating set (positive primitive elements). -/
noncomputable abbrev P (S : NS) : Finset ℕ := S.primitives
/-- `e = |P|`: embedding dimension. -/
noncomputable abbrev e (S : NS) : ℕ := S.embeddingDim
/-- `q = ⌈c/m⌉`: depth. -/
noncomputable abbrev q (S : NS) : ℕ := S.q
/-- `ρ = q m - c`. -/
noncomputable abbrev rho (S : NS) : ℕ := S.rho
/-- `p_j = |P ∩ I_j|` (the profile entry). -/
noncomputable abbrev p (S : NS) (j : ℕ) : ℕ := S.p j
/-- `p_q = |P ∩ [c, c+m)|`. -/
noncomputable abbrev p_q (S : NS) : ℕ := S.p S.q
/-- `d_q = m - p_q`. -/
noncomputable abbrev d_q (S : NS) : ℕ := S.dq
/-- `W(S) = e ℓ - c`, as an integer. -/
noncomputable abbrev W (S : NS) : ℤ := S.W
/-- `W_0(S) = n ℓ - q d_q + ρ`, as an integer. -/
noncomputable abbrev W0 (S : NS) : ℤ := S.W0

@[simp] lemma m_eq (S : NS) : m S = S.mult := rfl
@[simp] lemma F_eq (S : NS) : F S = S.frob := rfl
@[simp] lemma c_eq (S : NS) : c S = S.conductor := rfl
@[simp] lemma L_eq (S : NS) : L S = S.L := rfl
@[simp] lemma ell_eq (S : NS) : ell S = (S.L).card := rfl
@[simp] lemma P_eq (S : NS) : P S = S.primitives := rfl
@[simp] lemma e_eq (S : NS) : e S = S.embeddingDim := rfl
@[simp] lemma q_eq (S : NS) : q S = S.q := rfl
@[simp] lemma rho_eq (S : NS) : rho S = S.rho := rfl
@[simp] lemma p_eq (S : NS) (j : ℕ) : p S j = S.p j := rfl
@[simp] lemma p_q_eq (S : NS) : p_q S = S.p S.q := rfl
@[simp] lemma d_q_eq (S : NS) : d_q S = S.dq := rfl
@[simp] lemma W_eq (S : NS) : W S = S.W := rfl
@[simp] lemma W0_eq (S : NS) : W0 S = S.W0 := rfl

/-- Literal `d_q = m - p_q` from `def:notation`, using the base identity
`p_q + d_q = m`. -/
theorem d_q_eq_m_sub_p_q (S : NS) : d_q S = m S - p_q S := by
  have h := S.p_q_add_dq
  simp only [m_eq, p_q_eq, d_q_eq]
  omega

/-- `p_q` is the number of primitive elements in `[c, c+m)`. -/
theorem p_q_eq_card_interval (S : NS) :
    p_q S = (S.primitives.filter
      (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)).card := by
  classical
  have hset : S.Plevel S.q =
      S.primitives.filter
        (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult) := by
    ext x
    constructor
    · intro hx
      rcases (NS.mem_Plevel.mp hx) with ⟨hS, hlev, hprim⟩
      have hc := (NS.inLevel_q_iff S).mp hlev
      exact Finset.mem_filter.mpr ⟨hprim, hc.1, hc.2⟩
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hprim, h1, h2⟩
      exact NS.mem_Plevel.mpr
        ⟨(NS.mem_primitives.mp hprim).1, (NS.inLevel_q_iff S).mpr ⟨h1, h2⟩, hprim⟩
  simp only [p_q_eq, NS.p, hset]

/-! ## `A = P ∩ L`, `B = A \ {m}`, `\tilde A = {0} ∪ A` -/

/-- `A = P ∩ L`: primitive elements below the conductor. -/
noncomputable abbrev A (S : NS) : Finset ℕ := S.Pleft
/-- `n = |P ∩ L| = |A|`. -/
noncomputable abbrev n (S : NS) : ℕ := (A S).card

@[simp] lemma A_eq_Pleft (S : NS) : A S = S.Pleft := rfl
@[simp] lemma n_eq (S : NS) : n S = S.Pleft.card := rfl

lemma mem_A {S : NS} {x : ℕ} :
    x ∈ A S ↔ S.IsPrimitive x ∧ x < S.conductor := by
  simp [A, NS.mem_Pleft, NS.mem_primitives]

theorem A_eq_P_inter_L (S : NS) : A S = P S ∩ L S := by
  ext x
  rw [Finset.mem_inter, mem_A, P_eq, L_eq, NS.mem_primitives, NS.mem_L]
  constructor
  · rintro ⟨hprim, hlt⟩
    exact ⟨hprim, hprim.1, hlt⟩
  · rintro ⟨hprim, -, hlt⟩
    exact ⟨hprim, hlt⟩

lemma n_eq_card_P_inter_L (S : NS) : n S = (P S ∩ L S).card := by
  rw [← A_eq_P_inter_L]

lemma zero_not_mem_A (S : NS) : (0 : ℕ) ∉ A S := by
  rw [mem_A]
  intro h
  exact Nat.lt_irrefl 0 h.1.2.1

/-- The multiplicity `m` is primitive. -/
lemma mult_isPrimitive (S : NS) : S.IsPrimitive S.mult := by
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  omega

lemma mult_le_conductor (S : NS) : S.mult ≤ S.conductor := by
  have hpos : 0 < S.conductor := S.conductor_pos
  exact S.mult_le S.conductor_mem hpos

lemma mult_mem_A_iff (S : NS) : m S ∈ A S ↔ S.mult < S.conductor := by
  simp only [m_eq]
  constructor
  · intro h
    exact (mem_A.mp h).2
  · intro hlt
    exact mem_A.mpr ⟨mult_isPrimitive S, hlt⟩

lemma m_mem_A_of_n_pos {S : NS} (hn : 1 ≤ n S) : m S ∈ A S := by
  rw [mult_mem_A_iff]
  by_contra hnot
  have hle : S.conductor ≤ S.mult := Nat.le_of_not_gt hnot
  have hle' : S.mult ≤ S.conductor := mult_le_conductor S
  have heq : S.conductor = S.mult := Nat.le_antisymm hle hle'
  have hempty : A S = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    rw [mem_A]
    rintro ⟨hprim, hlt⟩
    have hxge : S.mult ≤ x := S.mult_le hprim.1 hprim.2.1
    omega
  have : n S = 0 := by simp [n, hempty]
  omega

/-- `B = A \ {m}`: left primitives other than the multiplicity. -/
noncomputable def B (S : NS) : Finset ℕ := (A S).erase (m S)

lemma mem_B {S : NS} {x : ℕ} :
    x ∈ B S ↔ x ∈ A S ∧ x ≠ m S := by
  unfold B
  rw [Finset.mem_erase]
  tauto

lemma B_subset_A (S : NS) : B S ⊆ A S := by
  intro x hx
  exact (mem_B.mp hx).1

lemma zero_not_mem_B (S : NS) : (0 : ℕ) ∉ B S := by
  intro h
  exact zero_not_mem_A S (mem_B.mp h).1

lemma card_B_add_one_of_m_mem {S : NS} (hm : m S ∈ A S) :
    (B S).card + 1 = n S := by
  unfold B n A
  rw [Finset.card_erase_add_one hm]

theorem card_B_eq_n_sub_one {S : NS} (hn : 1 ≤ n S) : (B S).card = n S - 1 := by
  have hm : m S ∈ A S := m_mem_A_of_n_pos hn
  have h := card_B_add_one_of_m_mem hm
  omega

/-- `\tilde A = {0} ∪ A`. -/
noncomputable def Atilde (S : NS) : Finset ℕ := insert 0 (A S)

@[simp] lemma mem_Atilde {S : NS} {x : ℕ} :
    x ∈ Atilde S ↔ x = 0 ∨ x ∈ A S := by
  simp [Atilde]

lemma zero_mem_Atilde (S : NS) : 0 ∈ Atilde S := by
  simp [Atilde]

lemma A_subset_Atilde (S : NS) : A S ⊆ Atilde S := by
  intro x hx
  exact (mem_Atilde).2 (Or.inr hx)

lemma Atilde_subset_S (S : NS) : ∀ a ∈ Atilde S, a ∈ S := by
  intro a ha
  rcases (mem_Atilde.mp ha) with rfl | haA
  · exact S.zero_mem
  · exact (mem_A.mp haA).1.1

lemma Atilde_eq_union (S : NS) : Atilde S = {0} ∪ A S := by
  ext x
  simp [Atilde]

lemma mem_Atilde_iff_primitive_of_pos {S : NS} {x : ℕ} (hx : x ≠ 0) :
    x ∈ Atilde S ↔ S.IsPrimitive x ∧ x < S.conductor := by
  rw [mem_Atilde, mem_A]
  constructor
  · rintro (h | h)
    · exact absurd h hx
    · exact h
  · intro h
    exact Or.inr h

/-! ## `X_j` and `α_j` -/

lemma mem_XqMinusP {S : NS} {x : ℕ} :
    x ∈ S.XqMinusP ↔ x ∈ S.apery ∧ S.inLevel S.q x ∧ x ∉ S.primitives := by
  unfold NS.XqMinusP
  rw [Finset.mem_filter, NS.mem_Xlevel]
  tauto

/-- `X_j = Ap(S,m) ∩ I_j` for `0 ≤ j ≤ q-1`; `X_q = Ap(S,m) ∩ I_q \ P`;
and `X_j = ∅` for `j > q`. -/
noncomputable def X (S : NS) (j : ℕ) : Finset ℕ := by
  classical
  exact if j < S.q then S.Xlevel j
    else if j = S.q then S.XqMinusP
    else ∅

@[simp] lemma X_eq_Xlevel_of_lt {S : NS} {j : ℕ} (hj : j < S.q) :
    X S j = S.Xlevel j := by
  simp [X, hj]

@[simp] lemma X_eq_XqMinusP {S : NS} : X S S.q = S.XqMinusP := by
  simp [X]

lemma X_eq_empty_of_gt {S : NS} {j : ℕ} (hj : S.q < j) : X S j = ∅ := by
  have h1 : ¬ j < S.q := Nat.not_lt.mpr (Nat.le_of_lt hj)
  have h2 : j ≠ S.q := Nat.ne_of_gt hj
  simp [X, h1, h2]

lemma mem_X {S : NS} {j x : ℕ} :
    x ∈ X S j ↔
      (j < S.q ∧ x ∈ S.apery ∧ S.inLevel j x) ∨
      (j = S.q ∧ x ∈ S.apery ∧ S.inLevel S.q x ∧ x ∉ S.primitives) := by
  by_cases hj : j < S.q
  · have hne : j ≠ S.q := Nat.ne_of_lt hj
    simp [X, hj, hne, NS.mem_Xlevel]
  · by_cases hjeq : j = S.q
    · subst hjeq
      simp [X, mem_XqMinusP]
    · have hX : X S j = ∅ := by simp [X, hj, hjeq]
      simp [hX, hj, hjeq]

lemma mem_X_of_lt {S : NS} {j x : ℕ} (hj : j < S.q) :
    x ∈ X S j ↔ x ∈ S.apery ∧ S.inLevel j x := by
  rw [X_eq_Xlevel_of_lt hj, NS.mem_Xlevel]

lemma mem_X_q {S : NS} {x : ℕ} :
    x ∈ X S S.q ↔ x ∈ S.apery ∧ S.inLevel S.q x ∧ x ∉ S.primitives := by
  rw [X_eq_XqMinusP]
  exact mem_XqMinusP

/-- `α_j = |X_j|`, as in `def:notation`. -/
noncomputable abbrev alpha (S : NS) (j : ℕ) : ℕ := (X S j).card

/-- The paper's `α_j` agrees with the base `NS.alpha`. -/
theorem alpha_eq_ns_alpha (S : NS) (j : ℕ) : alpha S j = S.alpha j := by
  by_cases hj : j < S.q
  · simp [alpha, X, hj, NS.alpha]
  · by_cases hjeq : j = S.q
    · subst hjeq
      simp [alpha, X, NS.alpha]
    · simp [alpha, X, hj, hjeq, NS.alpha]

/-- `X_0 = {0}` and `α_0 = 1`. -/
theorem X_zero (S : NS) : X S 0 = {0} := by
  have hq : 0 < S.q := S.q_pos
  ext ν
  rw [X_eq_Xlevel_of_lt hq]
  simp only [NS.mem_Xlevel, Finset.mem_singleton]
  constructor
  · rintro ⟨hap, hlev⟩
    have hmem : ν ∈ S := ((S.mem_apery).1 hap).1
    unfold NS.inLevel at hlev
    simp only [Nat.zero_mul, Nat.zero_sub, Nat.zero_le, true_and, zero_add, one_mul] at hlev
    have hlt : ν < S.mult :=
      Nat.lt_of_lt_of_le hlev (Nat.sub_le S.mult S.rho)
    exact S.eq_zero_of_mem_lt_mult hmem hlt
  · intro hν
    subst ν
    refine ⟨(S.mem_apery).2 S.isApery_zero, ?_⟩
    unfold NS.inLevel
    have hrho := S.rho_lt_mult
    simp only [Nat.zero_mul, Nat.zero_sub, Nat.zero_le, true_and, zero_add, one_mul]
    exact Nat.sub_pos_of_lt hrho

theorem alpha_zero (S : NS) : alpha S 0 = 1 := by
  rw [alpha, X_zero]
  simp

/-! ## Exact `B`-sum counts `β_{j,r}` -/

/-- `ν` is a sum of exactly `r` elements of `B` and of no fewer than `r`
elements of `B`. -/
def exactBSumNoFewer (S : NS) (r ν : ℕ) : Prop :=
  ν ∈ sumExact (B S) r ∧ ν ∉ sumLe (B S) (r - 1)

/-- Elements of `X_j` counted by `β_{j,r}`. -/
noncomputable def betaSet (S : NS) (j r : ℕ) : Finset ℕ := by
  classical
  exact (X S j).filter (fun ν => exactBSumNoFewer S r ν)

lemma mem_betaSet {S : NS} {j r ν : ℕ} :
    ν ∈ betaSet S j r ↔
      ν ∈ X S j ∧ ν ∈ sumExact (B S) r ∧ ν ∉ sumLe (B S) (r - 1) := by
  classical
  delta betaSet
  simp only [Finset.mem_filter]
  simp only [exactBSumNoFewer]

/-- `β_{j,r}` for `2 ≤ r ≤ j ≤ q` (the exact `r`-sum count in `X_j`). -/
noncomputable def beta (S : NS) (j r : ℕ) : ℕ :=
  if 2 ≤ r ∧ r ≤ j ∧ j ≤ S.q then (betaSet S j r).card else 0

lemma beta_eq_card_of_domain {S : NS} {j r : ℕ}
    (h : 2 ≤ r ∧ r ≤ j ∧ j ≤ S.q) :
    beta S j r = (betaSet S j r).card := by
  simp [beta, h]

lemma beta_eq_zero_of_not_domain {S : NS} {j r : ℕ}
    (h : ¬ (2 ≤ r ∧ r ≤ j ∧ j ≤ S.q)) :
    beta S j r = 0 := by
  simp [beta, h]


/-- The monomial additive monoid of `R = K[t^b u : b ∈ \tilde A]`:
pairs `(r, ν)` with `ν` a sum of at most `r` elements of `A`, equivalently
`ν ∈ r \tilde A`. -/
noncomputable abbrev monoid (S : NS) : AddSubmonoid (ℕ × ℕ) := monSubmonoid (A S)

lemma mem_monoid {S : NS} {p : ℕ × ℕ} : p ∈ monoid S ↔ Mon (A S) p := Iff.rfl

/-! ## Basic consequences of the `def:notation` sets -/

lemma A_ge_m {S : NS} {x : ℕ} (hx : x ∈ A S) : S.mult ≤ x := by
  have hp := (mem_A.mp hx).1
  exact S.mult_le hp.1 hp.2.1

lemma B_ge_m {S : NS} {x : ℕ} (hx : x ∈ B S) : S.mult ≤ x :=
  A_ge_m (B_subset_A S hx)

lemma B_pos {S : NS} {x : ℕ} (hx : x ∈ B S) : 0 < x :=
  Nat.lt_of_lt_of_le S.mult_pos (B_ge_m hx)

lemma Atilde_ge_zero (S : NS) : ∀ x ∈ Atilde S, 0 ≤ x := fun _ _ => Nat.zero_le _

/-- Exact sums of `r` elements of `A`, padded by zeros, are exactly sums of
at most `r` elements of `A`: `r \tilde A = sumLe A r`. -/
lemma sumExact_insert_zero_of_mem {A : Finset ℕ} {r ν : ℕ}
    (h : ν ∈ sumExact A r) : ν ∈ sumExact (insert 0 A) r :=
  sumExact_mono_subset (by intro x hx; exact Finset.mem_insert_of_mem hx) h

lemma sumExact_insert_zero_pad {A : Finset ℕ} {r k ν : ℕ}
    (h : ν ∈ sumExact (insert 0 A) r) :
    ν ∈ sumExact (insert 0 A) (r + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have h' : ν ∈ sumExact (insert 0 A) ((r + k) + 1) := by
        rw [mem_sumExact_succ]
        exact ⟨ν, ih, 0, Finset.mem_insert_self 0 A, by simp⟩
      simpa [Nat.add_assoc] using h'

lemma sumExact_insert_zero_subset_sumLe (A : Finset ℕ) :
    ∀ {r ν : ℕ}, ν ∈ sumExact (insert 0 A) r → ν ∈ sumLe A r := by
  intro r
  induction r with
  | zero =>
      intro ν hν
      rw [mem_sumExact_zero] at hν
      subst hν
      rw [mem_sumLe]
      exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩
  | succ r ih =>
      intro ν hν
      rw [mem_sumExact_succ] at hν
      rcases hν with ⟨x, hx, a, ha, rfl⟩
      have hxLe : x ∈ sumLe A r := ih hx
      rw [mem_sumLe] at hxLe ⊢
      rcases hxLe with ⟨s, hs, hxs⟩
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact ⟨s, Nat.le_trans hs (Nat.le_succ r), by simpa using hxs⟩
      · refine ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
        rw [mem_sumExact_succ]
        exact ⟨x, hxs, a, haA, rfl⟩

lemma mem_sumLe_iff_mem_sumExact_insert_zero {A : Finset ℕ} {r ν : ℕ} :
    ν ∈ sumLe A r ↔ ν ∈ sumExact (insert 0 A) r := by
  constructor
  · intro h
    rw [mem_sumLe] at h
    rcases h with ⟨s, hs, hνs⟩
    have h1 := sumExact_insert_zero_of_mem hνs
    have h2 := sumExact_insert_zero_pad (A := A) (r := s) (k := r - s) h1
    rwa [Nat.add_sub_of_le hs] at h2
  · exact sumExact_insert_zero_subset_sumLe A

lemma mem_monoid_iff_mem_sumExact_Atilde {S : NS} {r ν : ℕ} :
    (r, ν) ∈ monoid S ↔ ν ∈ sumExact (Atilde S) r := by
  rw [mem_monoid]
  unfold Mon
  rw [mem_sumLe_iff_mem_sumExact_insert_zero]
  rfl

lemma monoid_pair_mem_iff {S : NS} {r ν : ℕ} :
    Mon (A S) (r, ν) ↔ ν ∈ sumExact (Atilde S) r := by
  rw [← mem_monoid_iff_mem_sumExact_Atilde]
  rfl

lemma mem_Atilde_ge {S : NS} : ∀ a ∈ Atilde S, 0 ≤ a := fun _ _ => Nat.zero_le _

/-- Every monoid element is a list sum of degree-one generators `t^a u`,
`a ∈ \tilde A`. -/
lemma exists_list_Atilde_of_mem_monoid {S : NS} (p : monoid S) :
    ∃ l : List ℕ, (∀ a ∈ l, a ∈ Atilde S) ∧
      l.length = (p : ℕ × ℕ).1 ∧ l.sum = (p : ℕ × ℕ).2 := by
  have hmem : (p : ℕ × ℕ).2 ∈ sumExact (Atilde S) (p : ℕ × ℕ).1 :=
    (mem_monoid_iff_mem_sumExact_Atilde.mp p.2)
  -- prove by induction on the degree using `mem_sumExact_succ`
  have hmain : ∀ r ν : ℕ, ν ∈ sumExact (Atilde S) r →
      ∃ l : List ℕ, (∀ a ∈ l, a ∈ Atilde S) ∧ l.length = r ∧ l.sum = ν := by
    intro r
    induction r with
    | zero =>
        intro ν hν
        rw [mem_sumExact_zero] at hν
        exact ⟨[], by simp, by simp, by simp [hν]⟩
    | succ r ih =>
        intro ν hν
        rw [mem_sumExact_succ] at hν
        rcases hν with ⟨x, hx, a, ha, rfl⟩
        rcases ih x hx with ⟨l, hlA, hlen, hsum⟩
        refine ⟨l ++ [a], ?_, ?_, ?_⟩
        · intro b hb
          rw [List.mem_append] at hb
          rcases hb with hb | hb
          · exact hlA b hb
          · simp only [List.mem_singleton] at hb
            subst hb
            exact ha
        · simp [hlen]
        · simp [hsum]
  exact hmain (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 hmem

/-! ## Graded algebra `R`, `U`, `J_Ap`, `J_hi^(w)`, `I^(w)`, `Q_w` -/

/-- `R = K[t^b u : b ∈ \tilde A]`, represented on the monoid of its monomials. -/
noncomputable abbrev R (K : Type*) [Field K] (S : NS) :=
  AddMonoidAlgebra K (monoid S)

/-- The monomial of `R` indexed by `p : monoid S`. -/
noncomputable def monomial (K : Type*) [Field K] (S : NS) (p : monoid S) : R K S :=
  AddMonoidAlgebra.single p (1 : K)

lemma monomial_mul (K : Type*) [Field K] (S : NS) (p q : monoid S) :
    monomial K S p * monomial K S q = monomial K S (p + q) := by
  unfold monomial
  rw [AddMonoidAlgebra.single_mul_single]
  simp

lemma mon_one_of_mem_Atilde {S : NS} {a : ℕ} (ha : a ∈ Atilde S) :
    Mon (A S) (1, a) := by
  unfold Mon
  rw [mem_sumLe]
  rcases (mem_Atilde.mp ha) with rfl | haA
  · exact ⟨0, Nat.zero_le 1, mem_sumExact_zero.mpr rfl⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [mem_sumExact_succ]
    exact ⟨0, mem_sumExact_zero.mpr rfl, a, haA, by simp⟩

/-- Degree-one monomial `t^a u` for `a ∈ \tilde A`. -/
noncomputable def gen (K : Type*) [Field K] (S : NS) (a : ℕ) (ha : a ∈ Atilde S) : R K S :=
  monomial K S ⟨(1, a), mon_one_of_mem_Atilde ha⟩

/-- The distinguished degree-one monomial `U = t^0 u`. -/
noncomputable abbrev U (K : Type*) [Field K] (S : NS) : R K S :=
  gen K S 0 (zero_mem_Atilde S)

/-- Monomial ideal generated in `R` by the monomials `p ∈ monoid S` satisfying
`G p`. -/
noncomputable def spanMon (K : Type*) [Field K] (S : NS)
    (G : ℕ × ℕ → Prop) : Ideal (R K S) :=
  Ideal.span ((fun p : monoid S => monomial K S p) ''
    {p : monoid S | G (p : ℕ × ℕ)})

lemma spanMon_or (K : Type*) [Field K] (S : NS) {G H : ℕ × ℕ → Prop} :
    spanMon K S G ⊔ spanMon K S H = spanMon K S (fun p => G p ∨ H p) := by
  unfold spanMon
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · intro hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨p, Or.inl hp, rfl⟩
    · exact ⟨p, Or.inr hp, rfl⟩
  · rintro ⟨p, hp | hp, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

/-- Generator predicate for `J_hi^(w)` in `def:notation`. -/
def JHiGen (S : NS) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.2 ∈ sumExact (A S) p.1 ∧
    p.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ p.2

/-- Generator predicate for `(U)` in `def:notation`. -/
def UIdealGen (S : NS) (p : ℕ × ℕ) : Prop := UGen (A S) p

/-- Generator predicate for `I^(w) = J_Ap + J_hi^(w) + (U)`. -/
def IGen (S : NS) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  JApGen S (A S) p ∨ JHiGen S w p ∨ UIdealGen S p

lemma JHiGen_one_iff (S : NS) (p : ℕ × ℕ) :
    JHiGen S 1 p ↔ Section5.JHiGen S (A S) p := by
  unfold JHiGen Section5.JHiGen
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    simpa using h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    simpa using h3

lemma JApGen_mon {S : NS} {p : ℕ × ℕ} (h : JApGen S (A S) p) :
    Mon (A S) p := h.1

lemma JHiGen_mon {S : NS} {w : ℕ} {p : ℕ × ℕ} (h : JHiGen S w p) :
    Mon (A S) p := by
  unfold Mon
  rw [mem_sumLe]
  exact ⟨p.1, le_rfl, h.2.1⟩

lemma UIdealGen_mon {S : NS} {p : ℕ × ℕ} (h : UIdealGen S p) :
    Mon (A S) p := by
  unfold UIdealGen Section5.UGen at h
  unfold Mon
  rw [mem_sumLe]
  rcases h with ⟨h1, h2⟩
  rw [mem_sumLe] at h2
  rcases h2 with ⟨r, hr, hpr⟩
  refine ⟨r, ?_, hpr⟩
  omega

lemma IGen_mon {S : NS} {w : ℕ} {p : ℕ × ℕ} (h : IGen S w p) :
    Mon (A S) p := by
  unfold IGen at h
  rcases h with h | h | h
  · exact JApGen_mon h
  · exact JHiGen_mon h
  · exact UIdealGen_mon h

/-- `J_Ap` from `def:notation`:
generated by `t^ν u^r` with `ν ∈ r \tilde A` and `ν - m ∈ S`. -/
noncomputable def JAp (K : Type*) [Field K] (S : NS) : Ideal (R K S) :=
  spanMon K S (JApGen S (A S))

/-- `J_hi^(w)` from `def:notation`:
generated by `t^ν u^r` with `r ≥ 1`, `ν ∈ rA`, and
`ν ≥ r m + (w-1)m + (m - ρ)`. -/
noncomputable def JHi (K : Type*) [Field K] (S : NS) (w : ℕ) : Ideal (R K S) :=
  spanMon K S (JHiGen S w)

/-- The principal monomial ideal `(U)`. -/
noncomputable def UIdeal (K : Type*) [Field K] (S : NS) : Ideal (R K S) :=
  spanMon K S (UIdealGen S)

/-- `I^(w) = J_Ap + J_hi^(w) + (U)`. -/
noncomputable def I (K : Type*) [Field K] (S : NS) (w : ℕ) : Ideal (R K S) :=
  JAp K S ⊔ JHi K S w ⊔ UIdeal K S

lemma I_eq_spanMon_IGen (K : Type*) [Field K] (S : NS) (w : ℕ) :
    I K S w = spanMon K S (IGen S w) := by
  unfold I JAp JHi UIdeal
  rw [spanMon_or, spanMon_or]
  congr 1
  funext p
  apply propext
  simp only [IGen, JHiGen, UIdealGen]
  tauto

/-- The cumulative Apéry quotient `Q_w = R / I^(w)`. -/
noncomputable abbrev Q (K : Type*) [Field K] (S : NS) (w : ℕ) :=
  R K S ⧸ I K S w



/-! ## General-`w` cumulative monomial membership criterion -/

/-- General-`w` version of `J_hi` generator predicate for an arbitrary left set
`A` (the paper uses `A = S.Pleft`). -/
def JHiGenA (S : NS) (A : Finset ℕ) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ p.2 ∈ sumExact A p.1 ∧
    p.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ p.2

/-- General-`w` cumulative generator predicate for an arbitrary `A`. -/
def IGenA (S : NS) (A : Finset ℕ) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  JApGen S A p ∨ JHiGenA S A w p ∨ UGen A p

lemma JHiGen_eq_JHiGenA (S : NS) (w : ℕ) (p : ℕ × ℕ) :
    JHiGen S w p ↔ JHiGenA S (A S) w p := Iff.rfl

/-- **General-`w` monomial membership criterion** (direct generalization of
`Section5.mem_cumulative_ideal_iff` from `w = 1` to every `w`). -/
theorem mem_cumulative_ideal_iff_w {S : NS} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a ∈ S) (hApos : ∀ a ∈ A, S.mult ≤ a)
    {w j ν : ℕ} (hmon : Mon A (j, ν)) :
    monIdeal A (IGenA S A w) (j, ν) ↔
      (1 ≤ j ∧ ν ∈ sumLe A (j - 1)) ∨
      (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
      (1 ≤ j ∧ ν ∈ sumExact A j ∧
        j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν) := by
  constructor
  · rintro ⟨g, h, hg, hh, hsum⟩
    unfold IGenA at hg
    rcases hg with hgJAp | (hgJHi | hgU)
    · -- J_Ap generator
      right; left
      simp only [JApGen] at hgJAp
      rcases hgJAp with ⟨-, hmle, hsub⟩
      have hhS : h.2 ∈ S := sumLe_subset_of_subset hA hh
      have hsum2 : ν = g.2 + h.2 := by
        have := congrArg Prod.snd hsum
        simpa using this.symm
      refine ⟨?_, ?_⟩
      · omega
      · have : ν - S.mult = (g.2 - S.mult) + h.2 := by omega
        rw [this]
        exact S.add_mem hsub hhS
    · -- J_hi generator
      rcases hgJHi with ⟨hj1, hexact, hcut⟩
      by_cases hhprev : h.2 ∈ sumLe A (h.1 - 1)
      · by_cases hh0 : h.1 = 0
        · right; right
          have h2zero : h.2 = 0 := by
            have := hhprev
            rw [hh0] at this
            exact mem_sumLe_zero.mp this
          have hprod0 : h = (0, 0) := by
            ext <;> simp [hh0, h2zero]
          have hg_eq : g = (j, ν) := by
            rw [← hsum, hprod0]
            ext <;> simp
          have hj1' : 1 ≤ j := by
            simpa [hg_eq] using hj1
          have hexact' : ν ∈ sumExact A j := by
            simpa [hg_eq] using hexact
          have hcut' : j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν := by
            simpa [hg_eq] using hcut
          exact ⟨hj1', hexact', hcut'⟩
        · left
          have hhpos : 1 ≤ h.1 := by omega
          have hdeg : h.1 + 1 ≤ j := by
            have := congrArg Prod.fst hsum
            simp only [Prod.fst_add] at this
            omega
          refine ⟨by omega, ?_⟩
          have hsplit : j - 1 = g.1 + (h.1 - 1) := by
            have := congrArg Prod.fst hsum
            simp only [Prod.fst_add] at this
            omega
          rw [hsplit]
          have hgLe : g.2 ∈ sumLe A g.1 := by
            rw [mem_sumLe]
            exact ⟨g.1, le_rfl, hexact⟩
          have hprod : g.2 + h.2 ∈ sumLe A (g.1 + (h.1 - 1)) := by
            rw [mem_sumLe] at hgLe hhprev ⊢
            rcases hgLe with ⟨r, hr, hgr⟩
            rcases hhprev with ⟨s, hs, hhs⟩
            refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
            exact sumExact_add_mem hgr hhs
          have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          rwa [hνeq]
      · right; right
        have hmemLe := hh
        unfold Mon at hmemLe
        rw [mem_sumLe] at hmemLe
        rcases hmemLe with ⟨s, hsle, hhs⟩
        have hs_eq : s = h.1 := by
          by_contra hne
          have hslt : s < h.1 := lt_of_le_of_ne hsle hne
          apply hhprev
          rw [mem_sumLe]
          refine ⟨s, ?_, hhs⟩
          omega
        subst hs_eq
        refine ⟨?_, ?_, ?_⟩
        · have := congrArg Prod.fst hsum
          simp only [Prod.fst_add] at this
          omega
        · have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          have hdeg : g.1 + h.1 = j := by
            have := congrArg Prod.fst hsum
            simpa using this
          rw [hνeq]
          simpa [hdeg] using sumExact_add_mem hexact hhs
        · have hνeq : ν = g.2 + h.2 := by
            have := congrArg Prod.snd hsum
            simpa using this.symm
          have hdeg : g.1 + h.1 = j := by
            have := congrArg Prod.fst hsum
            simpa using this
          have hcut2 : j * S.mult + (w - 1) * S.mult + (S.mult - S.rho)
              ≤ g.2 + h.2 := by
            have hmul : j * S.mult = g.1 * S.mult + h.1 * S.mult := by
              rw [← Nat.add_mul, hdeg]
            have hlow : h.1 * S.mult ≤ h.2 := sumExact_ge hApos hhs
            rw [hmul]
            calc
              g.1 * S.mult + h.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho)
                  = (g.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho))
                      + h.1 * S.mult := by omega
              _ ≤ g.2 + h.1 * S.mult := Nat.add_le_add_right hcut _
              _ ≤ g.2 + h.2 := Nat.add_le_add_left hlow g.2
          simpa [hνeq] using hcut2
    · -- U generator
      left
      rcases hgU with ⟨hg1, hgprev⟩
      have hdeg := congrArg Prod.fst hsum
      simp only [Prod.fst_add] at hdeg
      refine ⟨by omega, ?_⟩
      have hsplit : j - 1 = (g.1 - 1) + h.1 := by omega
      rw [hsplit]
      unfold Mon at hh
      rw [mem_sumLe] at hgprev hh ⊢
      rcases hgprev with ⟨r, hr, hgr⟩
      rcases hh with ⟨s, hs, hhs⟩
      refine ⟨r + s, Nat.add_le_add hr hs, ?_⟩
      have hνeq : ν = g.2 + h.2 := by
        have := congrArg Prod.snd hsum
        simpa using this.symm
      rw [hνeq]
      exact sumExact_add_mem hgr hhs
  · intro hcond
    rcases hcond with ⟨hj1, hprev⟩ | (⟨hmle, hsub⟩ | ⟨hj1, hexact, hcut⟩)
    · refine ⟨(1, 0), (j - 1, ν), ?_, ?_, ?_⟩
      · right; right
        refine ⟨by norm_num, ?_⟩
        rw [mem_sumLe]
        exact ⟨0, Nat.zero_le 0, mem_sumExact_zero.mpr rfl⟩
      · simpa [Mon, mem_sumLe] using hprev
      · ext <;> simp <;> omega
    · refine ⟨(j, ν), (0, 0), ?_, Mon_zero A, ?_⟩
      · left
        exact ⟨hmon, hmle, hsub⟩
      · ext <;> simp
    · refine ⟨(j, ν), (0, 0), ?_, Mon_zero A, ?_⟩
      · right; left
        exact ⟨hj1, hexact, hcut⟩
      · ext <;> simp

/-- Specialization of the general-`w` criterion to `A = S.Pleft` and the
paper's `IGen`. -/
theorem mem_cumulative_ideal_iff_paper {S : NS} (w : ℕ) {j ν : ℕ}
    (hmon : Mon (A S) (j, ν)) :
    monIdeal (A S) (IGen S w) (j, ν) ↔
      (1 ≤ j ∧ ν ∈ sumLe (A S) (j - 1)) ∨
      (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
      (1 ≤ j ∧ ν ∈ sumExact (A S) j ∧
        j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν) := by
  have hiff : IGen S w = IGenA S (A S) w := by
    funext p
    apply propext
    unfold IGen IGenA UIdealGen JHiGen JHiGenA
    tauto
  rw [hiff]
  exact mem_cumulative_ideal_iff_w
    (fun x hx => Atilde_subset_S S x (A_subset_Atilde S hx))
    (fun x hx => A_ge_m hx) hmon

/-! ## Monomial-ideal membership and quotient conformance -/

/-- Upward closure of a generator predicate in the monoid of `R`:
a monomial is bad for `G` iff it is a generator plus a monoid element. -/
def monIdealSet (S : NS) (G : ℕ × ℕ → Prop) (p : monoid S) : Prop :=
  monIdeal (A S) G p.1

lemma monIdealSet_upward {S : NS} {G : ℕ × ℕ → Prop} {p q : monoid S}
    (hp : monIdealSet S G p) : monIdealSet S G (p + q) := by
  rcases hp with ⟨g, h, hg, hh, hpq⟩
  refine ⟨g, h + q.1, hg, Mon_add hh q.2, ?_⟩
  simpa [add_assoc] using congrArg (fun x => x + q.1) hpq

lemma monomial_mem_spanMon_of_monIdeal (K : Type*) [Field K] (S : NS)
    {G : ℕ × ℕ → Prop} {p : monoid S}
    (hG : ∀ q, G q → Mon (A S) q) (hp : monIdealSet S G p) :
    monomial K S p ∈ spanMon K S G := by
  rcases hp with ⟨g, h, hg, hh, hgh⟩
  have hgmon : Mon (A S) g := hG g hg
  let gs : monoid S := ⟨g, hgmon⟩
  let hs : monoid S := ⟨h, hh⟩
  have hgen : monomial K S gs ∈ spanMon K S G := by
    apply Submodule.subset_span
    exact ⟨gs, hg, rfl⟩
  have hmul : monomial K S hs * monomial K S gs ∈ spanMon K S G :=
    Ideal.mul_mem_left (I := spanMon K S G) (a := monomial K S hs) hgen
  have hsum : hs + gs = p := by
    apply Subtype.ext
    show h + g = p.1
    rw [add_comm]
    exact hgh
  rw [monomial_mul] at hmul
  rwa [hsum] at hmul

lemma supported_monIdealSet_mul (K : Type*) [Field K] (S : NS)
    {G : ℕ × ℕ → Prop} (a x : R K S)
    (hx : x ∈ AddMonoidAlgebra.supported K K
      {p : monoid S | monIdealSet S G p}) :
    a * x ∈ AddMonoidAlgebra.supported K K
      {p : monoid S | monIdealSet S G p} := by
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
      rw [AddMonoidAlgebra.of_apply]
      rw [AddMonoidAlgebra.supported_eq_span_single] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
          rcases hy with ⟨b, hb, rfl⟩
          rw [AddMonoidAlgebra.single_mul_single]
          simp only [mul_one]
          rw [AddMonoidAlgebra.supported_eq_span_single]
          apply Submodule.subset_span
          refine ⟨m + b, ?_, rfl⟩
          simpa [add_comm] using
            monIdealSet_upward (G := G) (p := b) (q := m) hb
      | zero => simp
      | add x y hx hy ihx ihy =>
          rw [mul_add]
          exact Submodule.add_mem _ ihx ihy
      | smul r x hx ih =>
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ r ih
  | add a b ha hb =>
      rw [add_mul]
      exact Submodule.add_mem _ ha hb
  | smul r a ha =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r ha

lemma spanMon_le_supported (K : Type*) [Field K] (S : NS)
    {G : ℕ × ℕ → Prop} (hG : ∀ p, G p → Mon (A S) p) :
    (spanMon K S G).restrictScalars K ≤
      AddMonoidAlgebra.supported K K
        {p : monoid S | monIdealSet S G p} := by
  intro x hx
  change x ∈ spanMon K S G at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨p, hp, rfl⟩
      unfold monomial
      rw [AddMonoidAlgebra.supported_eq_span_single]
      apply Submodule.subset_span
      refine ⟨p, ?_, rfl⟩
      exact ⟨p.1, 0, hp, Mon_zero (A S), by simp⟩
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul a x hx ih =>
      simpa [smul_eq_mul] using
        supported_monIdealSet_mul K S (G := G) a x ih

lemma supported_le_spanMon (K : Type*) [Field K] (S : NS)
    {G : ℕ × ℕ → Prop} (hG : ∀ p, G p → Mon (A S) p) :
    AddMonoidAlgebra.supported K K
        {p : monoid S | monIdealSet S G p} ≤
      (spanMon K S G).restrictScalars K := by
  rw [AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
  rintro y ⟨p, hp, rfl⟩
  exact monomial_mem_spanMon_of_monIdeal K S hG hp

lemma spanMon_restrictScalars_eq_supported (K : Type*) [Field K] (S : NS)
    {G : ℕ × ℕ → Prop} (hG : ∀ p, G p → Mon (A S) p) :
    (spanMon K S G).restrictScalars K =
      AddMonoidAlgebra.supported K K
        {p : monoid S | monIdealSet S G p} :=
  le_antisymm (spanMon_le_supported K S hG) (supported_le_spanMon K S hG)

/-- A monomial of `R` lies in the monomial ideal generated by `G` iff its
index is divisible by a generator of `G`. -/
theorem monomial_mem_spanMon_iff (K : Type*) [Field K] (S : NS)
    {G : ℕ × ℕ → Prop} (hG : ∀ p, G p → Mon (A S) p) (p : monoid S) :
    monomial K S p ∈ spanMon K S G ↔ monIdealSet S G p := by
  constructor
  · intro hp
    have hmem : monomial K S p ∈ AddMonoidAlgebra.supported K K
        {q : monoid S | monIdealSet S G q} :=
      spanMon_le_supported K S hG hp
    by_contra hpn
    have hzero := (AddMonoidAlgebra.mem_supported'
      (R := K) (S := K) (s := {q : monoid S | monIdealSet S G q})).1 hmem p hpn
    have hcoeff : (monomial K S p).coeff p = 1 := by
      unfold monomial
      simp
    rw [hcoeff] at hzero
    exact one_ne_zero hzero
  · intro hp
    exact monomial_mem_spanMon_of_monIdeal K S hG hp

/-- Membership of a monomial in `I^(w)` agrees with the monomial generator
closure defining `I^(w)`. -/
theorem monomial_mem_I_iff (K : Type*) [Field K] (S : NS) (w : ℕ)
    (p : monoid S) :
    monomial K S p ∈ I K S w ↔ monIdeal (A S) (IGen S w) p.1 := by
  rw [I_eq_spanMon_IGen]
  exact monomial_mem_spanMon_iff K S (fun _ h => IGen_mon h) p

/-- A generator of `(U)` is a monoid element shifted by `(1,0)`. -/
lemma UIdealGen_iff_exists (S : NS) (p : ℕ × ℕ) :
    UIdealGen S p ↔ ∃ q : ℕ × ℕ, Mon (A S) q ∧ q + (1, 0) = p := by
  unfold UIdealGen Section5.UGen
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(p.1 - 1, p.2), ?_, ?_⟩
    · unfold Mon
      exact h2
    · ext <;> simp <;> omega
  · rintro ⟨q, hq, rfl⟩
    constructor
    · simp
    · have hq' : q.2 ∈ sumLe (A S) q.1 := hq
      simpa using hq'

/-- `U = t^0 u` as a monoid element `(1,0)`. -/
noncomputable abbrev uMon (S : NS) : monoid S :=
  ⟨(1, 0), mon_one_of_mem_Atilde (zero_mem_Atilde S)⟩

lemma U_eq_monomial (K : Type*) [Field K] (S : NS) :
    U K S = monomial K S (uMon S) := rfl

/-- The ideal `(U)` is the principal ideal generated by `U = t^0 u`. -/
theorem UIdeal_eq_span_U (K : Type*) [Field K] (S : NS) :
    UIdeal K S = Ideal.span {U K S} := by
  apply le_antisymm
  · unfold UIdeal
    rw [spanMon]
    apply Ideal.span_le.mpr
    rintro x ⟨p, hp, rfl⟩
    rcases (UIdealGen_iff_exists S p.1).mp hp with ⟨q, hqmon, hqp⟩
    let qs : monoid S := ⟨q, hqmon⟩
    have hU : U K S ∈ Ideal.span {U K S} :=
      Submodule.subset_span (Set.mem_singleton (U K S))
    have hprod : monomial K S qs * U K S ∈ Ideal.span {U K S} :=
      Ideal.mul_mem_left (I := Ideal.span {U K S})
        (a := monomial K S qs) hU
    rw [U_eq_monomial, monomial_mul] at hprod
    have hsum : qs + uMon S = p := by
      apply Subtype.ext
      show q + (1, 0) = p.1
      exact hqp
    rwa [hsum] at hprod
  · apply Ideal.span_le.mpr
    rintro x rfl
    have hu : monIdealSet S (UIdealGen S) (uMon S) := by
      unfold monIdealSet
      refine ⟨(1, 0), (0, 0), ?_, Mon_zero (A S), ?_⟩
      · unfold UIdealGen Section5.UGen
        constructor
        · simp
        · rw [mem_sumLe]
          exact ⟨0, le_rfl, mem_sumExact_zero.mpr rfl⟩
      · ext <;> simp
    have hmem := monomial_mem_spanMon_of_monIdeal K S
      (G := UIdealGen S) (fun _ h => UIdealGen_mon h) hu
    simpa [UIdeal, U_eq_monomial] using hmem


/-! ## Quotient basis indexed by cumulative survivors -/

/-- Good monomials for `I^(w)`: those not divisible by a generator of `I^(w)`. -/
def goodW (S : NS) (w : ℕ) : Set (monoid S) :=
  {p | ¬ monIdealSet S (IGen S w) p}

lemma goodW_factor (S : NS) (w : ℕ) {a b : monoid S}
    (hab : a + b ∈ goodW S w) : b ∈ goodW S w := by
  intro hb
  apply hab
  have h := monIdealSet_upward (G := IGen S w) (p := b) (q := a) hb
  simpa [add_comm] using h

lemma goodW_compl_eq (S : NS) (w : ℕ) :
    (goodW S w)ᶜ = {p : monoid S | monIdealSet S (IGen S w) p} := by
  ext p
  simp [goodW]

/-- The ideal `I^(w)` is the monomial bad ideal for `goodW`. -/
theorem I_eq_badIdeal (K : Type*) [Field K] (S : NS) (w : ℕ) :
    I K S w = MonomialQuotient.badIdeal (K := K) (goodW S w) := by
  apply le_antisymm
  · intro x hx
    have hxK : x ∈ (I K S w).restrictScalars K := hx
    rw [I_eq_spanMon_IGen,
      spanMon_restrictScalars_eq_supported K S (fun _ h => IGen_mon h)] at hxK
    have hxK' : x ∈ AddMonoidAlgebra.supported K K ((goodW S w)ᶜ) := by
      convert hxK using 2
      ext p
      simp [goodW]
    rw [← MonomialQuotient.restrictScalars_badIdeal_eq_supported (K := K)
      (Good := goodW S w) (fun {a b} hab => goodW_factor S w hab)] at hxK'
    exact hxK'
  · intro x hx
    have hxK : x ∈ (MonomialQuotient.badIdeal (K := K) (goodW S w)).restrictScalars K := hx
    rw [MonomialQuotient.restrictScalars_badIdeal_eq_supported (K := K)
      (Good := goodW S w) (fun {a b} hab => goodW_factor S w hab)] at hxK
    rw [goodW_compl_eq] at hxK
    rw [← spanMon_restrictScalars_eq_supported K S (fun _ h => IGen_mon h)] at hxK
    rw [← I_eq_spanMon_IGen] at hxK
    exact hxK

/-- Canonical basis of `Q_w` indexed by good monomials. -/
noncomputable def quotientBasisW (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Module.Basis {p : monoid S // p ∈ goodW S w} K (Q K S w) :=
  (MonomialQuotient.quotientBasis (K := K) (M := monoid S) (goodW S w)
      (fun {a b} hab => goodW_factor S w hab)).map
    ((Ideal.quotientEquivAlgOfEq (R₁ := K) (I_eq_badIdeal K S w)).symm.toLinearEquiv)

/-- The three bad conditions for degree `j`, exponent `ν`, level `w`
(general-`w` form of `Section5.cumBad`). -/
def cumBadW (S : NS) (w : ℕ) (j ν : ℕ) : Prop :=
  (1 ≤ j ∧ ν ∈ sumLe (A S) (j - 1)) ∨
  (S.mult ≤ ν ∧ ν - S.mult ∈ S) ∨
  (1 ≤ j ∧ ν ∈ sumExact (A S) j ∧
    j * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ ν)

/-- Survivors in degree `j` for `Q_w`. -/
noncomputable def survivorsW (S : NS) (w : ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (sumLe (A S) j).filter (fun ν => ¬ cumBadW S w j ν)

lemma mem_survivorsW {S : NS} {w j ν : ℕ} :
    ν ∈ survivorsW S w j ↔ ν ∈ sumLe (A S) j ∧ ¬ cumBadW S w j ν := by
  classical
  unfold survivorsW
  rw [Finset.mem_filter]

/-- Repackaging of good monomials as degree/exponent survivors. -/
noncomputable def goodWEquiv (S : NS) (w : ℕ) :
    (Σ j : ℕ, {ν : ℕ // ν ∈ survivorsW S w j}) ≃
      {p : monoid S // p ∈ goodW S w} where
  toFun x := by
    classical
    have hx := (mem_survivorsW).1 x.2.2
    refine ⟨⟨(x.1, x.2.1), hx.1⟩, ?_⟩
    intro hbad
    exact hx.2 ((mem_cumulative_ideal_iff_paper (S := S) w hx.1).mp hbad)
  invFun p :=
    ⟨p.1.1.1, ⟨p.1.1.2, (mem_survivorsW).2 ⟨p.1.2, by
      intro hcb
      exact p.2 ((mem_cumulative_ideal_iff_paper (S := S) w p.1.2).mpr hcb)⟩⟩⟩
  left_inv x := by
    cases x with
    | mk j ν =>
        cases ν with
        | mk ν hν => rfl
  right_inv p := by
    cases p with
    | mk p hp =>
        cases p with
        | mk val hmon =>
            cases val with
            | mk j ν => rfl


/-- Membership of a monomial of `R` in `I^(w)` in terms of the three
explicit bad conditions of `def:notation`. -/
theorem monomial_mem_I_iff_cumBadW (K : Type*) [Field K] (S : NS) (w : ℕ)
    (p : monoid S) :
    monomial K S p ∈ I K S w ↔ cumBadW S w p.1.1 p.1.2 := by
  rw [monomial_mem_I_iff]
  exact mem_cumulative_ideal_iff_paper (S := S) w p.2

/-- Graded canonical basis of `Q_w`, indexed by the degree/exponent survivor
finsets `survivorsW S w j`. -/
noncomputable def gradedQuotientBasisW (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Module.Basis (Σ j : ℕ, {ν : ℕ // ν ∈ survivorsW S w j}) K (Q K S w) :=
  (quotientBasisW K S w).reindex (goodWEquiv S w).symm

/-- Degree-zero survivors: `Q_w` always has degree-zero dimension one. -/
theorem survivorsW_zero (S : NS) (w : ℕ) : survivorsW S w 0 = {0} := by
  classical
  ext ν
  rw [mem_survivorsW, Finset.mem_singleton]
  constructor
  · rintro ⟨hν, -⟩
    exact mem_sumLe_zero.mp hν
  · intro hν
    subst hν
    refine ⟨mem_sumLe_zero.mpr rfl, ?_⟩
    rintro (h1 | h2 | h3)
    · omega
    · rcases h2 with ⟨hm, -⟩
      exact (Nat.not_lt_of_ge hm) S.mult_pos
    · omega


/-! ## Literal-definition conformance lemmas -/

lemma W_eq_literal (S : NS) :
    W S = (e S : ℤ) * (ell S : ℤ) - (c S : ℤ) := rfl

lemma W0_eq_literal (S : NS) :
    W0 S = (n S : ℤ) * (ell S : ℤ)
      - (q S : ℤ) * (d_q S : ℤ) + (rho S : ℤ) := rfl

lemma mem_L {S : NS} {x : ℕ} :
    x ∈ L S ↔ x ∈ S ∧ x < c S := by
  exact NS.mem_L (S := S)

lemma mem_Plevel {S : NS} {j x : ℕ} :
    x ∈ S.Plevel j ↔ S.IsPrimitive x ∧ S.inLevel j x := by
  rw [NS.mem_Plevel, NS.mem_primitives]
  constructor
  · rintro ⟨-, hlev, hprim⟩
    exact ⟨hprim, hlev⟩
  · rintro ⟨hprim, hlev⟩
    exact ⟨hprim.1, hlev, hprim⟩

lemma p_eq_card_Plevel (S : NS) (j : ℕ) : p S j = (S.Plevel j).card := rfl

lemma p_eq_card_of_level {S : NS} (j : ℕ) :
    p S j = ((S.levelFinset j).filter (fun x => x ∈ S.primitives)).card := by
  rw [p_eq_card_Plevel]
  rfl

/-- On a monoid element `p = (r, ν)`, the generator predicate of `J_Ap`
reduces exactly to `m ≤ ν` and `ν - m ∈ S` (the `ν ∈ r\tilde A` condition is
automatic from `p : monoid S`). -/
lemma JApGen_iff_of_mem_monoid (S : NS) (p : monoid S) :
    JApGen S (A S) p.1 ↔ S.mult ≤ p.1.2 ∧ p.1.2 - S.mult ∈ S := by
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2⟩
  · intro h
    refine ⟨?_, h.1, h.2⟩
    exact p.2

lemma JHiGen_iff (S : NS) (w : ℕ) (p : monoid S) :
    JHiGen S w p.1 ↔
      1 ≤ p.1.1 ∧ p.1.2 ∈ sumExact (A S) p.1.1 ∧
        p.1.1 * S.mult + (w - 1) * S.mult + (S.mult - S.rho) ≤ p.1.2 :=
  Iff.rfl

lemma UIdealGen_iff_shift (S : NS) (p : monoid S) :
    UIdealGen S p.1 ↔ ∃ q : monoid S, q + uMon S = p := by
  rw [UIdealGen_iff_exists]
  constructor
  · rintro ⟨q, hq, hqp⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    apply Subtype.ext
    exact hqp
  · rintro ⟨q, hq⟩
    exact ⟨q.1, q.2, by simpa using congrArg Subtype.val hq⟩

lemma U_mem_UIdeal (K : Type*) [Field K] (S : NS) :
    U K S ∈ UIdeal K S := by
  rw [UIdeal_eq_span_U]
  exact Submodule.subset_span (Set.mem_singleton (U K S))

lemma IGen_iff_section5_one (S : NS) (p : ℕ × ℕ) :
    IGen S 1 p ↔ Section5.IGen S (A S) p := by
  unfold IGen Section5.IGen UIdealGen
  rw [JHiGen_one_iff]


/-- `r \tilde A = sumLe A r`: monomials of `R` in degree `r` are sums of at
most `r` elements of `A`. -/
theorem sumExact_Atilde_eq_sumLe (S : NS) (r : ℕ) :
    sumExact (Atilde S) r = sumLe (A S) r := by
  ext ν
  rw [mem_sumLe_iff_mem_sumExact_insert_zero (A := A S)]
  rfl

lemma mem_monoid_iff_mem_Atilde_sum {S : NS} {p : ℕ × ℕ} :
    p ∈ monoid S ↔ p.2 ∈ sumExact (Atilde S) p.1 :=
  mem_monoid_iff_mem_sumExact_Atilde


/-! ## Degree-one grading conformance -/

/-- Degree of a monomial of `R`. -/
def deg (S : NS) (p : monoid S) : ℕ := p.1.1

lemma deg_add (S : NS) (p q : monoid S) : deg S (p + q) = deg S p + deg S q := rfl

lemma deg_uMon (S : NS) : deg S (uMon S) = 1 := rfl

lemma deg_gen_index (S : NS) (a : ℕ) (ha : a ∈ Atilde S) :
    deg S ⟨(1, a), mon_one_of_mem_Atilde ha⟩ = 1 := rfl

lemma ext_deg_exp (S : NS) (p q : monoid S)
    (hd : deg S p = deg S q) (he : p.1.2 = q.1.2) : p = q := by
  apply Subtype.ext
  exact Prod.ext hd he

/-- Every monomial of `R` is a product of degree-one generators indexed by a
list in `\tilde A`, whose length is its degree. -/
lemma exists_degree_one_generators (S : NS) (p : monoid S) :
    ∃ l : List ℕ, (∀ a ∈ l, a ∈ Atilde S) ∧
      l.length = deg S p ∧ l.sum = p.1.2 :=
  exists_list_Atilde_of_mem_monoid p

/-! ## Bundled conformance summary -/

/-- Semigroup-side conformance of `def:notation` with the paper. -/
theorem def_notation_semigroup_summary (S : NS) :
    A S = P S ∩ L S ∧
    n S = (P S ∩ L S).card ∧
    p_q S = (S.primitives.filter
      (fun x => S.conductor ≤ x ∧ x < S.conductor + S.mult)).card ∧
    d_q S = m S - p_q S ∧
    W S = (e S : ℤ) * (ell S : ℤ) - (c S : ℤ) ∧
    W0 S = (n S : ℤ) * (ell S : ℤ)
      - (q S : ℤ) * (d_q S : ℤ) + (rho S : ℤ) ∧
    (1 ≤ n S → (B S).card = n S - 1) ∧
    (∀ j, alpha S j = S.alpha j) ∧
    (∀ r, sumExact (Atilde S) r = sumLe (A S) r) := by
  refine ⟨A_eq_P_inter_L S, n_eq_card_P_inter_L S, p_q_eq_card_interval S,
    d_q_eq_m_sub_p_q S, W_eq_literal S, W0_eq_literal S, ?_, ?_, ?_⟩
  · intro hn
    exact card_B_eq_n_sub_one hn
  · intro j
    exact alpha_eq_ns_alpha S j
  · intro r
    exact sumExact_Atilde_eq_sumLe S r

/-- Algebra-side conformance of `def:notation` with the paper: literal ideal
`I^(w) = J_Ap + J_hi^(w) + (U)` equals the monomial bad ideal and its quotient
has a graded canonical basis indexed by the survivor finsets. -/
theorem def_notation_algebra_summary (K : Type*) [Field K] (S : NS) (w : ℕ) :
    I K S w = spanMon K S (IGen S w) ∧
    UIdeal K S = Ideal.span {U K S} ∧
    I K S w = MonomialQuotient.badIdeal (K := K) (goodW S w) ∧
    (∀ p : monoid S, monomial K S p ∈ I K S w ↔
      cumBadW S w p.1.1 p.1.2) ∧
    (survivorsW S w 0 = {0}) := by
  refine ⟨I_eq_spanMon_IGen K S w, UIdeal_eq_span_U K S,
    I_eq_badIdeal K S w, ?_, survivorsW_zero S w⟩
  intro p
  exact monomial_mem_I_iff_cumBadW K S w p


lemma Xlevel_eq_empty_of_gt {S : NS} {j : ℕ} (hj : S.q < j) :
    S.Xlevel j = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  rcases (NS.mem_Xlevel.mp hx) with ⟨hAp, hlev⟩
  have hlt := S.apery_lt_conductor_add_mult ((S.mem_apery).mp hAp)
  unfold NS.inLevel at hlev
  have hjle : S.q + 1 ≤ j := hj
  have hqm : (S.q + 1) * S.mult ≤ j * S.mult :=
    Nat.mul_le_mul_right S.mult hjle
  have hsub : (S.q + 1) * S.mult - S.rho ≤ j * S.mult - S.rho :=
    Nat.sub_le_sub_right hqm S.rho
  rw [S.q_succ_mul_sub_rho] at hsub
  omega

/-- `X_j` agrees with the piecewise `aperyLevel` convention used in
`Depth5Bands`: `X_q = X_q \ P`, and `X_j = Xlevel j` otherwise. -/
lemma X_eq_aperyLevel (S : NS) (j : ℕ) :
    X S j = if j = S.q then S.XqMinusP else S.Xlevel j := by
  by_cases hjlt : j < S.q
  · have hne : j ≠ S.q := Nat.ne_of_lt hjlt
    simp [X, hjlt, hne]
  · by_cases hjeq : j = S.q
    · subst hjeq
      simp [X]
    · have hjgt : S.q < j := by omega
      have hX : X S j = ∅ := X_eq_empty_of_gt hjgt
      have hXl : S.Xlevel j = ∅ := Xlevel_eq_empty_of_gt hjgt
      simp [hX, hXl, hjeq]

lemma mem_goodW_iff {S : NS} {w : ℕ} {p : monoid S} :
    p ∈ goodW S w ↔ ¬ cumBadW S w p.1.1 p.1.2 := by
  constructor
  · intro h hbad
    exact h ((mem_cumulative_ideal_iff_paper (S := S) w p.2).mpr hbad)
  · intro h hbad
    exact h ((mem_cumulative_ideal_iff_paper (S := S) w p.2).mp hbad)


/-! ## Reconciliation with the existing band development -/

lemma cumBadW_eq_bandBad (S : NS) (w j ν : ℕ) :
    cumBadW S w j ν ↔ Depth5Bands.bandBad S (A S) w j ν := Iff.rfl

lemma JHiGen_eq_JHiBandGen (S : NS) (w : ℕ) (p : ℕ × ℕ) :
    JHiGen S w p ↔ Depth5Bands.JHiBandGen S (A S) w p := Iff.rfl

lemma IGen_eq_IGenBand (S : NS) (w : ℕ) (p : ℕ × ℕ) :
    IGen S w p ↔ Depth5Bands.IGenBand S (A S) w p := Iff.rfl

lemma goodW_eq_bandGood (S : NS) (w : ℕ) :
    goodW S w = {p : monoid S |
      ¬ Depth5Bands.bandBad S (A S) w p.1.1 p.1.2} := by
  ext p
  change p ∈ goodW S w ↔ ¬ Depth5Bands.bandBad S (A S) w p.1.1 p.1.2
  rw [mem_goodW_iff, cumBadW_eq_bandBad]

lemma survivorsW_eq_bandSurv (S : NS) (w j : ℕ) :
    survivorsW S w j = Depth5Gen.bandSurv S (A S) w j := by
  classical
  ext ν
  simp only [mem_survivorsW, Depth5Gen.mem_bandSurv, cumBadW_eq_bandBad]

/-- The literal ideal `I^(w) = J_Ap + J_hi^(w) + (U)` equals the monomial
`badIdeal` used by the band development (`bandBad`). -/
lemma I_eq_badIdeal_bandGood (K : Type*) [Field K] (S : NS) (w : ℕ) :
    I K S w = MonomialQuotient.badIdeal (K := K)
      {p : monoid S | ¬ Depth5Bands.bandBad S (A S) w p.1.1 p.1.2} := by
  rw [I_eq_badIdeal, goodW_eq_bandGood]


/-- No surviving monomial of `Q_w` has degree strictly larger than `q`. -/
theorem survivorsW_eq_empty_of_gt {S : NS} {w j : ℕ} (hj : S.q < j) :
    survivorsW S w j = ∅ := by
  classical
  ext ν
  simp only [Finset.notMem_empty, iff_false]
  intro hν
  rcases (mem_survivorsW).mp hν with ⟨hLe, hnotbad⟩
  have hj1 : 1 ≤ j := by have := S.q_pos; omega
  have hnotprev : ν ∉ sumLe (A S) (j - 1) := by
    intro hp
    exact hnotbad (Or.inl ⟨hj1, hp⟩)
  rw [mem_sumLe] at hLe
  rcases hLe with ⟨s, hs, hνs⟩
  have hsj : s = j := by
    by_contra hne
    have hslt : s < j := lt_of_le_of_ne hs hne
    exact hnotprev (mem_sumLe.mpr ⟨s, by omega, hνs⟩)
  have hνj : ν ∈ sumExact (A S) j := by rwa [hsj] at hνs
  have hνge : j * S.mult ≤ ν :=
    sumExact_ge (fun a ha => A_ge_m ha) hνj
  have hmle : S.mult ≤ ν := by
    have h1 : 1 * S.mult ≤ j * S.mult :=
      Nat.mul_le_mul_right S.mult hj1
    rw [one_mul] at h1
    exact Nat.le_trans h1 hνge
  have hdecomp : (j - 1) * S.mult + S.mult = j * S.mult := by
    calc
      (j - 1) * S.mult + S.mult
          = (j - 1) * S.mult + 1 * S.mult := by rw [one_mul]
      _ = ((j - 1) + 1) * S.mult := by rw [Nat.add_mul]
      _ = j * S.mult := by rw [Nat.sub_add_cancel hj1]
  have hsubge : (j - 1) * S.mult ≤ ν - S.mult := by omega
  have hqge : S.q ≤ j - 1 := by omega
  have hqmul : S.q * S.mult ≤ (j - 1) * S.mult :=
    Nat.mul_le_mul_right S.mult hqge
  have hcond : S.conductor ≤ ν - S.mult := by
    have hc := S.conductor_le_q_mul
    exact Nat.le_trans hc (Nat.le_trans hqmul hsubge)
  have hsubS : ν - S.mult ∈ S := S.mem_of_conductor_le hcond
  exact hnotbad (Or.inr (Or.inl ⟨hmle, hsubS⟩))


/-- Forget the finite degree bound: `j < q+1` to all degrees. -/
noncomputable def gradedIndexUnfin (S : NS) (w : ℕ)
    (x : Σ j : Fin (S.q + 1), {ν : ℕ // ν ∈ survivorsW S w j.1}) :
    Σ j : ℕ, {ν : ℕ // ν ∈ survivorsW S w j} :=
  ⟨x.1.1, x.2⟩

/-- Extend a survivor of degree at most `q` to the all-degrees sigma type. -/
noncomputable def gradedIndexFin (S : NS) (w : ℕ)
    (x : Σ j : ℕ, {ν : ℕ // ν ∈ survivorsW S w j}) :
    Σ j : Fin (S.q + 1), {ν : ℕ // ν ∈ survivorsW S w j.1} := by
  classical
  by_cases h : x.1 < S.q + 1
  · exact ⟨⟨x.1, h⟩, x.2⟩
  · exfalso
    have hgt : S.q < x.1 := by omega
    rcases x with ⟨j, ν⟩
    set n : ℕ := (ν : ℕ) with hn
    have hmem : n ∈ survivorsW S w j := by
      rw [hn]
      exact ν.2
    rw [survivorsW_eq_empty_of_gt hgt] at hmem
    exact Finset.notMem_empty _ hmem

/-- Equivalence between the finite index `j < q+1` and the full degree index
(all degrees `> q` have empty survivor fibres). -/
noncomputable def gradedIndexEquiv (S : NS) (w : ℕ) :
    (Σ j : Fin (S.q + 1), {ν : ℕ // ν ∈ survivorsW S w j.1}) ≃
      (Σ j : ℕ, {ν : ℕ // ν ∈ survivorsW S w j}) where
  toFun := gradedIndexUnfin S w
  invFun := gradedIndexFin S w
  left_inv x := by
    rcases x with ⟨j, ν⟩
    dsimp only [gradedIndexUnfin, gradedIndexFin]
    rw [dif_pos j.2]
  right_inv x := by
    classical
    rcases x with ⟨j, ν⟩
    by_cases h : j < S.q + 1
    · dsimp only [gradedIndexUnfin, gradedIndexFin]
      rw [dif_pos h]
    · exfalso
      have hgt : S.q < j := by omega
      set n : ℕ := (ν : ℕ) with hn
      have hmem : n ∈ survivorsW S w j := by
        rw [hn]
        exact ν.2
      rw [survivorsW_eq_empty_of_gt hgt] at hmem
      exact Finset.notMem_empty _ hmem

/-- Finite-support graded canonical basis of `Q_w`. -/
noncomputable def gradedQuotientBasisWFin (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Module.Basis (Σ j : Fin (S.q + 1), {ν : ℕ // ν ∈ survivorsW S w j.1}) K
      (Q K S w) :=
  (gradedQuotientBasisW K S w).reindex (gradedIndexEquiv S w).symm

/-- `Q_w` is finite-dimensional, with dimension the sum of the survivor counts
in degrees `0..q`. -/
theorem finrank_Q_eq_sum_survivors (K : Type*) [Field K] (S : NS) (w : ℕ) :
    Module.finrank K (Q K S w) =
      ∑ j ∈ Finset.range (S.q + 1), (survivorsW S w j).card := by
  classical
  rw [Module.finrank_eq_card_basis (gradedQuotientBasisWFin K S w)]
  rw [Fintype.card_sigma]
  have hterm : ∀ j : Fin (S.q + 1),
      Fintype.card {ν : ℕ // ν ∈ survivorsW S w j.1} =
        (survivorsW S w j.1).card := fun j => Fintype.card_coe _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => (survivorsW S w j).card) (S.q + 1)]

end Paper30Notation
end NumericalSemigroup
