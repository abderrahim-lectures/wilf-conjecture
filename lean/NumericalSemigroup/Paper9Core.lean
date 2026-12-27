import NumericalSemigroup.Paper7GapJ
import NumericalSemigroup.Paper8Recalled
import NumericalSemigroup.Paper7Truncation
import NumericalSemigroup.Paper5Audit
import NumericalSemigroup.Paper31Core
import NumericalSemigroup.N2Semigroup

/-!
# Paper 9: recalled results and core arithmetic definitions

This module packages the ten recalled results of Paper 9 under stable
`NumericalSemigroup.Paper9` names, proves `lem:apersum`, and records the
paper's core reduced arithmetic: `δ`, `D = H - n`, `m₀`, `A₀`, `B₀`, the
integer floor/ceiling divisions, and the interval endpoints `p_min`, `p_max`.
External recalled inputs remain explicit hypotheses (`Paper7.RecQ3W0Nonneg`
for `thm:topheavy`, `Paper31.RecKliem` restricted to `m ≤ 19` for
`prop:kliem`).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper9

/-! ## Recalled `prop:45` and `prop:22` -/

/-- Recalled `prop:45` (Eliahou 2018, Proposition 4.5): for depth `q ≥ 2`,
`d_q = ∑_{i=0}^q α_i` and `|L(S)| = ∑_{i=0}^{q-1} (q-i) α_i`, with `α_0 = 1`.
The range hypothesis `2 ≤ S.q` is the established project range. -/
theorem prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i ∧
    S.alpha 0 = 1 :=
  Paper8.prop_45 S hq

/-- Recalled `prop:22` (Eliahou--Fromentin 2019, Proposition 2.2):
`W(S) = W_0(S) + p_q(|L| - q)`. -/
theorem prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) :=
  Paper8.prop_22 S

/-! ## Recalled `lem:expansion` and the depth-four slack identity -/

/-- Recalled `lem:expansion`: the two forms of the general-profile expansion
of `W_0 - ρ`, with `b_j = ∑_{r≥2} β_{j,r}`, `L_p`, `D = ∑_{j=2}^q b_j` and
`J = ∑_{j=2}^q j b_j` represented by the established project quantities
`GeneralProfileBands.bLevel`, `Lp`, `Dtotal`, `Jtotal`. -/
theorem lem_expansion (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ))) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) ∧
    S.W0 - (S.rho : ℤ) =
      (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Lp S : ℤ) +
        ((S.Pleft.card : ℤ) - 1) * (S.q : ℤ) *
          (GeneralProfileBands.Dtotal S : ℤ) -
        (S.Pleft.card : ℤ) * (GeneralProfileBands.Jtotal S : ℤ) :=
  Paper5Audit.lem_expansion S hq

/-- Equation `(eq:q4slack)`: the depth-four form of `lem:expansion`,
`W_0(S) - ρ = 4(n-1) + (3n-4)α_1 + (2n-4)α_2 + (n-4)α_3 - 4α_4`. -/
theorem q4_slack (S : NS) (hq : S.q = 4) :
    S.W0 - (S.rho : ℤ) =
      (4 : ℤ) * ((S.Pleft.card : ℤ) - 1) +
        ((3 : ℤ) * (S.Pleft.card : ℤ) - 4) * (S.alpha 1 : ℤ) +
        ((2 : ℤ) * (S.Pleft.card : ℤ) - 4) * (S.alpha 2 : ℤ) +
        ((S.Pleft.card : ℤ) - 4) * (S.alpha 3 : ℤ) -
        (4 : ℤ) * (S.alpha 4 : ℤ) := by
  have hq2 : 2 ≤ S.q := by omega
  have h45 := prop_45 S hq2
  have hdq := h45.1
  have hL := h45.2.1
  have hα0 := h45.2.2
  rw [hq] at hdq hL
  have hL4 : S.L.card =
      4 + 3 * S.alpha 1 + 2 * S.alpha 2 + S.alpha 3 := by
    rw [hL]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hα0]
    ring
  have hdq5 : S.dq = 1 + S.alpha 1 + S.alpha 2 + S.alpha 3 + S.alpha 4 := by
    rw [hdq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hα0]
  have hL4Z : (S.L.card : ℤ) =
      4 + 3 * (S.alpha 1 : ℤ) + 2 * (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) := by
    exact_mod_cast hL4
  have hdq5Z : (S.dq : ℤ) =
      1 + (S.alpha 1 : ℤ) + (S.alpha 2 : ℤ) + (S.alpha 3 : ℤ) + (S.alpha 4 : ℤ) := by
    exact_mod_cast hdq5
  unfold NS.W0
  rw [hq, hL4Z, hdq5Z]
  ring

/-! ## Recalled conductor truncation results -/

/-- Recalled `lem:trunc`: the conductor truncation `T` is a numerical semigroup
of depth `q-1` with the same multiplicity and `ρ`, and its primitive and
Apéry levels agree with those of `S` in levels `0, …, q-2`. -/
theorem lem_trunc (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.mult = S.mult ∧
    T.conductor = S.conductor - S.mult ∧
    T.q = S.q - 1 ∧
    T.rho = S.rho ∧
    (∀ j, j ≤ S.q - 2 → T.Plevel j = S.Plevel j) ∧
    (∀ j, j ≤ S.q - 2 → T.Xlevel j = S.Xlevel j) :=
  Paper7.lem_truncation S hq

/-- The truncation carrier has exactly the paper's form
`T = (S ∩ [0, c-m)) ∪ [c-m, ∞)`. -/
theorem lem_trunc_mem (S : NS) (hq : 4 ≤ S.q) (x : ℕ) :
    x ∈ GeneralTruncation.truncNS S hq ↔
      (x < S.conductor - S.mult ∧ x ∈ S) ∨
        S.conductor - S.mult ≤ x :=
  GeneralTruncation.mem_truncNS_iff hq x

/-- Recalled `lem:truncinv`, the five invariant changes under truncation. -/
theorem lem_truncinv (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - Paper7.H S ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    Paper7.n T = Paper7.n S - S.p (S.q - 1) := by
  intro T
  have h := Paper7.lem_truncinv S hq
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1⟩

/-- Full packaged `lem:truncinv` including `T.q = q-1` and the cast form
of `|L(S)| - |L(T)| = H`. -/
theorem lem_truncinv_full (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    T.q = S.q - 1 ∧
    T.p (S.q - 1) = S.p (S.q - 1) + S.p S.q + S.alpha S.q ∧
    T.alpha (S.q - 1) = S.alpha (S.q - 1) - S.p (S.q - 1) ∧
    T.L.card = S.L.card - Paper7.H S ∧
    (S.L.card : ℤ) - (T.L.card : ℤ) = (Paper7.H S : ℤ) ∧
    T.embeddingDim = S.embeddingDim + S.alpha S.q ∧
    Paper7.n T = Paper7.n S - S.p (S.q - 1) ∧
    T.Pleft.card = S.Pleft.card - S.p (S.q - 1) :=
  Paper7.lem_truncinv S hq

/-- Recalled `lem:truncW`: both exact Wilf-number differences under
conductor truncation. -/
theorem lem_truncW (S : NS) (hq : 4 ≤ S.q) :
    let T := GeneralTruncation.truncNS S hq
    S.W0 - T.W0 =
      (S.p (S.q - 1) : ℤ) * (S.L.card : ℤ) +
        ((S.Pleft.card : ℤ) - (S.p (S.q - 1) : ℤ) - 1) * (Paper7.H S : ℤ) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.q : ℤ) - 1) * (S.p (S.q - 1) : ℤ) ∧
    S.W - T.W =
      (S.embeddingDim : ℤ) * (Paper7.H S : ℤ) - (S.mult : ℤ) -
        (S.alpha S.q : ℤ) * (T.L.card : ℤ) :=
  Paper7.lem_truncW S hq

/-! ## Recalled `thm:topheavy`, `lem:profile`, `lem:topstrip`, `prop:kliem` -/

/-- Recalled `thm:topheavy`, conditional on the explicit recalled depth-three
input `Paper7.RecQ3W0Nonneg` (Eliahou--Fromentin Theorem 1.3): every
minimal-depth counterexample has `q ≥ 4` and `α_q ≥ 1`. -/
theorem thm_topheavy (h3 : Paper7.RecQ3W0Nonneg) (S : NS)
    (hmin : Paper7.IsMinimalCounterexample S) :
    4 ≤ S.q ∧ 1 ≤ S.alpha S.q :=
  Paper7.thm_topheavy h3 S hmin

/-- Recalled `lem:profile`: `|L(T)| ≥ 1 + ∑_{j=1}^{q-2} (q-1-j) p_j`. -/
theorem lem_profile (S : NS) (hq : 4 ≤ S.q) :
    1 + ∑ j ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - j) * S.p j ≤
      (GeneralTruncation.truncNS S hq).L.card :=
  Paper7.lem_profile S hq

/-- Recalled `lem:topstrip`: `D ∩ I_q` is the disjoint union of `X_q ∩ D`
and the translated Apéry levels `X_i + (q-i)m`, `0 ≤ i ≤ q-1`. -/
theorem lem_topstrip (S : NS) (hq : 2 ≤ S.q) :
    Paper7.Dset S ∩ {z | S.inLevel S.q z} = Paper7.topDecomp S ∧
      Disjoint {z | z ∈ S.XqMinusP}
        (⋃ i ∈ Finset.range S.q, Paper7.topTranslate S i) ∧
      ∀ i ∈ Finset.range S.q, ∀ j ∈ Finset.range S.q, i ≠ j →
        Disjoint (Paper7.topTranslate S i) (Paper7.topTranslate S j) :=
  Paper7.lem_topstrip_disjoint_union S hq

/-- The multiplicity-at-most-19 specialization of Kliem's recalled theorem. -/
def RecKliemSmall : Prop :=
  ∀ S : NS, S.mult ≤ 19 → 0 ≤ S.W

/-- The full recalled `Paper31.RecKliem` implies its multiplicity-19
specialization. -/
theorem recKliemSmall_of_recKliem (hK : Paper31.RecKliem) : RecKliemSmall :=
  fun S hm => hK S (Or.inr (Or.inr (Or.inr (Or.inr hm))))

/-- Recalled `prop:kliem`, restricted exactly to multiplicity at most 19,
from the explicit recalled predicate `Paper31.RecKliem` (never an assumed primitive). -/
theorem prop_kliem (hK : Paper31.RecKliem) (S : NS) (hm : S.mult ≤ 19) :
    0 ≤ S.W :=
  recKliemSmall_of_recKliem hK S hm

/-- Recalled `prop:kliem` from the specialized explicit predicate
`RecKliemSmall`. -/
theorem prop_kliem_small (hK : RecKliemSmall) (S : NS) (hm : S.mult ≤ 19) :
    0 ≤ S.W :=
  hK S hm

/-! ## `lem:apersum` -/

/-- The left summand of an Apéry sum is Apéry. -/
lemma isApery_of_add_left {S : NS} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hAp : S.IsApery (a + b)) : S.IsApery a :=
  N2Semigroup.isApery_of_add ha hb hAp

/-- The right summand of an Apéry sum is Apéry. -/
lemma isApery_of_add_right {S : NS} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hAp : S.IsApery (a + b)) : S.IsApery b := by
  rw [Nat.add_comm a b] at hAp
  exact N2Semigroup.isApery_of_add hb ha hAp

/-- **`lem:apersum`**: if `x ∈ Ap(S,m)` is decomposed as `x = a + b` with
`a, b ∈ S^*`, then `a, b ∈ Ap(S,m)`. -/
theorem lem_apersum {S : NS} {x a b : ℕ}
    (hx : x ∈ S.apery) (ha : a ∈ S) (hb : b ∈ S)
    (_ha0 : 0 < a) (_hb0 : 0 < b) (hxab : x = a + b) :
    a ∈ S.apery ∧ b ∈ S.apery := by
  have hAp : S.IsApery (a + b) := by
    rw [← hxab]
    exact (S.mem_apery).1 hx
  exact ⟨(S.mem_apery).2 (isApery_of_add_left ha hb hAp),
    (S.mem_apery).2 (isApery_of_add_right ha hb hAp)⟩

/-- Existential form of `lem:apersum`: every decomposable Apéry element is a
sum of two nonzero Apéry elements. -/
theorem lem_apersum_exists {S : NS} {x : ℕ}
    (hx : x ∈ S.apery) (hxD : x ∈ Paper7.Dset S) :
    ∃ a b : ℕ, a ∈ S.apery ∧ b ∈ S.apery ∧ 0 < a ∧ 0 < b ∧ x = a + b := by
  rcases hxD with ⟨a, b, ha, hb, ha0, hb0, rfl⟩
  have h := lem_apersum hx ha hb ha0 hb0 rfl
  exact ⟨a, b, h.1, h.2, ha0, hb0, rfl⟩

/-! ## Core Paper 9 arithmetic -/

/-- `H = ∑_{i=0}^{q-1} α_i(S)`. -/
noncomputable abbrev H (S : NS) : ℕ := Paper7.H S

/-- `n = |P ∩ L|`. -/
noncomputable abbrev n (S : NS) : ℕ := S.Pleft.card

/-- `e = |P|`, the embedding dimension. -/
noncomputable abbrev e (S : NS) : ℕ := S.embeddingDim

/-- `D = S^* + S^*`, the set of decomposable elements of `S`. -/
abbrev Dset (S : NS) : Set ℕ := Paper7.Dset S

/-- A concentrated profile: `p_j = 0` for `2 ≤ j ≤ q-1`. -/
def IsConcentrated (S : NS) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ S.q - 1 → S.p j = 0

/-- Reduced top-heavy parameter `A₀` in integer form. -/
def A0 (q n D δ αq : ℤ) : ℤ :=
  (q - n) * D + q * αq - n * (n - 1 + δ)

/-- Reduced top-heavy parameter `B₀` in integer form. -/
def B0 (q n D δ αq : ℤ) : ℤ :=
  (q - 1) * D - (n + αq) * δ

/-- Reduced multiplicity `m₀ = H + α_q`. -/
def m0 (H αq : ℤ) : ℤ := H + αq

/-- `A = q m - e |L|`, so `W(S) = ρ - A`. -/
def wilfA (q m e L : ℤ) : ℤ := q * m - e * L

/-- `B = (q-1)m - (e+α_q)|L(T)|`, so `W(T) = ρ - B`. -/
def truncB (q m e αq LT : ℤ) : ℤ := (q - 1) * m - (e + αq) * LT

/-- The elimination identity `A₀ - B₀ = α_q(q+δ) - (n-1)(n+D)`. -/
lemma A0_sub_B0 (q n D δ αq : ℤ) :
    A0 q n D δ αq - B0 q n D δ αq =
      αq * (q + δ) - (n - 1) * (n + D) := by
  unfold A0 B0
  ring

/-- Expansion of `A = q m - e |L|` in the reduced parameters, with
`H = n + D`, `m = H + α_q + p_q`, `e = n + p_q`, `|L| = H+q-1+δ`. -/
lemma wilfA_reduced (q n H D δ αq pq : ℤ) (hD : D = H - n) :
    wilfA q (H + αq + pq) (n + pq) (H + q - 1 + δ) =
      A0 q n D δ αq - pq * (H + δ - 1) := by
  subst D
  unfold wilfA A0
  ring

/-- Expansion of `B = (q-1)m - (e+α_q)|L(T)|` in the reduced parameters. -/
lemma truncB_reduced (q n H D δ αq pq : ℤ) (hD : D = H - n) :
    truncB q (H + αq + pq) (n + pq) αq (q - 1 + δ) =
      B0 q n D δ αq - pq * δ := by
  subst D
  unfold truncB B0
  ring

/-- `L_T = |L(T)|` for the conductor truncation `T`. -/
noncomputable abbrev Ltrunc (S : NS) (hq : 4 ≤ S.q) : ℕ :=
  (GeneralTruncation.truncNS S hq).L.card

/-- `δ = |L(T)| - (q-1)`, the truncation length excess. -/
noncomputable def delta (S : NS) (hq : 4 ≤ S.q) : ℕ :=
  Ltrunc S hq - (S.q - 1)

/-- `D = H - n = ∑_{j=2}^{q-1} (α_j - p_j)`. -/
noncomputable def Dred (S : NS) : ℕ := H S - n S

/-- `m₀ = H + α_q`. -/
noncomputable def m0S (S : NS) : ℕ := H S + S.alpha S.q

/-- The Paper 9 substitution `m = m₀ + p_q`. -/
lemma mult_eq_m0S_add_pq (S : NS) (hq : 2 ≤ S.q) :
    S.mult = m0S S + S.p S.q := by
  have h := Paper7.lem_rewrite S hq
  unfold m0S H
  omega

/-- The Paper 9 substitution `e = n + p_q`. -/
lemma embeddingDim_eq_n_add_pq (S : NS) :
    S.embeddingDim = n S + S.p S.q :=
  S.embeddingDim_eq_Pleft_add_pq

/-- `|L(S)| = H + |L(T)|`. -/
lemma L_card_eq_H_add_Ltrunc (S : NS) (hq : 4 ≤ S.q) :
    S.L.card = H S + Ltrunc S hq := by
  have h := Paper7.truncNS_L_card_diff S hq
  have h' : (S.L.card : ℤ) = (H S : ℤ) + (Ltrunc S hq : ℤ) := by
    unfold Ltrunc H
    linarith
  exact_mod_cast h'

/-- `|L(T)| = q - 1 + δ` for depth at least four. -/
lemma Ltrunc_eq_q_sub_one_add_delta (S : NS) (hq : 4 ≤ S.q) :
    Ltrunc S hq = (S.q - 1) + delta S hq := by
  unfold delta
  have hT : (GeneralTruncation.truncNS S hq).q = S.q - 1 :=
    GeneralTruncation.truncNS_q S hq
  have hqT : 2 ≤ (GeneralTruncation.truncNS S hq).q := by omega
  have hL := N2Assembly.L_card_eq_sum_alpha
    (GeneralTruncation.truncNS S hq) hqT
  have h0 : 0 ∈ Finset.range (GeneralTruncation.truncNS S hq).q :=
    Finset.mem_range.mpr (by omega)
  have hterm : ((GeneralTruncation.truncNS S hq).q - 0) *
      (GeneralTruncation.truncNS S hq).alpha 0 ≤
      ∑ i ∈ Finset.range (GeneralTruncation.truncNS S hq).q,
        ((GeneralTruncation.truncNS S hq).q - i) *
          (GeneralTruncation.truncNS S hq).alpha i :=
    Finset.single_le_sum (f := fun i =>
      ((GeneralTruncation.truncNS S hq).q - i) *
        (GeneralTruncation.truncNS S hq).alpha i)
      (fun i _ => Nat.zero_le _) h0
  have hα0 : (GeneralTruncation.truncNS S hq).alpha 0 = 1 :=
    Paper7.alpha_zero (GeneralTruncation.truncNS S hq) (by omega)
  have hle : (S.q - 1) ≤ Ltrunc S hq := by
    change (S.q - 1) ≤ (GeneralTruncation.truncNS S hq).L.card
    rw [hL]
    simpa [hα0, hT] using hterm
  exact (Nat.add_sub_of_le hle).symm

/-- The Paper 9 identity `|L(S)| = H + q - 1 + δ`. -/
lemma L_card_eq_H_add_q_sub_one_add_delta (S : NS) (hq : 4 ≤ S.q) :
    S.L.card = H S + (S.q - 1) + delta S hq := by
  have h := L_card_eq_H_add_Ltrunc S hq
  have hdelta := Ltrunc_eq_q_sub_one_add_delta S hq
  rw [h, hdelta]
  omega

/-- `Dred S = ∑_{j=2}^{q-1} (α_j - p_j)` for depth at least two. -/
lemma Dred_eq_sum (S : NS) (hq : 2 ≤ S.q) :
    Dred S = ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j) := by
  have hH : Paper7.H S = 1 + ∑ j ∈ Finset.Icc 1 (S.q - 1), S.alpha j :=
    Paper7.H_eq_one_add_sum_alpha S hq
  have hn : S.Pleft.card = ∑ j ∈ Finset.Icc 1 (S.q - 1), S.p j :=
    Paper7.Pleft_card_eq_sum_p S hq
  have hα1 : S.alpha 1 = S.p 1 - 1 := (Paper7.lem_alpha S hq).2.1
  have hp1 : 1 ≤ S.p 1 := by
    have := GeneralProfileBands.p_one_eq_alpha_one_add_one S hq
    omega
  have hsplit : Finset.Icc 1 (S.q - 1) =
      insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
  have hrest : ∀ j ∈ Finset.Icc 2 (S.q - 1), S.p j ≤ S.alpha j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact (Paper7.lem_alpha S hq).2.2 j hj'.1 (by omega)
  have hH' : Paper7.H S = 1 + S.alpha 1 +
      ∑ j ∈ Finset.Icc 2 (S.q - 1), S.alpha j := by
    rw [hH, hsplit, Finset.sum_insert hnot]
    ring
  have hn' : S.Pleft.card = S.p 1 +
      ∑ j ∈ Finset.Icc 2 (S.q - 1), S.p j := by
    rw [hn, hsplit, Finset.sum_insert hnot]
  have hsum := Finset.sum_tsub_distrib (s := Finset.Icc 2 (S.q - 1))
    (f := fun j => S.alpha j) (g := fun j => S.p j) hrest
  change Paper7.H S - S.Pleft.card =
    ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j)
  rw [hH', hn', hα1, hsum]
  omega

/-! ## Integer floor and ceiling division -/

/-- Integer ceiling division by a positive integer, expressed through `ℚ`. -/
noncomputable def ceilDiv (a b : ℤ) : ℤ := ⌈(a : ℚ) / (b : ℚ)⌉

/-- Integer floor division by a positive integer, expressed through `ℚ`. -/
noncomputable def floorDiv (a b : ℤ) : ℤ := ⌊(a : ℚ) / (b : ℚ)⌋

/-- `ceilDiv a b ≤ z` iff `a ≤ b z` (for `0 < b`). -/
lemma ceilDiv_le_iff {a b z : ℤ} (hb : 0 < b) :
    ceilDiv a b ≤ z ↔ a ≤ b * z := by
  unfold ceilDiv
  rw [Int.ceil_le]
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  constructor
  · intro h
    have h' : (a : ℚ) ≤ (z : ℚ) * (b : ℚ) := by
      rwa [div_le_iff₀ hbQ] at h
    have h'' : (a : ℚ) ≤ ((b * z : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h''
  · intro h
    rw [div_le_iff₀ hbQ]
    have h' : (a : ℚ) ≤ ((b * z : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at h'
    linarith

/-- `z < ceilDiv a b` iff `b z < a` (for `0 < b`). -/
lemma lt_ceilDiv_iff {a b z : ℤ} (hb : 0 < b) :
    z < ceilDiv a b ↔ b * z < a := by
  have h : z < ceilDiv a b ↔ ¬ (ceilDiv a b ≤ z) := by omega
  rw [h, ceilDiv_le_iff hb]
  omega

/-- `z ≤ ceilDiv a b` iff `b (z-1) < a` (for `0 < b`). -/
lemma le_ceilDiv_iff {a b z : ℤ} (hb : 0 < b) :
    z ≤ ceilDiv a b ↔ b * (z - 1) < a := by
  have h : z ≤ ceilDiv a b ↔ z - 1 < ceilDiv a b := by omega
  rw [h, lt_ceilDiv_iff hb]

/-- `floorDiv a b ≤ z` iff `a < b (z+1)` (for `0 < b`). -/
lemma floorDiv_le_iff {a b z : ℤ} (hb : 0 < b) :
    floorDiv a b ≤ z ↔ a < b * (z + 1) := by
  unfold floorDiv
  rw [Int.floor_le_iff]
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  constructor
  · intro h
    have h' : (a : ℚ) < ((z : ℚ) + 1) * (b : ℚ) := by
      rwa [div_lt_iff₀ hbQ] at h
    have h'' : (a : ℚ) < ((b * (z + 1) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h''
  · intro h
    rw [div_lt_iff₀ hbQ]
    have h' : (a : ℚ) < ((b * (z + 1) : ℤ) : ℚ) := by exact_mod_cast h
    push_cast at h'
    linarith

/-- `z ≤ floorDiv a b` iff `b z ≤ a` (for `0 < b`). -/
lemma le_floorDiv_iff {a b z : ℤ} (hb : 0 < b) :
    z ≤ floorDiv a b ↔ b * z ≤ a := by
  unfold floorDiv
  rw [Int.le_floor]
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  constructor
  · intro h
    have h' : (z : ℚ) * (b : ℚ) ≤ (a : ℚ) := by
      rwa [le_div_iff₀ hbQ] at h
    have h'' : ((b * z : ℤ) : ℚ) ≤ (a : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h''
  · intro h
    rw [le_div_iff₀ hbQ]
    have h' : ((b * z : ℤ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast h
    push_cast at h'
    linarith

/-- `floorDiv a b < z` iff `a < b z` (for `0 < b`). -/
lemma floorDiv_lt_iff {a b z : ℤ} (hb : 0 < b) :
    floorDiv a b < z ↔ a < b * z := by
  have h : floorDiv a b < z ↔ ¬ (z ≤ floorDiv a b) := by omega
  rw [h, le_floorDiv_iff hb]
  omega

/-! ## The `p_min`, `p_max` interval endpoints -/

/-- The generic upper endpoint `p_max` of the admissible `p_q` interval. -/
noncomputable def pMaxGen (q n H D δ αq : ℤ) : ℤ :=
  min (floorDiv (A0 q n D δ αq - 1) (H + δ - 1))
      (floorDiv (A0 q n D δ αq - B0 q n D δ αq - 1) (H - 1))

/-- The generic lower endpoint `p_min` of the admissible `p_q` interval. -/
noncomputable def pMinGen (q n H D δ αq : ℤ) : ℤ :=
  max 0 (ceilDiv (B0 q n D δ αq - m0 H αq + 1) (δ + 1))

/-- The paper's `A₀` evaluated at `S` and `hq`. -/
noncomputable def A0S (S : NS) (hq : 4 ≤ S.q) : ℤ :=
  A0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ) (S.alpha S.q : ℤ)

/-- The paper's `B₀` evaluated at `S` and `hq`. -/
noncomputable def B0S (S : NS) (hq : 4 ≤ S.q) : ℤ :=
  B0 (S.q : ℤ) (n S : ℤ) (Dred S : ℤ) (delta S hq : ℤ) (S.alpha S.q : ℤ)

/-- The paper's `p_max` evaluated at `S` and `hq`. -/
noncomputable def pMax (S : NS) (hq : 4 ≤ S.q) : ℤ :=
  pMaxGen (S.q : ℤ) (n S : ℤ) (H S : ℤ) (Dred S : ℤ)
    (delta S hq : ℤ) (S.alpha S.q : ℤ)

/-- The paper's `p_min` evaluated at `S` and `hq`. -/
noncomputable def pMin (S : NS) (hq : 4 ≤ S.q) : ℤ :=
  pMinGen (S.q : ℤ) (n S : ℤ) (H S : ℤ) (Dred S : ℤ)
    (delta S hq : ℤ) (S.alpha S.q : ℤ)

/-- The paper's `A = A₀ - p_q(H+δ-1)` as a function of the formal `p_q`. -/
noncomputable def Aparam (S : NS) (hq : 4 ≤ S.q) (pq : ℤ) : ℤ :=
  A0S S hq - pq * ((H S : ℤ) + (delta S hq : ℤ) - 1)

/-- The paper's `B = B₀ - p_q δ` as a function of the formal `p_q`. -/
noncomputable def Bparam (S : NS) (hq : 4 ≤ S.q) (pq : ℤ) : ℤ :=
  B0S S hq - pq * (delta S hq : ℤ)

/-- The integral cast of `D = H - n`: `(Dred S : ℤ) = H - n`. -/
lemma Dred_cast_eq (S : NS) (hq : 2 ≤ S.q) :
    (Dred S : ℤ) = (H S : ℤ) - (n S : ℤ) := by
  have hle : S.Pleft.card ≤ Paper7.H S := Paper7.H_ge_n S hq
  unfold Dred H n
  exact Nat.cast_sub hle

/-- `W(S) = ρ - (q m - e |L|)`. -/
lemma W_eq_rho_sub_wilfA (S : NS) :
    S.W = (S.rho : ℤ) -
      wilfA (S.q : ℤ) (S.mult : ℤ) (S.embeddingDim : ℤ) (S.L.card : ℤ) := by
  have hsum : (S.conductor : ℤ) + (S.rho : ℤ) =
      (S.q : ℤ) * (S.mult : ℤ) := by
    exact_mod_cast S.conductor_add_rho
  unfold NS.W wilfA
  linarith

/-- `W(T) = ρ - ((q-1)m - (e+α_q)|L(T)|)`. -/
lemma W_trunc_eq_rho_sub_truncB (S : NS) (hq : 4 ≤ S.q) :
    (GeneralTruncation.truncNS S hq).W =
      (S.rho : ℤ) -
        truncB (S.q : ℤ) (S.mult : ℤ) (S.embeddingDim : ℤ)
          (S.alpha S.q : ℤ) (Ltrunc S hq : ℤ) := by
  set T := GeneralTruncation.truncNS S hq
  have hTe : T.embeddingDim = S.embeddingDim + S.alpha S.q :=
    Paper7.truncNS_embeddingDim S hq
  have hTq : T.q = S.q - 1 := GeneralTruncation.truncNS_q S hq
  have hTm : T.mult = S.mult := GeneralTruncation.truncNS_mult S hq
  have hTr : T.rho = S.rho := GeneralTruncation.truncNS_rho S hq
  have hqsub : ((S.q - 1 : ℕ) : ℤ) = (S.q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.q)]
    norm_num
  have hsumT : (T.conductor : ℤ) + (T.rho : ℤ) =
      (T.q : ℤ) * (T.mult : ℤ) := by
    exact_mod_cast T.conductor_add_rho
  rw [hTr, hTq, hTm, hqsub] at hsumT
  have hTeZ : (T.embeddingDim : ℤ) =
      (S.embeddingDim : ℤ) + (S.alpha S.q : ℤ) := by
    rw [hTe]
    push_cast
    rfl
  have hTL : (T.L.card : ℤ) = (Ltrunc S hq : ℤ) := rfl
  unfold NS.W truncB
  rw [hTeZ, hTL]
  linarith

/-- The actual `q m - e |L|` equals `A₀ - p_q(H+δ-1)` at `p_q = p_q(S)`. -/
lemma wilfA_S_eq_Aparam (S : NS) (hq : 4 ≤ S.q) :
    wilfA (S.q : ℤ) (S.mult : ℤ) (S.embeddingDim : ℤ) (S.L.card : ℤ) =
      Aparam S hq (S.p S.q : ℤ) := by
  have hm := mult_eq_m0S_add_pq S (by omega : 2 ≤ S.q)
  have he := embeddingDim_eq_n_add_pq S
  have hL := L_card_eq_H_add_q_sub_one_add_delta S hq
  have hmZ : (S.mult : ℤ) =
      (H S : ℤ) + (S.alpha S.q : ℤ) + (S.p S.q : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hm
    simpa [m0S, Nat.cast_add, add_assoc] using this
  have heZ : (S.embeddingDim : ℤ) = (n S : ℤ) + (S.p S.q : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) he
    simpa [Nat.cast_add] using this
  have hLZ : (S.L.card : ℤ) =
      (H S : ℤ) + (S.q : ℤ) - 1 + (delta S hq : ℤ) := by
    have h' := congrArg (fun x : ℕ => (x : ℤ)) hL
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ S.q)] at h'
    simp only [Nat.cast_one] at h'
    linarith
  have hD := Dred_cast_eq S (by omega : 2 ≤ S.q)
  have hred := wilfA_reduced (S.q : ℤ) (n S : ℤ) (H S : ℤ)
    (Dred S : ℤ) (delta S hq : ℤ) (S.alpha S.q : ℤ)
    (S.p S.q : ℤ) hD
  rw [hmZ, heZ, hLZ]
  unfold Aparam A0S
  exact hred

/-- The actual `(q-1)m - (e+α_q)|L(T)|` equals `B₀ - p_q δ` at `p_q = p_q(S)`. -/
lemma truncB_S_eq_Bparam (S : NS) (hq : 4 ≤ S.q) :
    truncB (S.q : ℤ) (S.mult : ℤ) (S.embeddingDim : ℤ)
      (S.alpha S.q : ℤ) (Ltrunc S hq : ℤ) =
      Bparam S hq (S.p S.q : ℤ) := by
  have hm := mult_eq_m0S_add_pq S (by omega : 2 ≤ S.q)
  have he := embeddingDim_eq_n_add_pq S
  have hLT := Ltrunc_eq_q_sub_one_add_delta S hq
  have hmZ : (S.mult : ℤ) =
      (H S : ℤ) + (S.alpha S.q : ℤ) + (S.p S.q : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hm
    simpa [m0S, Nat.cast_add, add_assoc] using this
  have heZ : (S.embeddingDim : ℤ) = (n S : ℤ) + (S.p S.q : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) he
    simpa [Nat.cast_add] using this
  have hLTZ : (Ltrunc S hq : ℤ) = (S.q : ℤ) - 1 + (delta S hq : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hLT
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ S.q)] at this
    simpa [Nat.cast_add] using this
  have hD := Dred_cast_eq S (by omega : 2 ≤ S.q)
  have hred := truncB_reduced (S.q : ℤ) (n S : ℤ) (H S : ℤ)
    (Dred S : ℤ) (delta S hq : ℤ) (S.alpha S.q : ℤ)
    (S.p S.q : ℤ) hD
  rw [hmZ, heZ, hLTZ]
  unfold Bparam B0S
  exact hred

/-! ## Interval membership and the reduced criterion -/

/-- Membership of `p_q` in the half-line above `p_min`. -/
lemma pMinGen_le_iff (q n H D δ αq pq : ℤ) (hδ1 : 0 < δ + 1) :
    pMinGen q n H D δ αq ≤ pq ↔
      0 ≤ pq ∧ B0 q n D δ αq - m0 H αq + 1 ≤ (δ + 1) * pq := by
  unfold pMinGen
  rw [max_le_iff]
  constructor
  · rintro ⟨h0, hc⟩
    exact ⟨h0, (ceilDiv_le_iff hδ1).1 hc⟩
  · rintro ⟨h0, hle⟩
    exact ⟨h0, (ceilDiv_le_iff hδ1).2 hle⟩

/-- Membership of `p_q` in the half-line below `p_max`. -/
lemma le_pMaxGen_iff (q n H D δ αq pq : ℤ)
    (hHδ : 0 < H + δ - 1) (hH1 : 0 < H - 1) :
    pq ≤ pMaxGen q n H D δ αq ↔
      (H + δ - 1) * pq ≤ A0 q n D δ αq - 1 ∧
      (H - 1) * pq ≤ A0 q n D δ αq - B0 q n D δ αq - 1 := by
  unfold pMaxGen
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(le_floorDiv_iff hHδ).1 h1, (le_floorDiv_iff hH1).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(le_floorDiv_iff hHδ).2 h1, (le_floorDiv_iff hH1).2 h2⟩

/-- An integer `ρ` exists between `max 0 B` and `min (A-1) (m-1)` iff the
interval is nonempty. -/
lemma exists_rho_iff (A B m : ℤ) :
    (∃ rho : ℤ, 0 ≤ rho ∧ rho ≤ m - 1 ∧ B ≤ rho ∧ rho ≤ A - 1) ↔
      max 0 B ≤ min (A - 1) (m - 1) := by
  constructor
  · rintro ⟨rho, h0, hm, hB, hA⟩
    exact le_min (le_trans (max_le h0 hB) hA) (le_trans (max_le h0 hB) hm)
  · intro hle
    rcases (le_min_iff.mp hle) with ⟨hA, hm⟩
    exact ⟨max 0 B, le_max_left 0 B, hm, le_max_right 0 B, hA⟩

/-- The integer arithmetic core of `thm:criterion`: on the reduced parameters
`(q, n, H, D, δ, α_q)`, there exist integers `p_q, ρ` satisfying the three
reduced conditions (`p_min ≤ p_q ≤ p_max`, `0 ≤ ρ ≤ m-1`, `B ≤ ρ ≤ A-1`)
if and only if the interval `[p_min, p_max]` is nonempty. -/
lemma criterion_iff_interval (q n H D δ αq : ℤ)
    (hδ1 : 0 < δ + 1) (hHδ : 0 < H + δ - 1) (hH1 : 0 < H - 1)
    (haq : 0 ≤ αq) :
    (∃ pq rho : ℤ,
      pMinGen q n H D δ αq ≤ pq ∧ pq ≤ pMaxGen q n H D δ αq ∧
      0 ≤ rho ∧ rho ≤ m0 H αq + pq - 1 ∧
      B0 q n D δ αq - pq * δ ≤ rho ∧
      rho ≤ A0 q n D δ αq - pq * (H + δ - 1) - 1)
    ↔ pMinGen q n H D δ αq ≤ pMaxGen q n H D δ αq := by
  constructor
  · rintro ⟨pq, rho, hlo, hhi, -⟩
    exact le_trans hlo hhi
  · intro hle
    set pq := pMinGen q n H D δ αq with hpq
    have hmin := (pMinGen_le_iff q n H D δ αq pq hδ1).1 (by rw [hpq])
    have hmax := (le_pMaxGen_iff q n H D δ αq pq hHδ hH1).1
      (by rw [hpq]; exact hle)
    have hcomm1 : pq * (H + δ - 1) = (H + δ - 1) * pq := by ring
    have hcomm2 : pq * δ = δ * pq := by ring
    have hcomm3 : (δ + 1) * pq = pq * δ + pq := by ring
    have hA1 : 1 ≤ A0 q n D δ αq - pq * (H + δ - 1) := by
      rw [hcomm1]
      have h := hmax.1
      omega
    have hAB : B0 q n D δ αq - pq * δ + 1 ≤
        A0 q n D δ αq - pq * (H + δ - 1) := by
      have h := hmax.2
      have hid : (A0 q n D δ αq - pq * (H + δ - 1)) -
          (B0 q n D δ αq - pq * δ) - 1 =
          (A0 q n D δ αq - B0 q n D δ αq - 1) - (H - 1) * pq := by
        ring
      omega
    have hBm : B0 q n D δ αq - pq * δ ≤ m0 H αq + pq - 1 := by
      have h := hmin.2
      rw [hcomm3] at h
      omega
    have hm1 : 0 ≤ m0 H αq + pq - 1 := by
      have h0 := hmin.1
      unfold m0
      omega
    have hmaxle : max 0 (B0 q n D δ αq - pq * δ) ≤
        min (A0 q n D δ αq - pq * (H + δ - 1) - 1)
          (m0 H αq + pq - 1) := by
      apply le_min
      · apply max_le
        · omega
        · omega
      · apply max_le
        · omega
        · omega
    obtain ⟨rho, h1, h2, h3, h4⟩ :=
      (exists_rho_iff (A0 q n D δ αq - pq * (H + δ - 1))
        (B0 q n D δ αq - pq * δ) (m0 H αq + pq)).2 hmaxle
    refine ⟨pq, rho, ?_, ?_, h1, h2, h3, h4⟩
    · rw [hpq]
    · rw [hpq]; exact hle


/-- The integer-arithmetic criterion specialized to the Paper 9 reduced
parameters of a numerical semigroup `S` with `q ≥ 4` and `n ≥ 2`. -/
theorem criterion_S_iff (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ n S) :
    (∃ pq rho : ℤ,
        pMin S hq ≤ pq ∧ pq ≤ pMax S hq ∧
        0 ≤ rho ∧ rho ≤ (m0S S : ℤ) + pq - 1 ∧
        Bparam S hq pq ≤ rho ∧ rho ≤ Aparam S hq pq - 1)
      ↔ pMin S hq ≤ pMax S hq := by
  have hq2 : 2 ≤ S.q := by omega
  have hHn : n S ≤ H S := Paper7.H_ge_n S hq2
  have hH2 : 2 ≤ H S := le_trans hn hHn
  have hH1 : 0 < (H S : ℤ) - 1 := by
    have hH2Z : (2 : ℤ) ≤ (H S : ℤ) := by exact_mod_cast hH2
    omega
  have hδ1 : 0 < (delta S hq : ℤ) + 1 := by
    have hd : 0 ≤ (delta S hq : ℤ) := by positivity
    omega
  have hHδ : 0 < (H S : ℤ) + (delta S hq : ℤ) - 1 := by
    have hd : 0 ≤ (delta S hq : ℤ) := by positivity
    have hH : (2 : ℤ) ≤ (H S : ℤ) := by exact_mod_cast hH2
    omega
  have haq0 : 0 ≤ (S.alpha S.q : ℤ) := by positivity
  have h := criterion_iff_interval (S.q : ℤ) (n S : ℤ) (H S : ℤ)
    (Dred S : ℤ) (delta S hq : ℤ) (S.alpha S.q : ℤ) hδ1 hHδ hH1 haq0
  simpa [pMin, pMax, Aparam, Bparam, A0S, B0S, m0, m0S, Nat.cast_add] using h


end Paper9
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-! ## Extra truncation-defect identities used by the level-pair section -/

/-- Alias of `Ltrunc_eq_q_sub_one_add_delta`: `|L(T)| = q-1+δ`. -/
lemma L_trunc_card_eq (S : NS) (hq : 4 ≤ S.q) :
    (GeneralTruncation.truncNS S hq).L.card = (S.q - 1) + delta S hq :=
  Ltrunc_eq_q_sub_one_add_delta S hq

/-- `δ` is nonnegative (a natural-number subtraction). -/
lemma delta_nonneg (S : NS) (hq : 4 ≤ S.q) : 0 ≤ delta S hq :=
  Nat.zero_le _

/-- The truncation defect as the level-weighted Apéry sum
`δ = ∑_{i=1}^{q-2} (q-1-i) α_i`. -/
lemma delta_eq_sum (S : NS) (hq : 4 ≤ S.q) :
    delta S hq =
      ∑ i ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - i) * S.alpha i := by
  unfold delta Ltrunc
  rw [Paper7.truncNS_L_card_eq_sum S hq]
  have hsplit : Finset.range (S.q - 1) = insert 0 (Finset.Icc 1 (S.q - 2)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 2) := by simp
  rw [hsplit, Finset.sum_insert h0not]
  have hα0 : S.alpha 0 = 1 := (Paper7.lem_alpha S (by omega)).1
  rw [hα0]
  have hcoefficient : (S.q - 1 - 0 : ℕ) = S.q - 1 := by simp
  rw [hcoefficient, Nat.mul_one]
  exact Nat.add_sub_cancel_left (S.q - 1)
    (∑ i ∈ Finset.Icc 1 (S.q - 2), (S.q - 1 - i) * S.alpha i)

/-- The lower Apéry count is at most the left-part cardinality: `H ≤ |L|`. -/
lemma H_le_L_card (S : NS) (hq : 2 ≤ S.q) : H S ≤ S.L.card := by
  have h := (prop_45 S hq).2.1
  rw [h]
  unfold H Paper7.H
  apply Finset.sum_le_sum
  intro i hi
  have hilt : i < S.q := Finset.mem_range.mp hi
  have hqile : 1 ≤ S.q - i := by omega
  have hmul : 1 * S.alpha i ≤ (S.q - i) * S.alpha i :=
    Nat.mul_le_mul_right (S.alpha i) hqile
  simpa using hmul

/-- The left part in terms of `H` and `δ`: `|L| = H + q - 1 + δ`. -/
lemma L_card_eq_H_add (S : NS) (hq : 4 ≤ S.q) :
    S.L.card = H S + (S.q - 1) + delta S hq :=
  L_card_eq_H_add_q_sub_one_add_delta S hq

/-- The general slack expansion `W_0 - ρ = ∑ (n(q-i)-q) α_i - q α_q`. -/
lemma general_slack (S : NS) (hq : 4 ≤ S.q) :
    S.W0 - (S.rho : ℤ) =
      (∑ i ∈ Finset.range S.q,
        (((S.Pleft.card : ℤ) * ((S.q : ℤ) - (i : ℤ)) - (S.q : ℤ)) *
          (S.alpha i : ℤ))) -
        (S.q : ℤ) * (S.alpha S.q : ℤ) :=
  (lem_expansion S hq).1


end Paper9
end NumericalSemigroup
