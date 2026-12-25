import NumericalSemigroup.N2General

/-!
# Paper 4 (`wilf-n2`): exact paper statements for `|P ∩ L| = 2`

This module formalizes, on the existing project `NS` base (`Basic.lean`) and
reusing the analytic proofs already built in `N2General.lean`, the statements
of Paper 4:

* Proposition 2.2 (cited from Eliahou--Fromentin):
  `W(S) = W_0(S) + p_q (|L| - q)`;
* Theorem `thm:n2`:
  if `q(S) ≥ 2` and `|P ∩ L| = 2`, then `W_0(S) ≥ 0`;
* Lemma `lem:chain`:
  the Apéry set `Ap(S,m)` consists of `0`, of `y, 2y, ..., u y` and of the
  top primitives `P_q = P ∩ [c, c+m)`;
* Lemma `lem:pairing`:
  the residue-pairing inequality for `b_r = floor((r a + rho)/m)`, in both the
  displayed pairing form and the equivalent `2 ∑ b_r` form;
* Corollary `cor:n2wilf`:
  `W(S) ≥ 0` and `|L| W_0(S) ≥ (|L| - q)(n |L| - c)` for `n = |P ∩ L| = 2`.

The definitions of `NS`, `S.Pleft` (= `P ∩ L`), `S.q`, `S.rho`, `S.L`,
`S.dq`, `S.W0`, `S.W`, `S.apery`, `S.Plevel` are those of `Basic.lean`; no
Mathlib, TauCeti, or project definition is restated here.  Every proof step
below either invokes an existing theorem of `N2General.lean` (whose statement
and proof are audited in `results/formalization-paper4.md`) or performs a
short explicit algebraic/structural reduction.  All declarations use only the
standard axioms `propext`, `Classical.choice`, `Quot.sound` (or none).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace N2Paper4

open Finset

/-! ## Proposition 2.2 (cited) and the paper's identities -/

/-- The paper's `n = |P ∩ L|` is `S.Pleft.card`.  Since primitives are in
`S`, filtering primitives by membership in `L = S ∩ [0,c)` gives exactly
`S.Pleft`, the primitive elements below the conductor. -/
lemma Pleft_eq_primitives_filter_mem_L (S : NS) :
    S.Pleft = S.primitives.filter (fun x => x ∈ S.L) := by
  ext x
  -- Unpack `Pleft` (`primitive` and `< c`) and `L` (`x ∈ S` and `< c`).
  rw [S.mem_Pleft, Finset.mem_filter, S.mem_L, S.mem_primitives]
  constructor
  · rintro ⟨hprim, hlt⟩
    -- A primitive element already belongs to `S`.
    exact ⟨hprim, hprim.1, hlt⟩
  · rintro ⟨hprim, -, hlt⟩
    -- The additional `x ∈ S` side of `x ∈ L` is redundant.
    exact ⟨hprim, hlt⟩

/-- The paper's decomposable set in the last level,
`D ∩ I_q` with `D = S^* + S^*` and `S^* = S \ {0}`, coincides with the
project set `S.Dq` (non-primitive elements of `levelFinset q`). -/
lemma mem_Dq_iff_sum_of_pos (S : NS) (x : ℕ) :
    x ∈ S.Dq ↔
      S.inLevel S.q x ∧
        ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ a + b = x := by
  -- Unfold `Dq`: `x ∈ S`, `x` in level `q`, and `x` non-primitive.
  rw [S.mem_Dq]
  constructor
  · rintro ⟨hS, hlev, hnotprim⟩
    have hnotIs : ¬ S.IsPrimitive x := fun hp => hnotprim ((S.mem_primitives).2 hp)
    refine ⟨hlev, ?_⟩
    -- Elements of level `q` lie in `[c, c+m)` with `c > 0`, so `x > 0`.
    have hxpos : 0 < x := by
      have hc : S.conductor ≤ x := ((S.inLevel_q_iff).1 hlev).1
      exact Nat.lt_of_lt_of_le S.conductor_pos hc
    -- A non-primitive positive element of `S` is a sum of two positive
    -- elements of `S`, by the definition of `IsPrimitive`.
    by_contra hno
    apply hnotIs
    refine ⟨hS, hxpos, ?_⟩
    intro a b ha hb ha0 hb0 heq
    exact hno ⟨a, b, ha, hb, ha0, hb0, heq.symm⟩
  · -- Conversely, a positive sum `a + b` is never primitive.
    rintro ⟨hlev, ⟨a, b, ha, hb, ha0, hb0, rfl⟩⟩
    have hS : a + b ∈ S := S.add_mem ha hb
    refine ⟨hS, hlev, ?_⟩
    intro hmem
    have hprim : S.IsPrimitive (a + b) := (S.mem_primitives).1 hmem
    exact hprim.2.2 a b ha hb ha0 hb0 rfl

/-- **Proposition 2.2 of the paper** (Eliahou--Fromentin, Proposition 2.2):
`W(S) = W_0(S) + p_q (|L| - q)`.

This is exactly the existing `NS.wilf_eq_pq_add_W0`, rewritten with the two
summands in the paper's order. -/
theorem proposition_2_2 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  -- Existing identity: `S.W = p_q (|L| - q) + S.W0`.
  rw [NS.wilf_eq_pq_add_W0]
  -- Commutativity of addition in `ℤ`.
  ring

/-- **Elementary set-theoretic reduction used by the chain lemma.**  If
`|P ∩ L| = 2`, and `y` is an element of `P ∩ L` different from the
multiplicity `m`, then `P ∩ L = {m, y}`, `m < y < c`, and `y` is primitive. -/
lemma Pleft_eq_pair_of_card_two {S : NS} (hn : S.Pleft.card = 2) {y : ℕ}
    (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.Pleft = {S.mult, y} ∧ S.mult < y ∧ y < S.conductor ∧ S.IsPrimitive y := by
  -- `m` belongs to `P ∩ L` because `P ∩ L` has two elements (`N2General`).
  have hm : S.mult ∈ S.Pleft := N2General.mult_mem_Pleft_of_card_two hn
  -- Membership in `P ∩ L` unpacks as `y ∈ P` and `y < c`.
  have hy' := (S.mem_Pleft).1 hy
  have hprim : S.IsPrimitive y := (S.mem_primitives).1 hy'.1
  have hyc : y < S.conductor := hy'.2
  -- Primitive elements are positive elements of `S`, hence `m ≤ y`.
  have hypos : 0 < y := hprim.2.1
  have hymle : S.mult ≤ y := S.mult_le hprim.1 hypos
  -- The hypothesis `y ≠ m` upgrades `m ≤ y` to `m < y`.
  have hym : S.mult < y := lt_of_le_of_ne hymle (Ne.symm hyne)
  -- Equality `P ∩ L = {m, y}`: erase `m` from the two-element set `P ∩ L`;
  -- the remaining singleton must be `{y}`.
  have hcardErase : (S.Pleft.erase S.mult).card = 1 := by
    rw [Finset.card_erase_of_mem hm, hn]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcardErase
  have hyErase : y ∈ S.Pleft.erase S.mult := Finset.mem_erase.mpr ⟨hyne, hy⟩
  have hzy : y = z := by
    rw [hz] at hyErase
    simpa using hyErase
  have hPeq : S.Pleft = {S.mult, y} := by
    ext x
    constructor
    · -- Every element of `P ∩ L` is `m` or belongs to `(P ∩ L) \ {m} = {y}`.
      intro hx
      by_cases hxm : x = S.mult
      · simp [hxm]
      · have hxErase : x ∈ S.Pleft.erase S.mult := Finset.mem_erase.mpr ⟨hxm, hx⟩
        rw [hz] at hxErase
        have hxeq : x = y := by
          rw [Finset.mem_singleton] at hxErase
          exact hxErase.trans hzy.symm
        simp [hxeq]
    · -- Conversely, both `m` and `y` lie in `P ∩ L`.
      intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm
      · exact hy
  exact ⟨hPeq, hym, hyc, hprim⟩

/-- The paper's set of admissible exponents
`{1 ≤ r ≤ d - 1 : r y < c + m}` where `d = m / gcd(m, y mod m)`.
This exposes the formula hidden inside `N2General.uu`; the next lemma shows it
agrees with `N2General.uSet`. -/
noncomputable def paperUSet (S : NS) (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (S.mult / Nat.gcd S.mult (y % S.mult) - 1)).filter
    (fun r => r * y < S.conductor + S.mult)

/-- `paperUSet` is exactly `N2General.uSet`: unfolding `dd` and `aa` gives
`dd S y = m / gcd(m, y % m)`. -/
lemma paperUSet_eq_uSet (S : NS) (y : ℕ) :
    paperUSet S y = N2General.uSet S y := by
  ext r
  -- Unfold the two definitions; the filters and intervals coincide.
  simp [paperUSet, N2General.uSet, N2General.dd, N2General.aa]

/-- **Definition of `u` in Lemma `lem:chain`.**  Under the hypotheses of the
chain lemma, `u = N2General.uu S y` is the greatest element of
`{1 ≤ r ≤ d - 1 : r y < c + m}` with `d = m / gcd(m, y mod m)`; this is the
membership and upper-bound half of the max characterization. -/
lemma paperU_is_greatest {S : NS} {y : ℕ}
    (hym : S.mult < y) (hyc : y < S.conductor) (hprim : S.IsPrimitive y) :
    N2General.uu S y ∈ paperUSet S y ∧
      ∀ r ∈ paperUSet S y, r ≤ N2General.uu S y := by
  -- `uu` is the maximum of `uSet`, so it is a member and dominates all members.
  have hmem : N2General.uu S y ∈ N2General.uSet S y :=
    N2General.uu_mem (S := S) hym hyc hprim
  have hmax : ∀ r ∈ N2General.uSet S y, r ≤ N2General.uu S y :=
    fun r hr => N2General.le_uu (S := S) hym hyc hprim hr
  constructor
  · -- Transport membership along the equality of the two finite sets.
    rw [paperUSet_eq_uSet]
    exact hmem
  · intro r hr
    -- Transport the hypothesis `r ∈ paperUSet` and apply maximality.
    rw [paperUSet_eq_uSet] at hr
    exact hmax r hr

/-- The paper's `P_q = P ∩ [c, c + m)` is `S.Plevel S.q`.  This is the
definitional bridge between `Plevel` and the interval notation of the paper. -/
lemma Plevel_q_eq_primitives_Ico (S : NS) :
    S.Plevel S.q =
      S.primitives.filter
        (fun x => x ∈ Finset.Ico S.conductor (S.conductor + S.mult)) := by
  ext x
  -- Unpack `Plevel`: membership is `x ∈ S`, `x` in level `q`, and primitive.
  -- `inLevel_q_iff` identifies level `q` with `[c, c + m)`.
  rw [S.mem_Plevel, S.inLevel_q_iff, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hxS, ⟨hc, hlt⟩, hprim⟩
    -- Primitive membership already records `x ∈ S`; keep the interval bounds.
    exact ⟨hprim, hc, hlt⟩
  · rintro ⟨hprim, hc, hlt⟩
    -- Recover `x ∈ S` from primitivity.
    exact ⟨(S.mem_primitives.mp hprim).1, ⟨hc, hlt⟩, hprim⟩

/-! ## Lemma `lem:chain` and its two consequences -/

/-- **Lemma `lem:chain` (chain lemma), exact paper statement.**  Let `y` be
the second primitive in `P ∩ L` (so `P ∩ L = {m, y}`), and let
`u = max {1 ≤ r ≤ d - 1 : r y < c + m}` with `d = m / gcd(m, y mod m)`.
Then the Apéry set `Ap(S, m)` consists exactly of `0`, of
`y, 2y, ..., u y`, and of the top primitives `P_q = P ∩ [c, c + m)`.

Here `u` is `N2General.uu S y` (see `paperU_is_greatest`), the list
`y, 2y, ..., u y` is the image of `Icc 1 u` under `r ↦ r*y`, and `P_q` is
`S.Plevel S.q` (see `Plevel_q_eq_primitives_Ico`). -/
theorem chain_lemma (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.apery =
      insert 0 ((Finset.Icc 1 (N2General.uu S y)).image (fun r => r * y)) ∪
        S.Plevel S.q := by
  -- Record the paper hypothesis `q ≥ 2` (it is also implied by `hn`).
  have _hq := hq
  -- Extract `P ∩ L = {m, y}`, `m < y < c`, and primitivity of `y`.
  obtain ⟨hyP, hym, hyc, hprim⟩ := Pleft_eq_pair_of_card_two hn hy hyne
  -- `m < c` follows from `|P ∩ L| = 2`.
  have hmc : S.mult < S.conductor :=
    N2General.mult_lt_conductor_of_Pleft_card_two hn
  -- Existing structural chain statement:
  -- `apery = (Mset S y ∪ {0}) ∪ Plevel S.q`, where `Mset` is the image
  -- of `Icc 1 (uu S y)` under multiplication by `y`.
  have hunion := N2General.apery_eq_union (S := S) hyP hym hyc hprim hmc
  rw [hunion]
  -- `Mset S y` is definitionally the image appearing in the paper statement.
  change ((N2General.Mset S y ∪ {0}) ∪ S.Plevel S.q) =
    (insert 0 ((Finset.Icc 1 (N2General.uu S y)).image (fun r => r * y)) ∪
      S.Plevel S.q)
  unfold N2General.Mset
  -- Rewrite `insert 0 s` as `{0} ∪ s` and reassociate/commute finite unions.
  rw [Finset.insert_eq]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton]
  tauto

/-- **Consequence `eq:dq` of the chain lemma**: with `u = N2General.uu S y`,
`d_q = m - p_q = u + 1`. -/
theorem identity_dq (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.dq = S.mult - S.p S.q ∧ S.dq = N2General.uu S y + 1 := by
  have _hq := hq
  obtain ⟨hyP, hym, hyc, hprim⟩ := Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor :=
    N2General.mult_lt_conductor_of_Pleft_card_two hn
  constructor
  · -- `p_q + d_q = m` from the total cardinality of the top interval.
    have hsum : S.p S.q + S.dq = S.mult := S.p_q_add_dq
    omega
  · -- Existing `dq = u + 1` from the chain partition.
    exact N2General.dq_eq_uu_add_one (S := S) hyP hym hyc hprim hmc

/-- **Consequence `eq:L` of the chain lemma**:
`|L| = q + ∑_{r=1}^{u} (q - j_r)`, where the level of `r*y` is
`j_r = kap * r + bseq r` with `bseq r = floor((r a + rho)/m)`.  (For `j_r = q`
the summand is `0`, as in the paper.) -/
theorem identity_L (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.L.card = S.q + ∑ r ∈ Finset.Icc 1 (N2General.uu S y),
      (S.q - (N2General.kap S y * r + N2General.bseq S y r)) := by
  have _hq := hq
  obtain ⟨hyP, hym, hyc, hprim⟩ := Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor :=
    N2General.mult_lt_conductor_of_Pleft_card_two hn
  -- Existing `L_card_formula` is exactly this identity.
  exact N2General.L_card_formula (S := S) hyP hym hyc hprim hmc

/-- **Consequence `eq:W0` of the chain lemma**:
`W_0(S) = rho + (u + 1)(q - κ u) - 2 ∑_{r=1}^{u} b_r`, in integer
notation, where `κ = y / m` and `b_r = floor((r a + rho)/m)`. -/
theorem identity_W0 (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2)
    {y : ℕ} (hy : y ∈ S.Pleft) (hyne : y ≠ S.mult) :
    S.W0 = (S.rho : ℤ) +
      ((N2General.uu S y : ℤ) + 1) *
        ((S.q : ℤ) - (N2General.kap S y : ℤ) * (N2General.uu S y : ℤ)) -
      2 * ∑ r ∈ Finset.Icc 1 (N2General.uu S y), (N2General.bseq S y r : ℤ) := by
  have _hq := hq
  obtain ⟨hyP, hym, hyc, hprim⟩ := Pleft_eq_pair_of_card_two hn hy hyne
  have hmc : S.mult < S.conductor :=
    N2General.mult_lt_conductor_of_Pleft_card_two hn
  -- Existing `W0_formula` is exactly this displayed formula.
  exact N2General.W0_formula (S := S) hn hyP hym hyc hprim hmc

/-- **Theorem `thm:n2`, exact paper statement.**  Let `S` be a numerical
semigroup with `q(S) ≥ 2` and `|P ∩ L| = 2`.  Then `W_0(S) ≥ 0`. -/
theorem theorem_n2 (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2) :
    0 ≤ S.W0 := by
  have _hq := hq
  -- The general `n = 2` theorem of `N2General` proves the stronger statement
  -- without the (automatically implied) hypothesis `q ≥ 2`.
  exact N2General.n2_general_W0_nonneg S hn

/-- The stronger form of Theorem `thm:n2` without the redundant hypothesis
`q(S) ≥ 2` (it is implied by `|P ∩ L| = 2`). -/
theorem theorem_n2_strong (S : NS) (hn : S.Pleft.card = 2) : 0 ≤ S.W0 :=
  N2General.n2_general_W0_nonneg S hn

/-! ## Lemma `lem:pairing` (residue-pairing inequality) -/

/-- **Lemma `lem:pairing`, displayed statement, exact paper hypotheses.**
For `m ≥ 2`, `0 ≤ rho < m`, `1 ≤ a < m`, `d = m / gcd(m, a)` and
`2 ≤ u ≤ d - 1`, with `b_r = floor((r a + rho)/m)`, one has
`∑_{r=1}^{u-1} (b_r + b_{u-r}) ≤ (u - 1) b_u + rho`.

The sum over `1 ≤ r ≤ u - 1` is `Finset.Ico 1 u`; the existing theorem
`WilfCompletion.pairing_sum_le` has the same hypothesis `u < d`. -/
theorem pairing_lemma (m rho a u : ℕ) (hm : 2 ≤ m) (hrho : rho < m)
    (ha1 : 1 ≤ a) (ham : a < m) (hu2 : 2 ≤ u)
    (hud : u ≤ m / Nat.gcd m a - 1) :
    (∑ r ∈ Finset.Ico 1 u,
        (WilfCompletion.b m a rho r + WilfCompletion.b m a rho (u - r)))
      ≤ (u - 1) * WilfCompletion.b m a rho u + rho := by
  -- Record `1 ≤ a` (needed in the paper's hypothesis list; `0 < m` follows from `2 ≤ m`).
  have _ha1 := ha1
  -- `0 < m` from `2 ≤ m`.
  have hmpos : 0 < m := by omega
  -- `u ≤ d - 1` is equivalent to `u < d` because `2 ≤ u` forces `d ≥ 3`.
  have hu_lt : u < m / Nat.gcd m a := by omega
  -- Apply the existing residue-pairing theorem.
  exact WilfCompletion.pairing_sum_le (m := m) (a := a) (rho := rho) (u := u)
    hmpos hrho ham hu2 hu_lt

/-- **Lemma `lem:pairing`, equivalent `2 ∑ b_r` statement**, exactly as
displayed in the paper:
`2 ∑_{r=2}^{u-1} b_r ≤ b_u (u - 1) + rho - 2 b_1`. -/
theorem pairing_lemma_equiv (m rho a u : ℕ) (hm : 2 ≤ m) (hrho : rho < m)
    (ha1 : 1 ≤ a) (ham : a < m) (hu2 : 2 ≤ u)
    (hud : u ≤ m / Nat.gcd m a - 1) :
    2 * (∑ r ∈ Finset.Ico 2 u, WilfCompletion.b m a rho r) ≤
      (u - 1) * WilfCompletion.b m a rho u + rho -
        2 * WilfCompletion.b m a rho 1 := by
  -- Abbreviate `f r = b_r = floor((r a + rho)/m)`.
  let f : ℕ → ℕ := WilfCompletion.b m a rho
  -- The displayed pairing inequality in terms of `f`.
  have hmain : (∑ r ∈ Finset.Ico 1 u, (f r + f (u - r))) ≤
      (u - 1) * f u + rho := by
    simpa [f] using pairing_lemma m rho a u hm hrho ha1 ham hu2 hud
  -- Reflection `r ↦ u - r` on `{1, ..., u - 1}`: the second half of the
  -- pairing sum equals the first half.
  have hrefl : (∑ r ∈ Finset.Ico 1 u, f (u - r)) =
      ∑ r ∈ Finset.Ico 1 u, f r := by
    -- `sum_Ico_reflect` with `k = 1`, `m = n = u` gives exactly this.
    have h := Finset.sum_Ico_reflect f 1 (m := u) (n := u) (by omega)
    simpa using h
  -- Split `Ico 1 u = {1} ∪ Ico 2 u` (because `u ≥ 2`).
  have hI : Finset.Ico 1 u = insert 1 (Finset.Ico 2 u) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Ico 2 u := by simp
  have hsum1 : (∑ r ∈ Finset.Ico 1 u, f r) =
      f 1 + ∑ r ∈ Finset.Ico 2 u, f r := by
    rw [hI, Finset.sum_insert h1not]
  -- Therefore the pairing sum is `2 f 1 + 2 ∑_{r=2}^{u-1} f r`.
  have htotal : (∑ r ∈ Finset.Ico 1 u, (f r + f (u - r))) =
      2 * f 1 + 2 * (∑ r ∈ Finset.Ico 2 u, f r) := by
    rw [Finset.sum_add_distrib, hrefl, hsum1]
    ring
  -- Rewrite the target in terms of `f`.
  change 2 * (∑ r ∈ Finset.Ico 2 u, f r) ≤
    (u - 1) * f u + rho - 2 * f 1
  -- Combine the identity and the pairing inequality.
  have hineq : 2 * f 1 + 2 * (∑ r ∈ Finset.Ico 2 u, f r) ≤
      (u - 1) * f u + rho := by
    rw [← htotal]
    exact hmain
  -- Move `2 f 1` to the right using natural subtraction.
  have h' : 2 * (∑ r ∈ Finset.Ico 2 u, f r) + 2 * f 1 ≤
      (u - 1) * f u + rho := by
    simpa [Nat.add_comm] using hineq
  exact Nat.le_sub_of_add_le h'

/-! ## Corollary `cor:n2wilf` -/

/-- **Corollary `cor:n2wilf`, exact paper statement (with `n = |P ∩ L|`).**
Let `S` be a numerical semigroup with `q(S) ≥ 2` and `|P ∩ L| = 2`.  Then
`W(S) ≥ 0` and
`|L| W_0(S) ≥ (|L| - q)(n |L| - c)`, where `n = |P ∩ L|`. -/
theorem corollary_n2wilf (S : NS) (hq : 2 ≤ S.q) (hn : S.Pleft.card = 2) :
    0 ≤ S.W ∧
      (S.L.card : ℤ) * S.W0 ≥
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have _hq := hq
  -- First claim: `W(S) ≥ 0` from Theorem `thm:n2` and Proposition 2.2.
  have hW : 0 ≤ S.W := N2General.n2_general_W_nonneg S hn
  refine ⟨hW, ?_⟩
  -- Set up the integer inputs of the algebraic identity
  -- `q W = |L| W_0 - (|L| - q)(n |L| - c)`.
  -- (i) `d_q + p_q = m`.
  have hdq : (S.dq : ℤ) + (S.p S.q : ℤ) = (S.mult : ℤ) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) S.p_q_add_dq
    push_cast at h
    linarith
  -- (ii) `c = q m - rho`.
  have hc : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    have h := congrArg (fun t : ℕ => (t : ℤ)) S.conductor_add_rho
    push_cast at h
    linarith
  -- (iii) the definition of `W_0`.
  have hw0 : S.W0 = (S.Pleft.card : ℤ) * (S.L.card : ℤ) -
      (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ) := rfl
  -- (iv) the definition of `W` and `e = n + p_q`.
  have hw : S.W = ((S.Pleft.card : ℤ) + (S.p S.q : ℤ)) * (S.L.card : ℤ) -
      (S.conductor : ℤ) := by
    unfold NS.W
    rw [S.embeddingDim_eq_Pleft_add_pq]
    push_cast
    ring
  -- Apply the audited algebraic identity `WilfCompletion.completion_identities`.
  have hid := (WilfCompletion.completion_identities
    (S.Pleft.card : ℤ) (S.L.card : ℤ) (S.q : ℤ) (S.conductor : ℤ)
    (S.p S.q : ℤ) (S.dq : ℤ) (S.rho : ℤ) S.W0 S.W (S.mult : ℤ)
    hdq hc hw0 hw).2.2
  -- Since `W ≥ 0` and `q > 0`, we have `q W ≥ 0`; substitute the identity.
  have hqpos : (0 : ℤ) < (S.q : ℤ) := by
    have hqposNat : 0 < S.q := S.q_pos
    exact_mod_cast hqposNat
  have hqW : (0 : ℤ) ≤ (S.q : ℤ) * S.W :=
    mul_nonneg (le_of_lt hqpos) hW
  rw [hid] at hqW
  linarith

/-- **Corollary `cor:n2wilf` with `n = 2` substituted explicitly**:
`|L| W_0(S) ≥ (|L| - q)(2 |L| - c)`. -/
theorem corollary_n2wilf_literal (S : NS) (hq : 2 ≤ S.q)
    (hn : S.Pleft.card = 2) :
    0 ≤ S.W ∧
      (S.L.card : ℤ) * S.W0 ≥
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          (2 * (S.L.card : ℤ) - (S.conductor : ℤ)) := by
  have h := corollary_n2wilf S hq hn
  refine ⟨h.1, ?_⟩
  -- Substitute `S.Pleft.card = 2` into the second component.
  simpa [hn] using h.2

/-! ## TauCeti-base forms of the theorem and corollary -/

/-- **Theorem `thm:n2` on the TauCeti base**
(`AddSubmonoid ℕ` with `IsNumericalSemigroup`).  The statement is the same as
`theorem_n2`, transported through the checked `TauCetiPath.toNS` bridge. -/
theorem theorem_n2_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ TauCetiPath.q S) (hn : (TauCetiPath.Pleft S).card = 2) :
    0 ≤ TauCetiPath.W0 S := by
  -- `q ≥ 2` rules out the top submonoid, so `toNS` applies.
  have _hq := hq
  exact N2General.n2_general_W0_nonneg_tauCeti S hS hn

/-- **Corollary `cor:n2wilf` on the TauCeti base**: both `W(S) ≥ 0` and the
completion inequality `|L| W_0(S) ≥ (|L| - q)(n |L| - c)`. -/
theorem corollary_n2wilf_tauCeti (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hq : 2 ≤ TauCetiPath.q S) (hn : (TauCetiPath.Pleft S).card = 2) :
    0 ≤ TauCetiPath.W S ∧
      ((TauCetiPath.L S).card : ℤ) * TauCetiPath.W0 S ≥
        (((TauCetiPath.L S).card : ℤ) - (TauCetiPath.q S : ℤ)) *
          (((TauCetiPath.Pleft S).card : ℤ) * ((TauCetiPath.L S).card : ℤ) -
            (TauCetiPath.conductor S : ℤ)) := by
  -- `q ≥ 2` gives properness of `S`.
  have hproper : S ≠ ⊤ := TauCetiPath.ne_top_of_two_le_q S hq
  -- Work on the project `NS` base via the checked bridge `toNS`.
  let T := TauCetiPath.toNS S hS hproper
  have hqT : T.q = TauCetiPath.q S := TauCetiPath.q_toNS S hS hproper
  have hnT : T.Pleft.card = 2 := by
    rw [TauCetiPath.Pleft_toNS]
    exact hn
  -- Apply the `NS`-base corollary to `T`.
  have h := corollary_n2wilf T (by rwa [hqT]) hnT
  -- Transport the four invariants back to the TauCeti base.
  have hW : TauCetiPath.W S = T.W := by
    rw [← FinalConditional.W_toNS S hS hproper]
  have hW0 : TauCetiPath.W0 S = T.W0 := by
    rw [← TauCetiPath.W0_toNS S hS hproper]
  have hL : (TauCetiPath.L S).card = T.L.card := by
    rw [← FinalConditional.L_toNS S hS hproper]
  have hqT' : TauCetiPath.q S = T.q := hqT.symm
  have hPleft : (TauCetiPath.Pleft S).card = T.Pleft.card := by
    rw [show TauCetiPath.Pleft S = T.Pleft from (TauCetiPath.Pleft_toNS S hS hproper).symm]
  have hcond : TauCetiPath.conductor S = T.conductor := by
    have hco := NS.conductor_toAddSubmonoid T
    rwa [TauCetiPath.toAddSubmonoid_toNS] at hco
  refine ⟨by rw [hW]; exact h.1, ?_⟩
  rw [hW0, hL, hqT', hPleft, hcond]
  exact h.2

/-! ## Axiom audit of the paper-facing declarations -/

#print axioms proposition_2_2
#print axioms chain_lemma
#print axioms identity_dq
#print axioms identity_L
#print axioms identity_W0
#print axioms theorem_n2
#print axioms theorem_n2_strong
#print axioms pairing_lemma
#print axioms pairing_lemma_equiv
#print axioms corollary_n2wilf
#print axioms corollary_n2wilf_literal
#print axioms theorem_n2_tauCeti
#print axioms corollary_n2wilf_tauCeti

end N2Paper4
end NumericalSemigroup
