import NumericalSemigroup.Paper9LevelPair2

/-!
# Paper 9, Section `sec:levelpair`: the multiplicity bottleneck

This module formalizes `prop:bottleneck`: for a counterexample `W(S) < 0` of
depth `q` with `n = |P ∩ L| ≥ 2`, the multiplicity satisfies
`m ≤ (q+1) B(q,n) - 1` with `B(q,n) = C(n+q,q) - 1 - n(q-1)`.

The proof counts decomposable Apéry elements by choosing one primitive
multiset representation per element and bounding the number of multisets by
stars and bars (`Sym.card_sym_eq_choose`).

No `sorry`, `admit`, `native_decide`, or new axiom is used.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup

namespace NumericalSemigroup
namespace Paper9

/-! ## Cardinality of symmetric powers of a finset -/

/-- The symmetric power `A.sym r` of a finset of naturals has cardinal
`C(|A| + r - 1, r)`. -/
lemma card_sym_finset (A : Finset ℕ) (r : ℕ) :
    (A.sym r).card = (A.card + r - 1).choose r := by
  classical
  let α := {a : ℕ // a ∈ A}
  have hcard : Fintype.card α = A.card := Fintype.card_coe A
  -- `A` is the image of `α` under the subtype embedding.
  have hmap : (Finset.univ : Finset α).map
      (⟨Subtype.val, Subtype.val_injective⟩ : α ↪ ℕ) = A := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hsym := Finset.sym_map (n := r) (s := (Finset.univ : Finset α))
    (g := (⟨Subtype.val, Subtype.val_injective⟩ : α ↪ ℕ))
  rw [hmap, Finset.sym_univ] at hsym
  have hcard_eq : (A.sym r).card = Fintype.card (Sym α r) := by
    rw [hsym, Finset.card_map, Finset.card_univ]
  rw [hcard_eq, Sym.card_sym_eq_choose, hcard]

/-- If every `x ∈ X` has a representation as a multiset over `A` of cardinality
in `[rlo, rhi]`, then `|X| ≤ ∑_{r=rlo}^{rhi} C(|A|+r-1, r)`. -/
lemma card_le_multiset_sum (X A : Finset ℕ) (rlo rhi : ℕ)
    (h : ∀ x ∈ X, ∃ m : Multiset ℕ,
      (∀ a ∈ m, a ∈ A) ∧ rlo ≤ m.card ∧ m.card ≤ rhi ∧ m.sum = x) :
    X.card ≤ ∑ r ∈ Finset.Icc rlo rhi, (A.card + r - 1).choose r := by
  classical
  let repN : ℕ → Multiset ℕ := fun x =>
    if hx : x ∈ X then Classical.choose (h x hx) else 0
  have hrep : ∀ x (hx : x ∈ X), (∀ a ∈ repN x, a ∈ A) ∧
      rlo ≤ (repN x).card ∧ (repN x).card ≤ rhi ∧ (repN x).sum = x := by
    intro x hx
    dsimp [repN]
    rw [dif_pos hx]
    exact Classical.choose_spec (h x hx)
  -- The finite set of all bounded-cardinality multisets over `A`.
  let F : Finset (Multiset ℕ) :=
    (Finset.Icc rlo rhi).biUnion
      (fun r => (A.sym r).image (fun s : Sym ℕ r => s.toMultiset))
  have hmap : Set.MapsTo repN (↑X : Set ℕ) (↑F : Set (Multiset ℕ)) := by
    intro x hx
    have hx' : x ∈ X := by simpa using hx
    rw [Finset.mem_coe]
    dsimp only [F]
    rw [Finset.mem_biUnion]
    refine ⟨(repN x).card,
      Finset.mem_Icc.mpr ⟨(hrep x hx').2.1, (hrep x hx').2.2.1⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨Sym.mk (repN x) rfl, ?_, rfl⟩
    rw [Finset.mem_sym_iff]
    intro a ha
    rw [Sym.mem_mk] at ha
    exact (hrep x hx').1 a ha
  have hinj : (↑X : Set ℕ).InjOn repN := by
    intro x hx y hy hxy
    have hsum : x = y := by
      have h1 := (hrep x hx).2.2.2
      have h2 := (hrep y hy).2.2.2
      rw [← h1, ← h2, hxy]
    exact hsum
  calc X.card ≤ F.card := Finset.card_le_card_of_injOn repN hmap hinj
    _ = ((Finset.Icc rlo rhi).biUnion
          (fun r => (A.sym r).image (fun s : Sym ℕ r => s.toMultiset))).card := rfl
    _ ≤ ∑ r ∈ Finset.Icc rlo rhi,
          ((A.sym r).image (fun s : Sym ℕ r => s.toMultiset)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.Icc rlo rhi, (A.card + r - 1).choose r := by
        apply Finset.sum_le_sum
        intro r _
        calc ((A.sym r).image (fun s : Sym ℕ r => s.toMultiset)).card
            ≤ (A.sym r).card := Finset.card_image_le
          _ = (A.card + r - 1).choose r := card_sym_finset A r

/-! ## Counting the decomposable Apéry elements -/

/-- The left primitives other than the multiplicity `m`. -/
noncomputable def leftPrimsNoM (S : NS) : Finset ℕ :=
  S.Pleft.erase S.mult

lemma mult_mem_Pleft (S : NS) (hq : 2 ≤ S.q) : S.mult ∈ S.Pleft := by
  rw [S.mem_Pleft]
  refine ⟨mult_mem_primitives S, ?_⟩
  have hc := S.conductor_eq_q_mul_sub_rho
  have hrho := S.rho_lt_mult
  have hm := S.mult_pos
  have h2 : 2 * S.mult ≤ S.q * S.mult := Nat.mul_le_mul_right S.mult hq
  omega

lemma leftPrimsNoM_card (S : NS) (hq : 2 ≤ S.q) :
    (leftPrimsNoM S).card = S.Pleft.card - 1 := by
  unfold leftPrimsNoM
  rw [Finset.card_erase_of_mem (mult_mem_Pleft S hq)]

/-- The decomposable Apéry elements in level `j`. -/
noncomputable def decompAt (S : NS) (j : ℕ) : Finset ℕ :=
  (S.Xlevel j).filter (fun x => x ∉ S.primitives)

/-- For `2 ≤ j ≤ q`, at most `∑_{r=2}^j C(n+r-2,r)` of them occur. -/
lemma decompAt_card_le (S : NS) (hq : 2 ≤ S.q) {j : ℕ}
    (hj2 : 2 ≤ j) (hjq : j ≤ S.q) :
    (decompAt S j).card ≤
      ∑ r ∈ Finset.Icc 2 j, (S.Pleft.card - 1 + r - 1).choose r := by
  have hcardA : (leftPrimsNoM S).card = S.Pleft.card - 1 := leftPrimsNoM_card S hq
  rw [← hcardA]
  apply card_le_multiset_sum (X := decompAt S j) (A := leftPrimsNoM S)
    (rlo := 2) (rhi := j)
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hxX, hxnotprim⟩
  have hxap : x ∈ S.apery := (S.mem_Xlevel).1 hxX |>.1
  have hxS : x ∈ S := ((S.mem_apery).1 hxap).1
  have hxpos : 0 < x := by
    have hlev := (S.mem_Xlevel).1 hxX |>.2
    have hlo := hlev.1
    have hmul : 2 * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hj2
    have hrho := S.rho_lt_mult
    have hm := S.mult_pos
    have : S.mult < j * S.mult - S.rho := by
      have h2 : 2 * S.mult - S.rho ≤ j * S.mult - S.rho :=
        Nat.sub_le_sub_right hmul S.rho
      omega
    omega
  have hxD : x ∈ Paper7.Dset S :=
    (Paper7.mem_Dset_iff_not_isPrimitive hxS hxpos).2
      (by intro hp; exact hxnotprim ((S.mem_primitives).2 hp))
  obtain ⟨m, hmP, hmcard, hmsum⟩ :=
    exists_left_primitive_multiset hxap hxD
  -- `window_multiset` gives the cardinality bound `m.card ≤ j`.
  have hmPleft : ∀ p ∈ m, p ∈ S.Pleft := fun p hp => (hmP p hp).1
  have hwin := window_multiset (S := S) (j := j) hjq hxX hxD
    hmPleft hmcard hmsum
  refine ⟨m, ?_, hmcard, hwin.2.2, hmsum⟩
  intro a ha
  have haP := (hmP a ha).1
  have hane := (hmP a ha).2
  unfold leftPrimsNoM
  exact Finset.mem_erase.mpr ⟨hane, haP⟩

/-! ## Binomial identities for the bottleneck constant -/

/-- `Nsum n j = ∑_{r=2}^j C(n+r-2, r)`. -/
noncomputable def Nsum (n j : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 2 j, (n + r - 2).choose r

/-- The binomial identity `n + Nsum n j = C(n+j-1, j)` for `j ≥ 2`. -/
lemma n_add_Nsum (n j : ℕ) (hj : 2 ≤ j) :
    n + Nsum n j = (n + j - 1).choose j := by
  induction j, hj using Nat.le_induction with
  | base =>
      -- `j = 2`: `n + C(n,2) = C(n+1,2)`.
      have hIcc : Finset.Icc 2 2 = {2} := by decide
      unfold Nsum
      rw [hIcc, Finset.sum_singleton]
      have h2 : n + 2 - 2 = n := by omega
      rw [h2]
      have hgoal : n + 2 - 1 = n + 1 := by omega
      rw [hgoal, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
  | succ j hj ih =>
      have hIcc : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (j + 1) ∉ Finset.Icc 2 j := by simp only [Finset.mem_Icc]; omega
      unfold Nsum at ih ⊢
      rw [hIcc, Finset.sum_insert hnot]
      have hterm : n + (j + 1) - 2 = n + j - 1 := by omega
      rw [hterm]
      have hgoal : n + (j + 1) - 1 = n + j := by omega
      rw [hgoal]
      have hassoc : n + ((n + j - 1).choose (j + 1) +
          ∑ x ∈ Finset.Icc 2 j, (n + x - 2).choose x) =
          (n + ∑ x ∈ Finset.Icc 2 j, (n + x - 2).choose x) +
            (n + j - 1).choose (j + 1) := by omega
      rw [hassoc, ih]
      have hnp : (n + j - 1) + 1 = n + j := by omega
      rw [← hnp]
      exact (Nat.choose_succ_succ' (n + j - 1) j).symm

/-- The cumulative bound `B(q,n) = C(n+q,q) - 1 - n(q-1)` equals
`n + ∑_{j=2}^q Nsum n j`. -/
lemma B_identity (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q) :
    1 + n * (q - 1) + (n + ∑ j ∈ Finset.Icc 2 q, Nsum n j) =
      (n + q).choose q := by
  induction q, hq using Nat.le_induction with
  | base =>
      have hIcc : Finset.Icc 2 2 = {2} := by decide
      rw [hIcc, Finset.sum_singleton]
      have h1 : (2 - 1 : ℕ) = 1 := rfl
      rw [h1, Nat.mul_one]
      have hN := n_add_Nsum n 2 (le_refl 2)
      have h2 : n + 2 - 1 = n + 1 := by omega
      rw [h2] at hN
      -- `1 + n + (n + C(n,2)) = (n+2).choose 2`
      have hpascal := Nat.choose_succ_succ' (n + 1) 1
      rw [Nat.choose_one_right] at hpascal
      rw [hpascal, ← hN]
      omega
  | succ q hq ih =>
      have hIcc : Finset.Icc 2 (q + 1) = insert (q + 1) (Finset.Icc 2 q) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (q + 1) ∉ Finset.Icc 2 q := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
      have hq1 : (q + 1 - 1 : ℕ) = q := by omega
      rw [hq1]
      -- `n + Nsum n (q+1) = C(n+q, q+1)`
      have hN := n_add_Nsum n (q + 1) (by omega)
      have hqsub : n + (q + 1) - 1 = n + q := by omega
      rw [hqsub] at hN
      -- Combine with the induction hypothesis and Pascal's rule.
      have hqmul : n * q = n * (q - 1) + n := by
        have hqeq : q = (q - 1) + 1 := by omega
        conv_lhs => rw [hqeq]
        rw [Nat.mul_add, Nat.mul_one]
      have hpascal : (n + (q + 1)).choose (q + 1) =
          (n + q).choose q + (n + q).choose (q + 1) := by
        rw [← Nat.add_assoc]
        exact Nat.choose_succ_succ' (n + q) q
      rw [hpascal]
      have hL : 1 + n * q + ∑ x ∈ Finset.Icc 2 q, Nsum n x =
          (n + q).choose q := by
        rw [hqmul, ← ih]
        omega
      have hassoc : 1 + n * q +
          (n + (Nsum n (q + 1) + ∑ x ∈ Finset.Icc 2 q, Nsum n x)) =
          (1 + n * q + ∑ x ∈ Finset.Icc 2 q, Nsum n x) +
            (n + Nsum n (q + 1)) := by omega
      rw [hassoc, hL, hN]

/-! ## The bottleneck proposition -/

/-- **Proposition `prop:bottleneck`** (Paper 9, Section `sec:levelpair`): a
counterexample `W(S) < 0` of depth `q` with `n = |P ∩ L| ≥ 2` satisfies
`m ≤ (q+1) B(q,n) - 1`, where `B(q,n) = C(n+q,q) - 1 - n(q-1)`. -/
theorem prop_bottleneck (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (hW : S.W < 0) :
    S.mult ≤ (S.q + 1) * ((S.Pleft.card + S.q).choose S.q - 1 -
      S.Pleft.card * (S.q - 1)) - 1 := by
  have hq1 : 1 ≤ S.q := S.q_pos
  let n := S.Pleft.card
  let B := (n + S.q).choose S.q - 1 - n * (S.q - 1)
  -- `d_q ≤ B`.
  have hd_le : S.dq ≤ B := by
    -- `d_q = H + α_q = n + Dred + α_q`.
    have hdq : S.dq = Paper7.H S + S.alpha S.q := by
      have h := (Paper7.lem_rewrite S hq).2.1
      exact h
    have hHn : n ≤ Paper7.H S := Paper7.H_ge_n S hq
    have hH_eq : Paper7.H S = n + Dred S := by
      unfold Dred
      change Paper7.H S = n + (Paper7.H S - n)
      omega
    -- Bound `Dred = ∑_{j=2}^{q-1}(α_j - p_j)` termwise.
    have hDred_sum : Dred S =
        ∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j - S.p j) :=
      Dred_eq_sum S hq
    have hterm : ∀ j ∈ Finset.Icc 2 (S.q - 1),
        S.alpha j - S.p j ≤ Nsum n j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj2 : 2 ≤ j := hj.1
      have hjq : j ≤ S.q := by omega
      have hcard := decompAt_card_le S hq hj2 hjq
      have heta : S.alpha j - S.p j = (decompAt S j).card := by
        have h := eta_eq_card_decomp S hj2 hjq
        unfold eta at h
        rw [if_neg (by omega : ¬ j = S.q)] at h
        exact h
      rw [heta]
      -- Rewrite the bound `∑ (n-1+r-1) = ∑ (n+r-2)`.
      have hshift : ∑ r ∈ Finset.Icc 2 j, (S.Pleft.card - 1 + r - 1).choose r =
          Nsum n j := by
        unfold Nsum
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [n]
        have : S.Pleft.card - 1 + r - 1 = S.Pleft.card + r - 2 := by omega
        rw [this]
      rwa [hshift] at hcard
    have hDred_le : Dred S ≤ ∑ j ∈ Finset.Icc 2 (S.q - 1), Nsum n j := by
      rw [hDred_sum]
      exact Finset.sum_le_sum hterm
    -- Bound `α_q` by `Nsum n q`.
    have hαq_le : S.alpha S.q ≤ Nsum n S.q := by
      have hcard := decompAt_card_le S hq (by omega : 2 ≤ S.q) (le_refl S.q)
      have hshift : ∑ r ∈ Finset.Icc 2 S.q, (S.Pleft.card - 1 + r - 1).choose r =
          Nsum n S.q := by
        unfold Nsum
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [n]
        have : S.Pleft.card - 1 + r - 1 = S.Pleft.card + r - 2 := by omega
        rw [this]
      rw [hshift] at hcard
      have halpha_eq : S.alpha S.q = (decompAt S S.q).card := by
        rw [Paper7.alpha_q_eq_XqMinusP_card S]
        rfl
      rwa [halpha_eq]
    -- Split the sum `Icc 2 q` into `Icc 2 (q-1)` and `{q}`.
    have hsplit : Finset.Icc 2 S.q = insert S.q (Finset.Icc 2 (S.q - 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hqnot : S.q ∉ Finset.Icc 2 (S.q - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hsum_total : n + ∑ j ∈ Finset.Icc 2 S.q, Nsum n j =
        n + ∑ j ∈ Finset.Icc 2 (S.q - 1), Nsum n j + Nsum n S.q := by
      rw [hsplit, Finset.sum_insert hqnot]
      omega
    have hBid := B_identity n S.q (by omega) hq
    have hB_eq : B = n + ∑ j ∈ Finset.Icc 2 S.q, Nsum n j := by
      unfold B
      omega
    rw [hB_eq]
    rw [hdq, hH_eq]
    omega
  -- From `W < 0` derive `p_q + 1 ≤ q * d_q`.
  have hp_le : S.p S.q + 1 ≤ S.q * S.dq := by
    have hc := S.conductor_add_rho
    have hW0 : S.W0 = (n : ℤ) * (S.L.card : ℤ) -
        (S.q : ℤ) * (S.dq : ℤ) + (S.rho : ℤ) := by
      unfold NS.W0
      rfl
    have hW_eq : S.W = S.W0 + (S.p S.q : ℤ) *
        ((S.L.card : ℤ) - (S.q : ℤ)) := by
      rw [S.wilf_eq_pq_add_W0, add_comm]
    have hLq : 1 ≤ (S.L.card : ℤ) - (S.q : ℤ) := by
      have h45 := prop_45 S hq
      have hLprop : S.L.card =
          ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := h45.2.1
      have hα0 : S.alpha 0 = 1 := h45.2.2
      have hH := Paper7.H_eq_one_add_sum_alpha S hq
      have hHn : n ≤ Paper7.H S := Paper7.H_ge_n S hq
      have hsum_pos : 1 ≤ ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i := by
        have : 2 ≤ Paper7.H S := le_trans hn hHn
        omega
      have hsplit : Finset.range S.q = insert 0 (Finset.Icc 1 (S.q - 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : (0 : ℕ) ∉ Finset.Icc 1 (S.q - 1) := by simp
      have hL_eq : S.L.card = S.q +
          ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
        rw [hLprop, hsplit, Finset.sum_insert hnot, hα0]
        have hz : (S.q - 0) * 1 = S.q := by simp
        rw [hz]
      -- Some positive term in `Icc 1 (q-1)` contributes at least `1`.
      obtain ⟨i0, hi0mem, hi0pos⟩ : ∃ i0 ∈ Finset.Icc 1 (S.q - 1),
          1 ≤ S.alpha i0 := by
        by_contra hnone
        push_neg at hnone
        have hzero : ∑ i ∈ Finset.Icc 1 (S.q - 1), S.alpha i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have := hnone i hi
          omega
        omega
      have hcoeff : 1 ≤ S.q - i0 := by
        rw [Finset.mem_Icc] at hi0mem
        omega
      have hterm : 1 ≤ (S.q - i0) * S.alpha i0 := by
        calc (1 : ℕ) = 1 * 1 := by ring
          _ ≤ (S.q - i0) * S.alpha i0 :=
              Nat.mul_le_mul hcoeff hi0pos
      have hsum_ge : 1 ≤
          ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i := by
        have hsingle : (S.q - i0) * S.alpha i0 ≤
            ∑ i ∈ Finset.Icc 1 (S.q - 1), (S.q - i) * S.alpha i :=
          Finset.single_le_sum
            (f := fun i => (S.q - i) * S.alpha i)
            (fun i _ => Nat.zero_le _) hi0mem
        exact le_trans hterm hsingle
      have hLge : S.q + 1 ≤ S.L.card := by omega
      have hcast : (S.q : ℤ) + 1 ≤ (S.L.card : ℤ) := by exact_mod_cast hLge
      linarith
    have hpq0 : (0 : ℤ) ≤ (S.p S.q : ℤ) := by positivity
    have hpq_lt : (S.p S.q : ℤ) < (S.q : ℤ) * (S.dq : ℤ) := by
      have hneg : S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) < 0 := by
        rwa [← hW_eq]
      have hmul_ge : (S.p S.q : ℤ) ≤ (S.p S.q : ℤ) *
          ((S.L.card : ℤ) - (S.q : ℤ)) := by
        nlinarith
      have hW0le : -S.W0 ≤ (S.q : ℤ) * (S.dq : ℤ) := by
        rw [hW0]
        have hρ : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
        have hnL : (0 : ℤ) ≤ (n : ℤ) * (S.L.card : ℤ) := by positivity
        nlinarith
      linarith
    have hpqZ : (S.p S.q : ℤ) + 1 ≤ (S.q : ℤ) * (S.dq : ℤ) := by omega
    exact_mod_cast hpqZ
  -- Conclude `m ≤ (q+1) B - 1`.
  have hpadd : S.p S.q + S.dq = S.mult := S.p_q_add_dq
  have hqpos : 1 ≤ S.q + 1 := by omega
  have hmulB : (S.q + 1) * S.dq ≤ (S.q + 1) * B :=
    Nat.mul_le_mul_left _ hd_le
  -- `m = d_q + p_q ≤ d_q + (q d_q - 1) = (q+1) d_q - 1`.
  have hq1mul : (S.q + 1) * S.dq = S.q * S.dq + S.dq := by
    rw [Nat.add_mul, Nat.one_mul]
  have hm_le : S.mult ≤ (S.q + 1) * S.dq - 1 := by omega
  exact le_trans hm_le (Nat.sub_le_sub_right hmulB 1)

end Paper9
end NumericalSemigroup
