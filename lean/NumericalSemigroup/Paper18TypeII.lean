import NumericalSemigroup.Basic
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.Paper18CarryCore

/-!
# Paper 18, Section 4: non-realisability of the formal type-II signature at depth five

This module formalises Theorem `thm:typeii` of Paper 18
(`papers/wilf-apery-realisability.tex`, v7):

There is no numerical semigroup with
`q = 5`, `n = |P ∩ L| = 5`, profile `p = (5,0,0,0)`,
`alpha = (4,0,3,3)`, `alpha_5 = 54`, `p_5 = 6`, `m = 71`, `e = 11`, `rho = 24`.
The formal signature has `|L| = 30` and `W = -1`.

The proof follows the paper: for an actual semigroup with these counts,
`|L_1| = 1 + alpha_1 = 5` and `|L_3| = 1 + alpha_1 + alpha_2 + alpha_3 = 8`.
Lemma `lem:sumset` gives `L_1 + L_1 ⊆ L_3`; since `71` is prime,
Cauchy--Davenport yields `|L_1 + L_1| ≥ min(71, 2*5 - 1) = 9 > 8`, a
contradiction.  The carry-form Cauchy--Davenport bound and the level
function are taken from the verified `CarryCore` module copied from
swarm member `m2` of the earlier run `smxwysi4f`; the bridge from the
project's `NS` API to that level function and the cardinalities of the
level sets are proved here from `Basic.lean` and `Paper28Section2.lean`.
-/

set_option linter.unusedVariables false

namespace Paper18
namespace TypeII

open NumericalSemigroup
open CarryCore

attribute [local instance] Classical.propDecidable

/-! ## Bridge: cardinalities of the carry-form level sets -/

/-- The carry-form level of the Apéry representative at `i` equals the
usual level `⌊(w_i + rho)/m⌋`. -/
lemma nsLevel_eq_levelOf (S : NS) (i : ZMod S.mult) :
    nsLevel S i = (S.aperyRep ⟨i.val, i.val_lt⟩ + S.rho) / S.mult := rfl

/-- The level set `L_r` has the same cardinality as the set of Apéry
elements of level at most `r`. -/
lemma card_levelSet_eq_filter (S : NS) (r : ℕ) :
    (levelSet (m := S.mult) (nsLevel S) r).card =
      (S.apery.filter (fun x => (x + S.rho) / S.mult ≤ r)).card := by
  classical
  -- Bijection: a residue `i` maps to its Apéry representative.
  refine Finset.card_bij
    (fun i (_ : i ∈ levelSet (m := S.mult) (nsLevel S) r) =>
      S.aperyRep ⟨i.val, i.val_lt⟩) ?_ ?_ ?_
  · intro i hi
    rw [levelSet, Finset.mem_filter] at hi
    have hhi : nsLevel S i ≤ r := hi.2
    rw [nsLevel_eq_levelOf] at hhi
    rw [Finset.mem_filter]
    exact ⟨(S.mem_apery).2 (S.aperyRep_apery ⟨i.val, i.val_lt⟩), hhi⟩
  · intro i hi j hj hij
    -- Distinct residues have distinct Apéry representatives.
    apply ZMod.val_injective S.mult
    have hmodi := S.aperyRep_mod ⟨i.val, i.val_lt⟩
    have hmodj := S.aperyRep_mod ⟨j.val, j.val_lt⟩
    have hmod := congrArg (fun n : ℕ => n % S.mult) hij
    simpa [hmodi, hmodj] using hmod
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxap, hxlev⟩ := hx
    let i : ZMod S.mult := ((x % S.mult : ℕ) : ZMod S.mult)
    have hxmod : x % S.mult < S.mult := Nat.mod_lt _ S.mult_pos
    have hval : i.val = x % S.mult := ZMod.val_natCast_of_lt hxmod
    have hrep : S.aperyRep ⟨i.val, i.val_lt⟩ = x := by
      have h1 := S.eq_aperyRep_of_mem_apery hxap
      have hidx : (⟨i.val, i.val_lt⟩ : Fin S.mult) =
          ⟨x % S.mult, hxmod⟩ := by
        apply Fin.ext
        exact hval
      rw [hidx]
      exact h1.symm
    refine ⟨i, ?_, ?_⟩
    · rw [levelSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [nsLevel_eq_levelOf]
      simpa [hrep] using hxlev
    · exact hrep

/-- For `r < q`, the level set `L_r` is the disjoint union of the
Apéry pieces `Xlevel 0, ..., Xlevel r`, hence
`|L_r| = ∑_{j=0}^r |X_j|`. -/
lemma card_levelSet_eq_sum_Xlevel (S : NS) (r : ℕ) :
    (levelSet (m := S.mult) (nsLevel S) r).card =
      ∑ j ∈ Finset.range (r + 1), (S.Xlevel j).card := by
  classical
  rw [card_levelSet_eq_filter]
  have hset : S.apery.filter (fun x => (x + S.rho) / S.mult ≤ r) =
      (Finset.range (r + 1)).biUnion (fun j => S.Xlevel j) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxap, hxlev⟩
      refine ⟨(x + S.rho) / S.mult, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hxlev)
      · rw [S.mem_Xlevel]
        refine ⟨hxap, ?_⟩
        exact (Paper28Section2.inLevel_iff_levelOf S _ x).mpr rfl
    · rintro ⟨j, hj, hxj⟩
      rw [S.mem_Xlevel] at hxj
      have hlev : (x + S.rho) / S.mult = j :=
        (Paper28Section2.inLevel_iff_levelOf S j x).mp hxj.2
      exact ⟨hxj.1, by rw [hlev]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩
  rw [hset]
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact Paper28Section2.Xlevel_disjoint S hij

/-- For `j < q`, `alpha j` is the number of Apéry elements in level `j`. -/
lemma alpha_eq_Xlevel_card (S : NS) {j : ℕ} (hj : j < S.q) :
    S.alpha j = (S.Xlevel j).card := by
  unfold NumericalSemigroup.NS.alpha
  rw [if_pos hj]

/-- In the type-II depth-five signature, `|L_1| = 5`. -/
lemma card_levelSet_one_of_signature (S : NS)
    (hq : S.q = 5) (ha1 : S.alpha 1 = 4) (hle : 1 < S.q := by omega) :
    (levelSet (m := S.mult) (nsLevel S) 1).card = 5 := by
  classical
  rw [card_levelSet_eq_sum_Xlevel]
  have hsum : (∑ j ∈ Finset.range (1 + 1), (S.Xlevel j).card) =
      (S.Xlevel 0).card + (S.Xlevel 1).card := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum, Paper28Section2.Xlevel_zero_eq_singleton, Finset.card_singleton]
  have h1 : (S.Xlevel 1).card = S.alpha 1 := (alpha_eq_Xlevel_card S hle).symm
  rw [h1, ha1]

/-- In the type-II depth-five signature, `|L_3| = 8`. -/
lemma card_levelSet_three_of_signature (S : NS)
    (hq : S.q = 5)
    (ha1 : S.alpha 1 = 4) (ha2 : S.alpha 2 = 0) (ha3 : S.alpha 3 = 3) :
    (levelSet (m := S.mult) (nsLevel S) 3).card = 8 := by
  classical
  rw [card_levelSet_eq_sum_Xlevel]
  have hsum : (∑ j ∈ Finset.range (3 + 1), (S.Xlevel j).card) =
      (S.Xlevel 0).card + (S.Xlevel 1).card + (S.Xlevel 2).card +
        (S.Xlevel 3).card := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  rw [hsum, Paper28Section2.Xlevel_zero_eq_singleton, Finset.card_singleton]
  have h1 : (S.Xlevel 1).card = S.alpha 1 := (alpha_eq_Xlevel_card S (by omega)).symm
  have h2 : (S.Xlevel 2).card = S.alpha 2 := (alpha_eq_Xlevel_card S (by omega)).symm
  have h3 : (S.Xlevel 3).card = S.alpha 3 := (alpha_eq_Xlevel_card S (by omega)).symm
  rw [h1, h2, h3, ha1, ha2, ha3]

/-! ## The type-II signature -/

/-- The formal type-II signature at depth five, exactly as printed in
Theorem `thm:typeii`: `q=5`, `n=5`, `p=(5,0,0,0)`, `alpha=(4,0,3,3)`,
`alpha_5=54`, `p_5=6`, `m=71`, `e=11`, `rho=24`. -/
def TypeIISignature (S : NS) : Prop :=
  S.q = 5 ∧ S.Pleft.card = 5 ∧
  S.p 1 = 5 ∧ S.p 2 = 0 ∧ S.p 3 = 0 ∧ S.p 4 = 0 ∧
  S.alpha 1 = 4 ∧ S.alpha 2 = 0 ∧ S.alpha 3 = 3 ∧ S.alpha 4 = 3 ∧
  S.alpha 5 = 54 ∧ S.p 5 = 6 ∧
  S.mult = 71 ∧ S.embeddingDim = 11 ∧ S.rho = 24

/-- **Theorem `thm:typeii`** (Paper 18, v7): there is no numerical
semigroup with the formal type-II depth-five signature. -/
theorem thm_typeii : ¬ ∃ S : NS, TypeIISignature S := by
  rintro ⟨S, hq, hPleft, hp1, hp2, hp3, hp4,
    ha1, ha2, ha3, ha4, ha5, hp5, hm, he, hrho⟩
  have hL1 : (levelSet (m := S.mult) (nsLevel S) 1).card = 5 :=
    card_levelSet_one_of_signature S hq ha1
  have hL3 : (levelSet (m := S.mult) (nsLevel S) 3).card = 8 :=
    card_levelSet_three_of_signature S hq ha1 ha2 ha3
  have hp : S.mult.Prime := by
    rw [hm]
    norm_num
  have hcd := CarryCore.NS_card_levelSet_prime_ge S hp 1 1 (by omega)
  rw [hL1, hL3] at hcd
  -- Cauchy--Davenport gives 5 + 5 - 1 ≤ 8, i.e. 9 ≤ 8.
  omega

/-- The arithmetic value `|L| = 30` of the formal type-II signature. -/
lemma TypeIISignature.L_card {S : NS} (h : TypeIISignature S) :
    S.L.card = 30 := by
  obtain ⟨hq, hPleft, hp1, hp2, hp3, hp4,
    ha1, ha2, ha3, ha4, ha5, hp5, hm, he, hrho⟩ := h
  rw [Paper28Section2.card_L_eq_sum_alpha S]
  have h0 : S.alpha 0 = 1 := Paper28Section2.alpha_zero S (by omega)
  have hsum : (∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i) =
      (S.q - 0) * S.alpha 0 + (S.q - 1) * S.alpha 1 +
        (S.q - 2) * S.alpha 2 + (S.q - 3) * S.alpha 3 +
        (S.q - 4) * S.alpha 4 := by
    rw [hq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum, hq, h0, ha1, ha2, ha3, ha4]

/-- The arithmetic value `W = -1` of the formal type-II signature. -/
lemma TypeIISignature.W_eq {S : NS} (h : TypeIISignature S) :
    S.W = -1 := by
  have hL : S.L.card = 30 := TypeIISignature.L_card h
  obtain ⟨hq, hPleft, hp1, hp2, hp3, hp4,
    ha1, ha2, ha3, ha4, ha5, hp5, hm, he, hrho⟩ := h
  have hdq : S.dq = 65 := by
    have hpq := S.p_q_add_dq
    rw [hq, hp5, hm] at hpq
    omega
  rw [S.wilf_eq_pq_add_W0]
  unfold NumericalSemigroup.NS.W0
  rw [hL, hq, hdq, hPleft, hp5, hrho]
  norm_num

end TypeII
end Paper18
