import NumericalSemigroup.GeneralQ4Reductions
import NumericalSemigroup.GeneralProfileQuotients
import NumericalSemigroup.P1Case
import NumericalSemigroup.N2Assembly
import NumericalSemigroup.CentralQ4

/-!
# Codimension-stratified identities for numerical semigroups

Definitions of the codimension `D`, level-weight `J`, profile weight `L_p`,
and band functional `F = W0 - rho + n L_p`, with the exact identity
`F = n(n-1)(q-1) + q(n-1)D - n J` and the sharp lower bound
`F >= n(n-1)(q-1) - q D`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

/-- Profile weight `L_p = sum_{j=1}^{q-1} (j-1) p_j`. -/
noncomputable def Lp (S : NS) : ℤ :=
  ∑ j ∈ Finset.Icc 1 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ)

/-- Decomposable Apéry count in level `j` (`j < q`), and `alpha_q` at `j = q`. -/
noncomputable def b (S : NS) (j : ℕ) : ℤ :=
  if j = S.q then (S.alpha j : ℤ) else (S.alpha j : ℤ) - (S.p j : ℤ)

/-- Codimension `D = sum_{j=2}^q b_j`. -/
noncomputable def Dcodim (S : NS) : ℤ :=
  ∑ j ∈ Finset.Icc 2 S.q, S.b j

/-- Level-weight `J = sum_{j=2}^q j b_j`. -/
noncomputable def Jsum (S : NS) : ℤ :=
  ∑ j ∈ Finset.Icc 2 S.q, (j : ℤ) * S.b j

/-- The band functional `F = W0 - rho + n L_p`. -/
noncomputable def F (S : NS) : ℤ :=
  S.W0 - (S.rho : ℤ) + (S.Pleft.card : ℤ) * S.Lp

end NS
end NumericalSemigroup

namespace NumericalSemigroup
namespace StratifiedD

open NumericalSemigroup

variable (S : NS)

lemma Plevel_zero_eq_empty : S.Plevel 0 = ∅ := by
  classical
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  obtain ⟨hxS, hxlev, hxprimMem⟩ := (S.mem_Plevel).1 hx
  have hxprim := (S.mem_primitives).1 hxprimMem
  unfold NS.inLevel at hxlev
  have hxlt : x < S.mult := by
    have hle : (0 + 1) * S.mult - S.rho ≤ S.mult := by
      simpa using Nat.sub_le ((0 + 1) * S.mult) S.rho
    omega
  have hx0 := S.eq_zero_of_mem_lt_mult hxS hxlt
  exact hxprim.2.1.ne' hx0

lemma p_zero : S.p 0 = 0 := by
  unfold NS.p
  rw [Plevel_zero_eq_empty]
  simp

/-- The levels `0, ..., q-1` partition the primitive elements below the conductor. -/
lemma Pleft_eq_biUnion_Plevel :
    S.Pleft = (Finset.range S.q).biUnion (fun j => S.Plevel j) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxprimMem, hxlt⟩ := (S.mem_Pleft).1 hx
    have hxprim := (S.mem_primitives).1 hxprimMem
    set j := (x + S.rho) / S.mult with hj
    have hjlt : j < S.q := by
      have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
      have hm : 0 < S.mult := S.mult_pos
      rw [hc] at hxlt
      have hsum : x + S.rho < S.q * S.mult := by omega
      rw [hj]
      exact (Nat.div_lt_iff_lt_mul hm).2 (by simpa [mul_comm] using hsum)
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hjlt, ?_⟩
    apply (S.mem_Plevel).2
    refine ⟨hxprim.1, ?_, hxprimMem⟩
    have hdiv := GeneralQ4.inLevel_div S x
    simpa [hj] using hdiv
  · intro hx
    rcases Finset.mem_biUnion.1 hx with ⟨j, hjrange, hxj⟩
    have hjlt : j < S.q := Finset.mem_range.1 hjrange
    obtain ⟨hxS, hxlev, hxprimMem⟩ := (S.mem_Plevel).1 hxj
    apply (S.mem_Pleft).2
    refine ⟨hxprimMem, ?_⟩
    have hc : S.conductor = S.q * S.mult - S.rho := S.conductor_eq_q_mul_sub_rho
    unfold NS.inLevel at hxlev
    rw [hc]
    have hle : (j + 1) * S.mult ≤ S.q * S.mult :=
      Nat.mul_le_mul_right S.mult (by omega)
    omega

lemma sum_p_eq_n :
    (∑ j ∈ Finset.range S.q, S.p j) = S.Pleft.card := by
  classical
  rw [Pleft_eq_biUnion_Plevel S]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    rfl
  · intro i hi j hj hij
    change Disjoint (S.Plevel i) (S.Plevel j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij (Section5.inLevel_unique ((S.mem_Plevel).1 hxi).2.1 ((S.mem_Plevel).1 hxj).2.1)

lemma alpha_one_eq (hq : 2 ≤ S.q) : S.alpha 1 = S.p 1 - 1 := by
  have hα : S.alpha 1 = (S.Xlevel 1).card := by
    unfold NS.alpha
    rw [if_pos (by omega : 1 < S.q)]
  have hp : S.p 1 = (S.Plevel 1).card := rfl
  have hcard := GeneralQ4Reductions.Plevel_one_card_eq_Xlevel_one_add_one S
  omega

lemma alpha_eq_card_lt {j : ℕ} (hj : j < S.q) :
    S.alpha j = (S.Xlevel j).card := by
  unfold NS.alpha
  rw [if_pos hj]

lemma b_nonneg (hq : 2 ≤ S.q) {j : ℕ} (hj : j ∈ Finset.Icc 2 S.q) :
    0 ≤ S.b j := by
  by_cases hjeq : j = S.q
  · subst j
    rw [NS.b, if_pos rfl]
    exact Int.natCast_nonneg _
  · have hjlt : j < S.q := by
      rw [Finset.mem_Icc] at hj
      omega
    have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1
    have hα : S.alpha j = (S.Xlevel j).card := alpha_eq_card_lt S hjlt
    have hsub : S.Plevel j ⊆ S.Xlevel j :=
      GeneralQ4Reductions.Plevel_subset_Xlevel_of_two_le S hj2
    have hcardle : S.p j ≤ S.alpha j := by
      rw [hα]
      exact Finset.card_le_card hsub
    rw [NS.b, if_neg hjeq]
    exact sub_nonneg.2 (by exact_mod_cast hcardle)

/-- Splitting `range q` into `{0}`, `{1}`, and `Icc 2 (q-1)`. -/
lemma range_split (hq : 2 ≤ S.q) :
    Finset.range S.q = ({0} : Finset ℕ) ∪ {1} ∪ Finset.Icc 2 (S.q - 1) := by
  ext i
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  omega

lemma disjoint_01 : Disjoint ({0} : Finset ℕ) ({1} : Finset ℕ) := by
  rw [Finset.disjoint_left]
  intro x hx hx1
  simp at hx hx1
  omega

lemma disjoint_01_Icc (hq : 2 ≤ S.q) :
    Disjoint (({0} : Finset ℕ) ∪ {1}) (Finset.Icc 2 (S.q - 1)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hx hy
  omega

lemma sum_range_split (hq : 2 ≤ S.q) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range S.q, f i) = f 0 + f 1
      + (∑ j ∈ Finset.Icc 2 (S.q - 1), f j) := by
  rw [range_split S hq, Finset.sum_union (disjoint_01_Icc S hq),
    Finset.sum_union disjoint_01]
  simp only [Finset.sum_singleton]

lemma sum_range_succ_split (hq : 2 ≤ S.q) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (S.q + 1), f i) = f 0 + f 1
      + (∑ j ∈ Finset.Icc 2 (S.q - 1), f j) + f S.q := by
  rw [Finset.sum_range_succ, sum_range_split S hq f]

lemma sum_Icc_q_split (hq : 2 ≤ S.q) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.Icc 2 S.q, f j) = (∑ j ∈ Finset.Icc 2 (S.q - 1), f j) + f S.q := by
  have hsplitIcc : Finset.Icc 2 S.q = Finset.Icc 2 (S.q - 1) ∪ {S.q} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisjIcc : Disjoint (Finset.Icc 2 (S.q - 1)) ({S.q} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hj'
    omega
  rw [hsplitIcc, Finset.sum_union hdisjIcc, Finset.sum_singleton]

/-- The `b_j` sum to `d_q - n`. -/
lemma sum_b_eq_dq_sub_n (hq : 2 ≤ S.q) :
    (∑ j ∈ Finset.Icc 2 S.q, S.b j) = (S.dq : ℤ) - (S.Pleft.card : ℤ) := by
  classical
  have hdq : (S.dq : ℤ) = ∑ i ∈ Finset.range (S.q + 1), (S.alpha i : ℤ) := by
    rw [N2Assembly.dq_eq_sum_alpha S hq]
    push_cast
    rfl
  have h0 := GeneralQ4P1.alpha_zero_NS S
  have h1 := alpha_one_eq S hq
  -- split the alpha sum into 0, 1, 2..q-1, q
  have hsplit : (∑ i ∈ Finset.range (S.q + 1), (S.alpha i : ℤ))
      = (S.alpha 0 : ℤ) + (S.alpha 1 : ℤ)
        + (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j : ℤ))
        + (S.alpha S.q : ℤ) := by
    rw [Finset.sum_range_succ]
    rw [range_split S hq, Finset.sum_union (disjoint_01_Icc S hq),
      Finset.sum_union disjoint_01]
    have h2 : (∑ i ∈ ({0} : Finset ℕ), (S.alpha i : ℤ))
        + (∑ i ∈ ({1} : Finset ℕ), (S.alpha i : ℤ))
        = (S.alpha 0 : ℤ) + (S.alpha 1 : ℤ) := by
      simp
    rw [h2]
  -- split the b-sum: middle plus top
  have hbIcc : (∑ j ∈ Finset.Icc 2 S.q, S.b j)
      = (∑ j ∈ Finset.Icc 2 (S.q - 1),
          ((S.alpha j : ℤ) - (S.p j : ℤ))) + (S.alpha S.q : ℤ) := by
    have hsplitIcc : Finset.Icc 2 S.q = Finset.Icc 2 (S.q - 1) ∪ {S.q} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisjIcc : Disjoint (Finset.Icc 2 (S.q - 1)) ({S.q} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hj hj'
      omega
    have hmid : (∑ j ∈ Finset.Icc 2 (S.q - 1), S.b j)
        = (∑ j ∈ Finset.Icc 2 (S.q - 1), ((S.alpha j : ℤ) - (S.p j : ℤ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjne : j ≠ S.q := by
        rw [Finset.mem_Icc] at hj; omega
      rw [NS.b, if_neg hjne]
    rw [hsplitIcc, Finset.sum_union hdisjIcc, Finset.sum_singleton, hmid, NS.b, if_pos rfl]
  -- p-sum on middle range
  have hpIcc : (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.p j : ℤ))
      = (S.Pleft.card : ℤ) - (S.p 1 : ℤ) := by
    have h := sum_p_eq_n S
    rw [range_split S hq, Finset.sum_union (disjoint_01_Icc S hq),
      Finset.sum_union disjoint_01] at h
    have h01 : (∑ i ∈ ({0} : Finset ℕ), S.p i)
        + (∑ i ∈ ({1} : Finset ℕ), S.p i) = S.p 1 := by
      simp [p_zero S]
    rw [h01] at h
    have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hZ
    omega
  have hαIcc : (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j : ℤ))
      = (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.p j : ℤ))
        + (∑ j ∈ Finset.Icc 2 (S.q - 1), ((S.alpha j : ℤ) - (S.p j : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hα0 : (S.alpha 0 : ℤ) = 1 := by rw [h0]; norm_num
  have hα1 : (S.alpha 1 : ℤ) = (S.p 1 : ℤ) - 1 := by
    rw [h1]
    have hp1pos : 1 ≤ S.p 1 := by
      have := GeneralQ4Reductions.Plevel_one_card_eq_Xlevel_one_add_one S
      change 1 ≤ (S.Plevel 1).card
      omega
    omega
  rw [hdq, hsplit, hα0, hα1, hαIcc, hpIcc, hbIcc]
  ring


/-- The exact codimension-stratified band identity. -/
theorem F_identity (hq : 2 ≤ S.q) :
    S.F = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      + (S.q : ℤ) * ((S.Pleft.card : ℤ) - 1) * S.Dcodim
      - (S.Pleft.card : ℤ) * S.Jsum := by
  classical
  set n : ℤ := (S.Pleft.card : ℤ) with hn
  set q : ℤ := (S.q : ℤ) with hqZ
  have hW : S.W0 - (S.rho : ℤ) = n * (S.L.card : ℤ) - q * (S.dq : ℤ) := by
    unfold NS.W0; rw [hn, hqZ]; ring
  have hL : (S.L.card : ℤ) =
      ∑ i ∈ Finset.range S.q, (q - (i : ℤ)) * (S.alpha i : ℤ) := by
    rw [N2Assembly.L_card_eq_sum_alpha S hq]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : i ≤ S.q := by have := Finset.mem_range.1 hi; omega
    rw [Nat.cast_sub hiq, hqZ]
  have hdq : (S.dq : ℤ) = ∑ i ∈ Finset.range (S.q + 1), (S.alpha i : ℤ) := by
    rw [N2Assembly.dq_eq_sum_alpha S hq]; push_cast; rfl
  have hFexp : S.F = n * (∑ i ∈ Finset.range S.q, (q - (i : ℤ)) * (S.alpha i : ℤ))
      - q * (∑ i ∈ Finset.range (S.q + 1), (S.alpha i : ℤ)) + n * S.Lp := by
    unfold NS.F; rw [hW, hL, hdq, hn, hqZ]
  have hLsplit := sum_range_split S hq (fun i => (q - (i : ℤ)) * (S.alpha i : ℤ))
  have hdqsplit := sum_range_succ_split S hq (fun i => (S.alpha i : ℤ))
  have hα0 : (S.alpha 0 : ℤ) = 1 := by rw [GeneralQ4P1.alpha_zero_NS S]; norm_num
  have hα1 : (S.alpha 1 : ℤ) = (S.p 1 : ℤ) - 1 := by
    rw [alpha_one_eq S hq]
    have hp1pos : 1 ≤ S.p 1 := by
      have := GeneralQ4Reductions.Plevel_one_card_eq_Xlevel_one_add_one S
      change 1 ≤ (S.Plevel 1).card
      omega
    omega
  have hPmid : (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.p j : ℤ)) = n - (S.p 1 : ℤ) := by
    have h := sum_p_eq_n S
    rw [range_split S hq, Finset.sum_union (disjoint_01_Icc S hq),
      Finset.sum_union disjoint_01] at h
    have h01 : (∑ i ∈ ({0} : Finset ℕ), S.p i)
        + (∑ i ∈ ({1} : Finset ℕ), S.p i) = S.p 1 := by
      simp [p_zero S]
    rw [h01] at h
    have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at hZ
    rw [hn]
    omega
  -- middle alpha sums: weighted and unweighted
  have hαmid : (∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * (S.alpha j : ℤ))
      = (∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * (S.p j : ℤ))
        + (∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * S.b j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ S.q := by rw [Finset.mem_Icc] at hj; omega
    have hαb : (S.alpha j : ℤ) = (S.p j : ℤ) + S.b j := by rw [NS.b, if_neg hjne]; ring
    rw [hαb]; ring
  have hαmid0 : (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.alpha j : ℤ))
      = (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.p j : ℤ))
        + (∑ j ∈ Finset.Icc 2 (S.q - 1), S.b j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ S.q := by rw [Finset.mem_Icc] at hj; omega
    rw [NS.b, if_neg hjne]; ring
  have hLp : S.Lp = (∑ j ∈ Finset.Icc 2 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ)) := by
    unfold NS.Lp
    have hIcc : Finset.Icc 1 (S.q - 1) = ({1} : Finset ℕ) ∪ Finset.Icc 2 (S.q - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (S.q - 1)) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [Finset.mem_singleton, Finset.mem_Icc] at hx hy; omega
    rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton]; simp
  have hcombine : (∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * (S.p j : ℤ))
      + (∑ j ∈ Finset.Icc 2 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ))
      = (q - 1) * (n - (S.p 1 : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j ∈ Finset.Icc 2 (S.q - 1),
        (q - (j : ℤ)) * (S.p j : ℤ) + ((j : ℤ) - 1) * (S.p j : ℤ)
          = (q - 1) * (S.p j : ℤ) := by
      intro j hj; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hPmid]
  have hBmid : (∑ j ∈ Finset.Icc 2 (S.q - 1), S.b j) = S.Dcodim - (S.alpha S.q : ℤ) := by
    have h := sum_Icc_q_split S hq (fun j => S.b j)
    have hbq : S.b S.q = (S.alpha S.q : ℤ) := by rw [NS.b, if_pos rfl]
    rw [hbq] at h; unfold NS.Dcodim; rw [h]; ring
  have hJmid : (∑ j ∈ Finset.Icc 2 (S.q - 1), (j : ℤ) * S.b j)
      = S.Jsum - q * (S.alpha S.q : ℤ) := by
    have h := sum_Icc_q_split S hq (fun j => (j : ℤ) * S.b j)
    have hbq : S.b S.q = (S.alpha S.q : ℤ) := by rw [NS.b, if_pos rfl]
    rw [hbq] at h; unfold NS.Jsum; rw [h, hqZ]; ring
  have hbcoef : (∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * S.b j)
      = q * (S.Dcodim - (S.alpha S.q : ℤ))
        - (S.Jsum - q * (S.alpha S.q : ℤ)) := by
    rw [← hJmid, ← hBmid, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj; ring
  rw [hFexp, hLsplit, hdqsplit, hα0, hα1, hαmid, hαmid0, hLp]
  -- set abbreviations for the remaining sums
  set p1 : ℤ := (S.p 1 : ℤ) with hp1
  set Bq : ℤ := (S.alpha S.q : ℤ) with hBq
  set A : ℤ := ∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * (S.p j : ℤ) with hA
  set B : ℤ := ∑ j ∈ Finset.Icc 2 (S.q - 1), (q - (j : ℤ)) * S.b j with hB
  set C : ℤ := ∑ j ∈ Finset.Icc 2 (S.q - 1), ((j : ℤ) - 1) * (S.p j : ℤ) with hC
  set U : ℤ := (∑ j ∈ Finset.Icc 2 (S.q - 1), (S.p j : ℤ))
      + (∑ j ∈ Finset.Icc 2 (S.q - 1), S.b j) with hU
  have hAC : A + C = (q - 1) * (n - p1) := by
    rw [hA, hC]; exact hcombine
  have hUeq : U = n - p1 + (S.Dcodim - Bq) := by
    rw [hU, hBq, hPmid, hBmid]
  have hBeq : B = q * (S.Dcodim - Bq) - (S.Jsum - q * Bq) := by
    rw [hB, hBq]; exact hbcoef
  -- normalize the remaining expression and substitute
  rw [show (q - ((0 : ℕ) : ℤ)) * (1 : ℤ) = q by norm_num]
  rw [hUeq, hBeq]
  -- eliminate A and C in favour of their sum
  have hAeq : A = (q - 1) * (n - p1) - C := by linarith
  rw [hAeq]
  rw [hqZ, hn]
  ring

/-- `D = sum b_j = m - e`. -/
theorem Dcodim_eq_codim (hq : 2 ≤ S.q) :
    S.Dcodim = (S.mult : ℤ) - (S.embeddingDim : ℤ) := by
  unfold NS.Dcodim
  rw [sum_b_eq_dq_sub_n S hq]
  have hp := S.p_q_add_dq
  have he := S.embeddingDim_eq_Pleft_add_pq
  have hpZ : (S.dq : ℤ) + (S.p S.q : ℤ) = (S.mult : ℤ) := by
    rw [add_comm]
    exact_mod_cast hp
  have heZ : (S.embeddingDim : ℤ) = (S.Pleft.card : ℤ) + (S.p S.q : ℤ) := by
    exact_mod_cast he
  linarith

lemma J_le_qD (hq : 2 ≤ S.q) :
    S.Jsum ≤ (S.q : ℤ) * S.Dcodim := by
  have hqD : (S.q : ℤ) * S.Dcodim - S.Jsum =
      ∑ j ∈ Finset.Icc 2 S.q, ((S.q : ℤ) - (j : ℤ)) * S.b j := by
    unfold NS.Dcodim NS.Jsum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hnonneg : 0 ≤ (S.q : ℤ) * S.Dcodim - S.Jsum := by
    rw [hqD]
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg
    · have hjq : j ≤ S.q := (Finset.mem_Icc.1 hj).2
      omega
    · exact b_nonneg S hq hj
  linarith

/-- The sharp trivial codimension-stratified bound. -/
theorem F_lower_bound (hq : 2 ≤ S.q) :
    S.F ≥ (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      - (S.q : ℤ) * S.Dcodim := by
  have hJ := J_le_qD S hq
  have hn0 : 0 ≤ (S.Pleft.card : ℤ) := by positivity
  have hnJ : (S.Pleft.card : ℤ) * S.Jsum ≤
      (S.Pleft.card : ℤ) * ((S.q : ℤ) * S.Dcodim) :=
    mul_le_mul_of_nonneg_left hJ hn0
  rw [F_identity S hq]
  nlinarith

lemma Pleft_card_pos (hq : 2 ≤ S.q) : 0 < S.Pleft.card := by
  have hmprim : S.IsPrimitive S.mult := GeneralQ4.mult_isPrimitive S
  have hmlt : S.mult < S.conductor := by
    rw [S.conductor_eq_q_mul_sub_rho]
    have hr := S.rho_lt_mult
    have hm := S.mult_pos
    have hmul : 2 * S.mult ≤ S.q * S.mult := by
      have := Nat.mul_le_mul_right S.mult hq
      simpa [mul_comm] using this
    omega
  have hmem : S.mult ∈ S.Pleft := (S.mem_Pleft).2 ⟨(S.mem_primitives).2 hmprim, hmlt⟩
  exact Finset.card_pos.2 ⟨S.mult, hmem⟩

/-- Equality in the lower bound holds exactly when every decomposable Apéry
element lies in the top level `I_q` (`J = q D`). -/
theorem F_eq_lower_bound_iff (hq : 2 ≤ S.q) :
    S.F = (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      - (S.q : ℤ) * S.Dcodim
    ↔ S.Jsum = (S.q : ℤ) * S.Dcodim := by
  have hdiff : S.F - ((S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      - (S.q : ℤ) * S.Dcodim)
      = (S.Pleft.card : ℤ) * ((S.q : ℤ) * S.Dcodim - S.Jsum) := by
    rw [F_identity S hq]; ring
  have hpos : 0 < (S.Pleft.card : ℤ) := by
    exact_mod_cast Pleft_card_pos S hq
  constructor
  · intro h
    have hzero : (S.Pleft.card : ℤ) * ((S.q : ℤ) * S.Dcodim - S.Jsum) = 0 := by
      rw [← hdiff, h]; ring
    rcases mul_eq_zero.1 hzero with hp | hqj
    · omega
    · linarith
  · intro h
    rw [← sub_eq_zero, hdiff, h]; ring

/-- Codimension `D = 1` (AMED): `F >= n(n-1)(q-1) - q`. -/
theorem D_one_bound (hq : 2 ≤ S.q) (hD : S.Dcodim = 1) :
    S.F ≥ (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      - (S.q : ℤ) := by
  have h := F_lower_bound S hq
  rw [hD] at h
  linarith

/-- Codimension `D = 2`: `F >= n(n-1)(q-1) - 2q`. -/
theorem D_two_bound (hq : 2 ≤ S.q) (hD : S.Dcodim = 2) :
    S.F ≥ (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      - 2 * (S.q : ℤ) := by
  have h := F_lower_bound S hq
  rw [hD] at h
  linarith

/-- Codimension `D = 3`: `F >= n(n-1)(q-1) - 3q`. -/
theorem D_three_bound (hq : 2 ≤ S.q) (hD : S.Dcodim = 3) :
    S.F ≥ (S.Pleft.card : ℤ) * ((S.Pleft.card : ℤ) - 1) * ((S.q : ℤ) - 1)
      - 3 * (S.q : ℤ) := by
  have h := F_lower_bound S hq
  rw [hD] at h
  linarith

#print axioms F_identity
#print axioms F_lower_bound
#print axioms F_eq_lower_bound_iff

end StratifiedD
end NumericalSemigroup
