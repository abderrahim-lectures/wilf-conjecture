import NumericalSemigroup.Paper16Maximal
import NumericalSemigroup.Paper16M2AperyHilbert
import NumericalSemigroup.Section5
import NumericalSemigroup.AperyDiagram
import NumericalSemigroup.Paper30KunzBridge
import NumericalSemigroup.Paper31Core

/-!
# Paper 17: Hilbert series, top Betti numbers, stabilization, and top type

This module uses `S.maximalQ` for the maximal nonzero Apéry elements under
the semigroup order.  This is the existing project's proved encoding of the
paper's `Max X` (see `Paper16Maximal`).
-/

open scoped BigOperators PowerSeries
open Finset

namespace NumericalSemigroup
namespace Paper17Hilbert

open Paper16

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Every Apéry element in the conductor interval is maximal among nonzero
Apéry elements: a positive semigroup increment would have size at least `m`,
whereas the whole Apéry set ends at `F + m`. -/
lemma topLevel_subset_maximalQ (S : NS) :
    S.Xlevel S.q ⊆ S.maximalQ := by
  -- Fix an element of the top Apéry level and unpack its interval bounds.
  intro x hx
  have hx' := (S.mem_Xlevel).1 hx
  have hxc := (S.inLevel_q_iff).1 hx'.2
  -- Top-level elements are positive, hence belong to the nonzero Apéry poset.
  have hxpos : 0 < x := by
    have hc := S.conductor_pos
    omega
  rw [NS.maximalQ]
  apply Finset.mem_filter.mpr
  refine ⟨(NS.mem_Q).mpr ⟨hx'.1, Nat.ne_of_gt hxpos⟩, ?_⟩
  -- Rule out a strictly larger Apéry element in the semigroup order.
  intro hnon
  rcases hnon with ⟨z, hzQ, hxz, hdiff⟩
  have hzQ' := (NS.mem_Q).mp hzQ
  have hztop := S.apery_le_frob_add_mult hzQ'.1
  -- The increment is a positive element of `S`, so it is at least `m`.
  have hdiffpos : 0 < z - x := by omega
  have hmle := S.mult_le hdiff hdiffpos
  -- But the conductor-to-`F + m` window has width strictly less than `m`.
  have hc : S.conductor = S.frob + 1 := rfl
  omega

/-- Paper 17, `prop:toptype`.  The three conditions are, in order,
`t(S) = |X_q|`, `Max X = X_q`, and `PF(S) ⊆ [c-m,c-1]`. -/
theorem prop_toptype (S : NS) :
    (type S = (S.Xlevel S.q).card ↔ S.maximalQ = S.Xlevel S.q) ∧
    (S.maximalQ = S.Xlevel S.q ↔
      PF S ⊆ Finset.Icc (S.conductor - S.mult) (S.conductor - 1)) := by
  -- The first equivalence follows from inclusion and the PF cardinality theorem.
  constructor
  · constructor
    · intro hcard
      symm
      apply Finset.eq_of_subset_of_card_le (topLevel_subset_maximalQ S)
      rw [card_maximalQ_eq_type, hcard]
    · intro heq
      rw [← card_maximalQ_eq_type, heq]
  -- For the second equivalence, translate maximal elements as `f + m`, `f ∈ PF`.
  constructor
  · intro heq f hf
    -- A pseudo-Frobenius number gives the maximal Apéry element `f + m`.
    have hx : f + S.mult ∈ S.maximalQ :=
      (maximalQ_iff_PF_add_mult S (f + S.mult)).mpr ⟨f, hf, rfl⟩
    rw [heq] at hx
    have hlevel := (S.inLevel_q_iff).1 ((S.mem_Xlevel).1 hx).2
    -- Every gap is at most `F = c - 1`; the top interval gives the lower bound.
    have hgap := S.le_frob ((mem_PF (S := S)).1 hf).1
    have hc : S.conductor = S.frob + 1 := rfl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro hpf
    symm
    apply Finset.Subset.antisymm (topLevel_subset_maximalQ S)
    -- It remains to show that every maximal Apéry element lies in the top level.
    intro x hx
    obtain ⟨f, hf, rfl⟩ := (maximalQ_iff_PF_add_mult S x).1 hx
    have hbounds := Finset.mem_Icc.mp (hpf hf)
    have hxQ := (Finset.mem_filter.mp hx).1
    have hxap := ((NS.mem_Q).mp hxQ).1
    apply (S.mem_Xlevel).mpr
    refine ⟨hxap, (S.inLevel_q_iff).mpr ⟨?_, ?_⟩⟩
    · omega
    · exact S.apery_lt_conductor_add_mult ((S.mem_apery).1 hxap)

/-! ## Graded Betti series and the Hilbert identity -/

/-- The multiplicity is primitive: two positive semigroup summands are each at
least `m`, so their sum cannot equal `m`. -/
lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  -- Apply the characterization of the finite primitive set.
  apply (S.mem_primitives).mpr
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  -- A hypothetical decomposition contradicts minimality of both summands.
  intro y z hy hz hypos hzpos heq
  have hmy := S.mult_le hy hypos
  have hmz := S.mult_le hz hzpos
  have hm := S.mult_pos
  omega

/-- The generating series `B_i(t) = Σ_d β_{i,d} t^d` of a table of graded
Betti numbers.  No finiteness is built into this definition. -/
noncomputable def gradedBettiSeries (β : ℕ → ℕ → ℕ) (i : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun d => (β i d : ℚ)

/-- The alternating Betti sum through homological degree `e - 1`, where
`e = S.embeddingDim`. -/
noncomputable def alternatingBettiSeries (S : NS) (β : ℕ → ℕ → ℕ) : ℚ⟦X⟧ :=
  ∑ i ∈ Finset.range S.embeddingDim, (-1 : ℚ⟦X⟧) ^ i * gradedBettiSeries β i

/-- The weighted polynomial denominator indexed by all primitive elements. -/
noncomputable def primitiveDenominator (S : NS) : ℚ⟦X⟧ :=
  ∏ p ∈ S.primitives, (1 - PowerSeries.X ^ p)

/-- The denominator after cancelling the variable of weight `m`. -/
noncomputable def nonmultiplicityDenominator (S : NS) : ℚ⟦X⟧ :=
  ∏ p ∈ S.primitives.erase S.mult, (1 - PowerSeries.X ^ p)

/-- The coefficientwise identity supplied by a finite minimal graded free
resolution of `k[S]` over the weighted polynomial ring.  This is an explicit
`Prop`, not an axiom: a resolution construction must prove it before the
paper-facing consequences can be used. -/
def GradedResolutionHilbertIdentity (S : NS) (β : ℕ → ℕ → ℕ) : Prop :=
  S.hilbertSeries * primitiveDenominator S = alternatingBettiSeries S β

/-- Split the primitive denominator into the multiplicity factor and all the
remaining weighted factors. -/
lemma primitiveDenominator_eq (S : NS) :
    primitiveDenominator S =
      (1 - PowerSeries.X ^ S.mult) * nonmultiplicityDenominator S := by
  -- Insert `m` into its erasure from the primitive finset.
  unfold primitiveDenominator nonmultiplicityDenominator
  calc
    (∏ p ∈ S.primitives, ((1 : ℚ⟦X⟧) - PowerSeries.X ^ p)) =
        ∏ p ∈ insert S.mult (S.primitives.erase S.mult),
          ((1 : ℚ⟦X⟧) - PowerSeries.X ^ p) := by
      rw [Finset.insert_erase (mult_mem_primitives S)]
    -- The erased set does not contain the newly inserted element.
    _ = ((1 : ℚ⟦X⟧) - PowerSeries.X ^ S.mult) *
        ∏ p ∈ S.primitives.erase S.mult, ((1 : ℚ⟦X⟧) - PowerSeries.X ^ p) := by
      rw [Finset.prod_insert (by simp)]

/-- Paper 17, `thm:hilbert`, conditional only on the standard graded
minimal-resolution Hilbert identity.  The products are indexed directly by
the primitive values, which is equivalent to the paper's `i = 2, …, e` after
ordering `P` with `p₁ = m`. -/
theorem thm_hilbert (S : NS) (β : ℕ → ℕ → ℕ)
    (hresolution : GradedResolutionHilbertIdentity S β) :
    alternatingBettiSeries S β =
      S.aperySeries * nonmultiplicityDenominator S := by
  -- Rewrite the resolution denominator and substitute the Apéry identity.
  unfold GradedResolutionHilbertIdentity at hresolution
  rw [primitiveDenominator_eq] at hresolution
  have hapery := S.hilbertSeries_mul_one_sub_X_pow
  -- Commute the two denominator factors and cancel the Apéry product syntactically.
  calc
    alternatingBettiSeries S β =
        S.hilbertSeries *
          ((1 - PowerSeries.X ^ S.mult) * nonmultiplicityDenominator S) :=
      hresolution.symm
    _ = (S.hilbertSeries * (1 - PowerSeries.X ^ S.mult)) *
          nonmultiplicityDenominator S := by rw [mul_assoc]
    _ = S.aperySeries * nonmultiplicityDenominator S := by rw [hapery]

/-! ## Factorization order and tangent stabilization -/

open Section5

/-- Maximum length of a primitive factorization.  The bound `s / m` is valid
because every primitive summand is at least `m`; `sumExact` also makes the
set of candidate lengths finite and gives an empty-sum representation of zero. -/
noncomputable def ord (S : NS) (s : ℕ) : ℕ :=
  Nat.findGreatest (fun r => s ∈ sumExact S.primitives r) (s / S.mult)

/-- Every primitive summand is bounded below by the multiplicity. -/
lemma primitive_ge_mult (S : NS) {a : ℕ} (ha : a ∈ S.primitives) :
    S.mult ≤ a := by
  have ha' := (S.mem_primitives).1 ha
  exact S.mult_le ha'.1 ha'.2.1

/-- Every primitive summand is smaller than `c + m`. -/
lemma primitive_lt_conductor_add_mult_local (S : NS) {a : ℕ}
    (ha : a ∈ S.primitives) : a < S.conductor + S.mult :=
  S.primitive_lt_conductor_add_mult ((S.mem_primitives).1 ha)

/-- Any candidate factorization length is at most `ord`. -/
lemma le_ord_of_mem_sumExact (S : NS) {s r : ℕ}
    (hr : s ∈ sumExact S.primitives r) : r ≤ ord S s := by
  -- The lower bound on each summand bounds the length by `s / m`.
  have hge : r * S.mult ≤ s := sumExact_ge (fun a ha => primitive_ge_mult S ha) hr
  have hbound : r ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2 (by simpa [Nat.mul_comm] using hge)
  exact Nat.le_findGreatest hbound hr

/-- The maximum order is attained for every element of the semigroup. -/
lemma mem_sumExact_ord (S : NS) {s : ℕ} (hs : s ∈ S) :
    s ∈ sumExact S.primitives (ord S s) := by
  -- Choose an arbitrary primitive factorization supplied by the project API.
  rcases Section5.exists_list_primitives S hs with ⟨l, hprim, hsum⟩
  have hlist : ∀ a ∈ l, a ∈ S.primitives := by
    intro a ha
    exact (S.mem_primitives).2 (hprim a ha)
  have hmem : s ∈ sumExact S.primitives l.length := by
    rw [← hsum]
    exact list_sum_mem_sumExact hlist
  -- Its length lies below the search bound, so `findGreatest_spec` applies.
  have hge : l.length * S.mult ≤ s :=
    sumExact_ge (fun a ha => primitive_ge_mult S ha) hmem
  have hbound : l.length ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2 (by simpa [Nat.mul_comm] using hge)
  exact Nat.findGreatest_spec
    (P := fun r => s ∈ sumExact S.primitives r)
    (m := l.length) (n := s / S.mult) hbound hmem

/-- Zero has order zero. -/
lemma ord_zero (S : NS) : ord S 0 = 0 := by
  -- The empty sum gives a length-zero representation; all positive lengths are
  -- excluded by the lower bound `r * m ≤ 0`.
  apply le_antisymm
  · by_contra hpos
    have hr : 0 < ord S 0 := Nat.pos_of_ne_zero (by omega)
    have hmem := mem_sumExact_ord S S.zero_mem
    have hge : ord S 0 * S.mult ≤ 0 :=
      sumExact_ge (fun a ha => primitive_ge_mult S ha) hmem
    have hm := S.mult_pos
    nlinarith
  · exact Nat.zero_le _

/-- `a` copies of the multiplicity form an exact length-`a` sum. -/
lemma mul_mult_mem_sumExact (S : NS) (a : ℕ) :
    a * S.mult ∈ sumExact S.primitives a := by
  induction a with
  | zero => exact mem_sumExact_zero.mpr (by simp)
  | succ a ih =>
      rw [mem_sumExact_succ]
      exact ⟨a * S.mult, ih, S.mult, mult_mem_primitives S, by rw [Nat.succ_mul]⟩

/-- Adding `a` copies of `m` raises the order by at least `a`. -/
lemma ord_add_mul_mult_ge (S : NS) {s : ℕ} (hs : s ∈ S) (a : ℕ) :
    ord S s + a ≤ ord S (s + a * S.mult) := by
  -- Concatenate a maximal factorization with the canonical `m`-factorization.
  have hadd := Section5.sumExact_add_mem (mem_sumExact_ord S hs)
    (mul_mult_mem_sumExact S a)
  exact le_ord_of_mem_sumExact S hadd

/-- The tangent deficit used in `prop:stabilization`. -/
def tangentDeficit (S : NS) (w k : ℕ) : ℕ := ord S (w + k * S.mult) - k

/-- Split an exact primitive sum into summands greater than `m` and copies of
`m`.  The number `r` counts the nonmultiplicity summands. -/
lemma sumExact_split_mult (S : NS) {n x : ℕ}
    (hx : x ∈ sumExact S.primitives n) :
    ∃ r y : ℕ, r ≤ n ∧ y ∈ sumExact (S.primitives.erase S.mult) r ∧
      y + (n - r) * S.mult = x := by
  induction n generalizing x with
  | zero =>
      -- The only length-zero sum is the empty sum.
      have hx0 := mem_sumExact_zero.mp hx
      exact ⟨0, 0, le_rfl, mem_sumExact_zero.mpr rfl, by simp [hx0]⟩
  | succ n ih =>
      -- Remove the final summand and split the shorter factorization.
      rw [mem_sumExact_succ] at hx
      rcases hx with ⟨z, hz, a, ha, rfl⟩
      rcases ih hz with ⟨r, y, hr, hy, heq⟩
      by_cases ham : a = S.mult
      · subst a
        -- A final `m` joins the multiplicity block.
        refine ⟨r, y, by omega, hy, ?_⟩
        have hcount : n + 1 - r = (n - r) + 1 := by omega
        rw [hcount, Nat.add_mul, Nat.one_mul, ← heq]
        omega
      · -- Any other final summand joins the nonmultiplicity block.
        have ha' : a ∈ S.primitives.erase S.mult := Finset.mem_erase.mpr ⟨ham, ha⟩
        have hy' : y + a ∈ sumExact (S.primitives.erase S.mult) (r + 1) := by
          rw [mem_sumExact_succ]
          exact ⟨y, hy, a, ha', rfl⟩
        refine ⟨r + 1, y + a, by omega, hy', ?_⟩
        have hcount : n + 1 - (r + 1) = n - r := by omega
        rw [hcount, ← heq]
        omega

/-- The key finite-factorization estimate: every deficit occurring at `k ≥ w`
also occurs at `w`.  This is the explicit calculation in the proof of
`thm:cmcriterion`, isolated for reuse. -/
lemma deficit_le_deficit_at_w (S : NS) {w k d : ℕ}
    (hk : w ≤ k)
    (hfac : w + k * S.mult ∈ sumExact S.primitives (k + d)) :
    d ≤ tangentDeficit S w w := by
  -- Separate the `r` summands greater than `m` from the copies of `m`.
  rcases sumExact_split_mult S hfac with ⟨r, y, hr, hy, heq⟩
  have hlower : r * (S.mult + 1) ≤ y := by
    apply sumExact_ge _ hy
    intro a ha
    have ha' := Finset.mem_erase.mp ha
    have hge := primitive_ge_mult S ha'.2
    omega
  -- Cast to `ℤ` to avoid truncated subtraction in the factorization equation.
  have heqZ : (y : ℤ) + ((k + d - r : ℕ) : ℤ) * (S.mult : ℤ) =
      (w : ℤ) + (k : ℤ) * (S.mult : ℤ) := by exact_mod_cast heq
  rw [Nat.cast_sub hr] at heqZ
  push_cast at heqZ
  have hlowerZ : (r : ℤ) * ((S.mult : ℤ) + 1) ≤ (y : ℤ) := by
    exact_mod_cast hlower
  -- Substitution gives `d*m + r ≤ w`, the numerical heart of the paper proof.
  have hkeyZ : (d : ℤ) * (S.mult : ℤ) + (r : ℤ) ≤ (w : ℤ) := by
    nlinarith
  have hkey : d * S.mult + r ≤ w := by exact_mod_cast hkeyZ
  have hrw : r ≤ w := by omega
  -- Replace `k` by `w` in the multiplicity block; the total sum is unchanged.
  have hcount : k + d - r = (w - r + d) + (k - w) := by omega
  rw [hcount, Nat.add_mul] at heq
  have hkm : k * S.mult = w * S.mult + (k - w) * S.mult := by
    rw [← Nat.add_mul]
    congr 2
    omega
  rw [hkm] at heq
  have htarget : y + (w - r + d) * S.mult = w + w * S.mult := by omega
  -- The same nonmultiplicity summands now give a length `w + d` factorization.
  have hyFull : y ∈ sumExact S.primitives r :=
    sumExact_mono_subset (Finset.erase_subset S.mult S.primitives) hy
  have hadd := Section5.sumExact_add_mem hyFull (mul_mult_mem_sumExact S (w - r + d))
  have hlen : r + (w - r + d) = w + d := by omega
  have hfacW : w + w * S.mult ∈ sumExact S.primitives (w + d) := by
    rw [← htarget, ← hlen]
    exact hadd
  have hle := le_ord_of_mem_sumExact S hfacW
  unfold tangentDeficit
  omega

/-- For `k ≥ w`, the tangent deficit equals its value at `w`. -/
lemma tangentDeficit_eq_at_w (S : NS) {w k : ℕ}
    (hw : w ∈ S.apery) (hk : w ≤ k) :
    tangentDeficit S w k = tangentDeficit S w w := by
  have hwS : w ∈ S := ((S.mem_apery).1 hw).1
  have hwkS : w + k * S.mult ∈ S := S.add_mem hwS (S.mul_mult_mem k)
  have hwwS : w + w * S.mult ∈ S := S.add_mem hwS (S.mul_mult_mem w)
  -- First prove the upper bound using a maximal factorization at `k`.
  have hkord : k ≤ ord S (w + k * S.mult) := by
    have h := ord_add_mul_mult_ge S hwS k
    omega
  have hfac : w + k * S.mult ∈
      sumExact S.primitives (k + (ord S (w + k * S.mult) - k)) := by
    have h := mem_sumExact_ord S hwkS
    convert h using 2 <;> omega
  have hupper : ord S (w + k * S.mult) - k ≤ tangentDeficit S w w :=
    deficit_le_deficit_at_w S hk hfac
  -- Monotonicity in `k` gives the reverse inequality by adding `k-w` copies of `m`.
  have hlower := ord_add_mul_mult_ge S hwwS (k - w)
  have hsum : w + w * S.mult + (k - w) * S.mult = w + k * S.mult := by
    rw [Nat.add_assoc, ← Nat.add_mul]
    congr 2
    omega
  rw [hsum] at hlower
  unfold tangentDeficit at hupper ⊢
  omega

/-! ## The stabilized graded-piece cardinality -/

/-- The finite stabilization bound `D₀ = max_w (w + d_w(w))`. -/
noncomputable def tangentStabilizationBound (S : NS) : ℕ :=
  S.apery.sup fun w => w + tangentDeficit S w w

/-- Each Apéry residue contributes at most `D₀` to the defining maximum. -/
lemma le_tangentStabilizationBound (S : NS) {w : ℕ} (hw : w ∈ S.apery) :
    w + tangentDeficit S w w ≤ tangentStabilizationBound S := by
  unfold tangentStabilizationBound
  exact Finset.le_sup (α := ℕ)
    (f := fun w : ℕ => w + tangentDeficit S w w) hw

/-- A finite monomial model for the degree-`d` tangent graded piece.  An
exact-order factorization has value below `d * (c+m)`, so the displayed range
contains every semigroup monomial of order `d`. -/
noncomputable def tangentOrderFinset (S : NS) (d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (d * (S.conductor + S.mult) + 1)).filter
    (fun s => s ∈ S ∧ ord S s = d)

/-- Membership in the finite tangent model is exactly semigroup membership
and the prescribed factorization order. -/
lemma mem_tangentOrderFinset (S : NS) {d x : ℕ} :
    x ∈ tangentOrderFinset S d ↔ x ∈ S ∧ ord S x = d := by
  classical
  unfold tangentOrderFinset
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨hxS, hord⟩
    refine ⟨?_, hxS, hord⟩
    have hspec := mem_sumExact_ord S hxS
    by_cases hd : d = 0
    · rw [hord, hd, mem_sumExact_zero] at hspec
      have hx0 : x = 0 := hspec
      omega
    · -- For positive order, the upper bound on primitives bounds the monomial.
      have hxlt : x < d * (S.conductor + S.mult) := by
        rw [← hord]
        exact sumExact_lt_mul
          (by have := S.conductor_pos; have := S.mult_pos; omega)
          (fun a ha => primitive_lt_conductor_add_mult_local S ha)
          (by omega) hspec
      omega

/-- The stabilized monomial selected in the residue class of `w` and degree `d`. -/
noncomputable def stabilizedElement (S : NS) (w d : ℕ) : ℕ :=
  w + (d - tangentDeficit S w w) * S.mult

/-- Two shifts of the same semigroup element by multiples of `m` cannot have
the same order unless the numbers of shifts agree. -/
lemma apery_shift_eq_of_ord_eq (S : NS) {w a b : ℕ} (hwS : w ∈ S)
    (h : ord S (w + a * S.mult) = ord S (w + b * S.mult)) : a = b := by
  rcases le_total a b with hab | hba
  · -- If `a ≤ b`, appending `b-a` copies of `m` forces the two orders apart.
    have hadd := ord_add_mul_mult_ge S (S.add_mem hwS (S.mul_mult_mem a)) (b - a)
    have heq : w + a * S.mult + (b - a) * S.mult = w + b * S.mult := by
      rw [Nat.add_assoc, ← Nat.add_mul]
      congr 2
      omega
    rw [heq, ← h] at hadd
    omega
  · -- The reverse comparison is identical.
    have hadd := ord_add_mul_mult_ge S (S.add_mem hwS (S.mul_mult_mem b)) (a - b)
    have heq : w + b * S.mult + (a - b) * S.mult = w + a * S.mult := by
      rw [Nat.add_assoc, ← Nat.add_mul]
      congr 2
      omega
    rw [heq, h] at hadd
    omega

/-- In degree at least `D₀`, the stabilized element has the required order. -/
lemma stabilizedElement_mem (S : NS) {w d : ℕ} (hw : w ∈ S.apery)
    (hd : tangentStabilizationBound S ≤ d) :
    stabilizedElement S w d ∈ tangentOrderFinset S d := by
  -- Name the deficit and selected shift once, avoiding any ambiguity in nested
  -- natural-number subtractions.
  let D := tangentDeficit S w w
  let k := d - D
  have hbound : w + D ≤ d := by
    exact (le_tangentStabilizationBound S hw).trans hd
  -- The selected shift is at least `w`, so the stabilization formula applies.
  have hk : w ≤ k := by
    dsimp [k]
    omega
  have hdef : tangentDeficit S w k = D := by
    dsimp [k, D]
    exact tangentDeficit_eq_at_w S hw hk
  have hdef' : ord S (w + k * S.mult) - k = D := hdef
  have hkd : k + D = d := by
    dsimp [k]
    omega
  -- Appending `k` copies of `m` also shows that the subtraction is not truncated.
  have hkord : k ≤ ord S (w + k * S.mult) := by
    have h := ord_add_mul_mult_ge S ((S.mem_apery).1 hw).1 k
    omega
  -- Convert the deficit equality to the exact order `d`.
  have hord : ord S (stabilizedElement S w d) = d := by
    change ord S (w + k * S.mult) = d
    have heq : ord S (w + k * S.mult) = D + k :=
      (Nat.sub_eq_iff_eq_add hkord).mp hdef'
    omega
  rw [mem_tangentOrderFinset]
  refine ⟨?_, hord⟩
  exact S.add_mem ((S.mem_apery).1 hw).1 (S.mul_mult_mem _)

/-- In every degree `d ≥ D₀`, the stabilized elements give a bijection from
`Ap(S,m)` onto the finite monomial basis of the degree-`d` tangent piece. -/
lemma tangentOrderFinset_card (S : NS) {d : ℕ}
    (hd : tangentStabilizationBound S ≤ d) :
    (tangentOrderFinset S d).card = S.apery.card := by
  classical
  -- Use `w ↦ w + (d-d_w(w))m` as the explicit bijection.
  symm
  apply Finset.card_bij (fun w _ => stabilizedElement S w d)
  · intro w hw
    exact stabilizedElement_mem S hw hd
  · -- Injectivity follows from distinct residue classes of Apéry elements.
    intro w₁ hw₁ w₂ hw₂ heq
    have hmod : w₁ % S.mult = w₂ % S.mult := by
      have h := congrArg (fun x : ℕ => x % S.mult) heq
      simpa [stabilizedElement, Nat.add_mod] using h
    let r : Fin S.mult := ⟨w₁ % S.mult, Nat.mod_lt _ S.mult_pos⟩
    have hu := S.apery_one_per_residue r
    apply hu.unique
    · exact ⟨hw₁, rfl⟩
    · exact ⟨hw₂, hmod.symm⟩
  · -- For surjectivity, write an arbitrary monomial above its Apéry representative.
    intro x hx
    have hx' := (mem_tangentOrderFinset S).1 hx
    let r : Fin S.mult := ⟨x % S.mult, Nat.mod_lt _ S.mult_pos⟩
    let w := S.aperyRep r
    let kx := (x - w) / S.mult
    have hw : w ∈ S.apery := (S.mem_apery).2 (S.aperyRep_apery r)
    have hxdecomp : x = w + kx * S.mult := by
      exact eq_aperyRep_add_mul hx'.1
    -- Compare its shift with the stabilized shift; equal orders force equality.
    let k₀ := d - tangentDeficit S w w
    have htargetmem := stabilizedElement_mem S hw hd
    have htargetord := ((mem_tangentOrderFinset S).1 htargetmem).2
    have hord : ord S (w + kx * S.mult) = ord S (w + k₀ * S.mult) := by
      rw [← hxdecomp, hx'.2]
      simpa only [stabilizedElement, k₀] using htargetord.symm
    have hk : kx = k₀ := apery_shift_eq_of_ord_eq S ((S.mem_apery).1 hw).1 hord
    refine ⟨w, hw, ?_⟩
    unfold stabilizedElement
    change w + k₀ * S.mult = x
    rw [← hk, ← hxdecomp]

/-- Paper 17, `prop:stabilization`.  The second conjunct identifies the
graded dimension with the cardinality of the explicit finite monomial basis
`tangentOrderFinset`; this is the rank of the vector space with those
monomials as basis, not an uninterpreted dimension symbol. -/
theorem prop_stabilization (S : NS) :
    (∀ w ∈ S.apery, ∀ k : ℕ, w ≤ k →
      tangentDeficit S w k = tangentDeficit S w w) ∧
    (∀ d : ℕ, tangentStabilizationBound S ≤ d →
      (tangentOrderFinset S d).card = S.mult) := by
  constructor
  · intro w hw k hk
    exact tangentDeficit_eq_at_w S hw hk
  · intro d hd
    rw [tangentOrderFinset_card S hd, S.apery_card]

/-! ## Polynomial generating functions for the genus formula -/

/-- The finite Apéry polynomial `A(t) = Σ_{w∈Ap} t^w`. -/
noncomputable def aperyPolynomial (S : NS) : Polynomial ℚ :=
  ∑ w ∈ S.apery, Polynomial.X ^ w

/-- A finite Betti generating polynomial, using `N` as an explicit support bound. -/
noncomputable def bettiPolynomial (β : ℕ → ℕ → ℕ) (N i : ℕ) : Polynomial ℚ :=
  ∑ d ∈ Finset.range N, Polynomial.monomial d (β i d : ℚ)

/-- The finite alternating Betti polynomial.  Scalar signs make Hasse
linearity available directly. -/
noncomputable def alternatingBettiPolynomial (S : NS) (β : ℕ → ℕ → ℕ) (N : ℕ) :
    Polynomial ℚ :=
  ∑ i ∈ Finset.range S.embeddingDim,
    (-1 : ℚ) ^ i • bettiPolynomial β N i

/-- The denominator after removal of the multiplicity variable, now as a
polynomial rather than a power series. -/
noncomputable def nonmultiplicityPolynomialDenominator (S : NS) : Polynomial ℚ :=
  ∏ p ∈ S.primitives.erase S.mult, (1 - Polynomial.X ^ p)

/-- The finite polynomial form of the graded-resolution identity. -/
def GradedResolutionPolynomialIdentity (S : NS) (β : ℕ → ℕ → ℕ) (N : ℕ) : Prop :=
  alternatingBettiPolynomial S β N =
    aperyPolynomial S * nonmultiplicityPolynomialDenominator S

/-- The printed finite alternating binomial sum. -/
noncomputable def gradedChooseSum (S : NS) (β : ℕ → ℕ → ℕ) (N e : ℕ) : ℚ :=
  ∑ i ∈ Finset.range S.embeddingDim, (-1 : ℚ) ^ i *
    ∑ d ∈ Finset.range N, (β i d : ℚ) * (d.choose e : ℚ)

/-- The Hasse-derivative encoding of the same binomial sum. -/
noncomputable def bettiChooseMoment (S : NS) (β : ℕ → ℕ → ℕ) (N e : ℕ) : ℚ :=
  ((Polynomial.hasseDeriv e) (alternatingBettiPolynomial S β N)).eval 1

/-- Evaluation commutes with an arbitrary finite sum of polynomials. -/
lemma eval_finset_sum_nat (T : Finset ℕ) (f : ℕ → Polynomial ℚ) (r : ℚ) :
    (∑ x ∈ T, f x).eval r = ∑ x ∈ T, (f x).eval r := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

/-- Evaluation at one of the Apéry polynomial is the multiplicity. -/
lemma aperyPolynomial_eval_one (S : NS) :
    (aperyPolynomial S).eval 1 = (S.mult : ℚ) := by
  simp [aperyPolynomial, eval_finset_sum_nat, S.apery_card]

/-- The derivative of the Apéry polynomial at one is the Apéry sum. -/
lemma aperyPolynomial_derivative_eval_one (S : NS) :
    (aperyPolynomial S).derivative.eval 1 = ∑ w ∈ S.apery, (w : ℚ) := by
  simp [aperyPolynomial, eval_finset_sum_nat, Polynomial.derivative_sum,
    Polynomial.derivative_X_pow]

/-- The geometric polynomial `1 + t + … + t^(p-1)`. -/
noncomputable def geomPoly (p : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range p, Polynomial.X ^ j

/-- Evaluation of the geometric polynomial at one. -/
lemma geomPoly_eval_one (p : ℕ) : (geomPoly p).eval 1 = (p : ℚ) := by
  simp [geomPoly, Polynomial.eval_geom_sum]

/-- The sum of the first `p` natural numbers, in rational arithmetic. -/
lemma sum_range_cast_id (p : ℕ) :
    (∑ j ∈ Finset.range p, (j : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The derivative of the geometric polynomial at one. -/
lemma geomPoly_derivative_eval_one (p : ℕ) :
    (geomPoly p).derivative.eval 1 = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
  simp only [geomPoly, Polynomial.derivative_sum, Polynomial.derivative_X_pow,
    eval_finset_sum_nat, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_natCast, one_pow, mul_one]
  exact sum_range_cast_id p

/-- The factorization `1-t^p = (1-t)(1+…+t^(p-1))`. -/
lemma one_sub_X_pow_eq (p : ℕ) :
    (1 - Polynomial.X ^ p : Polynomial ℚ) = (1 - Polynomial.X) * geomPoly p := by
  exact (mul_neg_geom_sum Polynomial.X p).symm

/-- The geometric product indexed by all primitives except `m`. -/
noncomputable def geomProduct (S : NS) : Polynomial ℚ :=
  ∏ p ∈ S.primitives.erase S.mult, geomPoly p

/-- Split off the common `(1-t)^(e-1)` factor in the denominator. -/
lemma nonmultiplicityPolynomialDenominator_eq (S : NS) :
    nonmultiplicityPolynomialDenominator S =
      (1 - Polynomial.X) ^ (S.embeddingDim - 1) * geomProduct S := by
  classical
  unfold nonmultiplicityPolynomialDenominator geomProduct
  calc
    (∏ p ∈ S.primitives.erase S.mult, (1 - Polynomial.X ^ p)) =
        ∏ p ∈ S.primitives.erase S.mult, ((1 - Polynomial.X) * geomPoly p) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact one_sub_X_pow_eq p
    _ = (∏ p ∈ S.primitives.erase S.mult, (1 - Polynomial.X)) * geomProduct S := by
      rw [Finset.prod_mul_distrib]
      rfl
    _ = (1 - Polynomial.X) ^ (S.embeddingDim - 1) * geomProduct S := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (mult_mem_primitives S)]
      rfl

/-- Evaluation of the geometric product at one is the primitive-weight product. -/
lemma geomProduct_eval_one (S : NS) :
    (geomProduct S).eval 1 = ∏ p ∈ S.primitives.erase S.mult, (p : ℚ) := by
  simp [geomProduct, Polynomial.eval_prod, geomPoly_eval_one]

/-- Logarithmic-derivative identity for a finite product of geometric
polynomials.  The factor `2` avoids any natural-number division. -/
lemma geomProduct_derivative_eval_twice (T : Finset ℕ) :
    2 * (Polynomial.derivative (∏ p ∈ T, geomPoly p)).eval 1 =
      (∏ p ∈ T, (p : ℚ)) * ∑ p ∈ T, ((p : ℚ) - 1) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha,
        Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_prod, geomPoly_eval_one, geomPoly_derivative_eval_one]
      linear_combination (a : ℚ) * ih

/-- The Hasse binomial moment is exactly the printed finite sum. -/
lemma bettiChooseMoment_eq_gradedChooseSum (S : NS) (β : ℕ → ℕ → ℕ) (N e : ℕ) :
    bettiChooseMoment S β N e = gradedChooseSum S β N e := by
  classical
  simp [bettiChooseMoment, gradedChooseSum, alternatingBettiPolynomial,
    bettiPolynomial, map_sum, eval_finset_sum_nat, Polynomial.hasseDeriv_monomial,
    mul_comm]

/-! ## The Apéry sum and the Taylor coefficient -/

/-- The Apéry sum in terms of the genus, in rational arithmetic. -/
lemma apery_sum_cast (S : NS) :
    (∑ w ∈ S.apery, (w : ℚ)) =
      (S.mult : ℚ) * (S.genus : ℚ) +
        (S.mult : ℚ) * ((S.mult : ℚ) - 1) / 2 := by
  classical
  -- Reindex the Apéry sum by the residue type `Fin m`.
  have hsum : (∑ w ∈ S.apery, (w : ℚ)) =
      ∑ r : Fin S.mult, (S.aperyRep r : ℚ) := by
    rw [Finset.sum_subtype (p := fun w => w ∈ S.apery) S.apery
      (fun x => Iff.rfl) (fun w => (w : ℚ))]
    rw [← Equiv.sum_comp S.aperyEquiv (fun w : ↥S.apery => (w.1 : ℚ))]
    rfl
  rw [hsum]
  calc
    (∑ r : Fin S.mult, (S.aperyRep r : ℚ)) =
        ∑ r : Fin S.mult,
          ((r.1 : ℚ) + (S.mult : ℚ) * (S.kunzCoord r : ℚ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact_mod_cast S.aperyRep_eq_residue_add_mul_kunz r
    _ = (∑ r : Fin S.mult, (r.1 : ℚ)) +
        (S.mult : ℚ) * ∑ r : Fin S.mult, (S.kunzCoord r : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (S.mult : ℚ) * ((S.mult : ℚ) - 1) / 2 +
        (S.mult : ℚ) * (S.genus : ℚ) := by
      -- The residue sum is triangular and the Kunz sum is the genus.
      have hres : (∑ r : Fin S.mult, (r.1 : ℚ)) =
          (S.mult : ℚ) * ((S.mult : ℚ) - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℚ)) S.mult]
        exact sum_range_cast_id S.mult
      have hg : (S.genus : ℚ) = ∑ r : Fin S.mult, (S.kunzCoord r : ℚ) := by
        exact_mod_cast Paper30.CensusData.genus_eq_sum_kunz S
      rw [hres, hg]
    _ = (S.mult : ℚ) * (S.genus : ℚ) +
        (S.mult : ℚ) * ((S.mult : ℚ) - 1) / 2 := by ring

/-- Move the sign out of a power of `-X`. -/
lemma neg_X_pow_eq (n : ℕ) :
    (-Polynomial.X : Polynomial ℚ) ^ n =
      Polynomial.C ((-1 : ℚ) ^ n) * Polynomial.X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, pow_succ, Polynomial.C_mul]
      simp only [Polynomial.C_neg, Polynomial.C_1]
      ring

/-- The `e`-th Hasse moment of `(1-t)^(e-1) C(t)` at one is
`(-1)^(e-1) C'(1)`.  This is the algebraic content of the derivative step in
`thm:genusformula`. -/
lemma hasse_moment_one_sub_pow (B C : Polynomial ℚ) {e : ℕ} (he : 0 < e)
    (hB : B = (1 - Polynomial.X) ^ (e - 1) * C) :
    ((Polynomial.hasseDeriv e) B).eval 1 =
      (-1 : ℚ) ^ (e - 1) * C.derivative.eval 1 := by
  -- Taylor expansion at one turns `1-X` into `-X` and preserves products.
  have hT : Polynomial.taylor 1 B =
      (-Polynomial.X) ^ (e - 1) * Polynomial.taylor 1 C := by
    rw [hB, Polynomial.taylor_mul, Polynomial.taylor_pow]
    congr 1
    simp [Polynomial.taylor_apply]
  -- Only the coefficient `1 + (e-1) = e` survives the power of `X`.
  rw [← Polynomial.taylor_coeff]
  rw [show e = 1 + (e - 1) by omega, hT, neg_X_pow_eq, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.taylor_coeff_one]
  congr 2 <;> omega

/-! ## The genus formula -/

/-- Split the full primitive-weight product at the multiplicity. -/
lemma primitiveWeightProduct_eq (S : NS) :
    (∏ p ∈ S.primitives, (p : ℚ)) =
      (S.mult : ℚ) * ∏ p ∈ S.primitives.erase S.mult, (p : ℚ) := by
  classical
  calc
    (∏ p ∈ S.primitives, (p : ℚ)) =
        ∏ p ∈ insert S.mult (S.primitives.erase S.mult), (p : ℚ) := by
      rw [Finset.insert_erase (mult_mem_primitives S)]
    _ = (S.mult : ℚ) * ∏ p ∈ S.primitives.erase S.mult, (p : ℚ) := by
      rw [Finset.prod_insert (by simp)]

/-- The product of the nonmultiplicity primitive weights is positive. -/
lemma nonmultWeightProduct_pos (S : NS) :
    0 < ∏ p ∈ S.primitives.erase S.mult, (p : ℚ) := by
  apply Finset.prod_pos
  intro p hp
  have hpprim := (S.mem_primitives).1 (Finset.mem_erase.mp hp).2
  exact_mod_cast hpprim.2.1

/-- Split the sum of `p-1` over all primitives at the multiplicity. -/
lemma primitiveWeightSubOneSum_eq (S : NS) :
    (∑ p ∈ S.primitives, ((p : ℚ) - 1)) =
      ((S.mult : ℚ) - 1) + ∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1) := by
  classical
  calc
    (∑ p ∈ S.primitives, ((p : ℚ) - 1)) =
        ∑ p ∈ insert S.mult (S.primitives.erase S.mult), ((p : ℚ) - 1) := by
      rw [Finset.insert_erase (mult_mem_primitives S)]
    _ = ((S.mult : ℚ) - 1) +
        ∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1) := by
      rw [Finset.sum_insert (by simp)]

/-- The derivative of the geometric product in the form used below. -/
lemma geomProduct_derivative_eval (S : NS) :
    (geomProduct S).derivative.eval 1 =
      (∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) *
        (∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1)) / 2 := by
  have h := geomProduct_derivative_eval_twice (S.primitives.erase S.mult)
  change 2 * (geomProduct S).derivative.eval 1 = _ at h
  linarith

/-- Expand the Hasse Betti moment into the Apéry sum and the geometric
logarithmic derivative. -/
lemma bettiChooseMoment_expansion (S : NS) (β : ℕ → ℕ → ℕ) (N : ℕ)
    (hresolution : GradedResolutionPolynomialIdentity S β N)
    (he : 0 < S.embeddingDim) :
    bettiChooseMoment S β N S.embeddingDim =
      (-1 : ℚ) ^ (S.embeddingDim - 1) *
        ((∑ w ∈ S.apery, (w : ℚ)) *
            (∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) +
          (S.mult : ℚ) *
            ((∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) *
              (∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1)) / 2)) := by
  -- Factor the denominator and apply the general Taylor-coefficient lemma.
  have hB : alternatingBettiPolynomial S β N =
      (1 - Polynomial.X) ^ (S.embeddingDim - 1) *
        (aperyPolynomial S * geomProduct S) := by
    rw [hresolution, nonmultiplicityPolynomialDenominator_eq]
    ring
  have hmoment := hasse_moment_one_sub_pow
    (alternatingBettiPolynomial S β N) (aperyPolynomial S * geomProduct S) he hB
  unfold bettiChooseMoment
  rw [hmoment]
  -- Expand the derivative of `A * R₀` and substitute both evaluations.
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    aperyPolynomial_derivative_eval_one, aperyPolynomial_eval_one,
    geomProduct_eval_one, geomProduct_derivative_eval]

/-- Paper 17, `thm:genusformula`, under the finite polynomial form of the
standard graded minimal-resolution identity. -/
theorem thm_genusformula (S : NS) (β : ℕ → ℕ → ℕ) (N : ℕ)
    (hresolution : GradedResolutionPolynomialIdentity S β N) :
    (S.genus : ℚ) =
      ((-1 : ℚ) ^ (S.embeddingDim - 1) /
          (∏ p ∈ S.primitives, (p : ℚ))) * gradedChooseSum S β N S.embeddingDim -
        (∑ p ∈ S.primitives, ((p : ℚ) - 1)) / 2 := by
  have he : 0 < S.embeddingDim := by
    unfold NS.embeddingDim
    exact Finset.card_pos.mpr ⟨S.mult, mult_mem_primitives S⟩
  have hm : (S.mult : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt S.mult_pos)
  have hP : (∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) ≠ 0 :=
    ne_of_gt (nonmultWeightProduct_pos S)
  -- Replace the printed binomial sum by its Taylor/Hasse expansion.
  rw [← bettiChooseMoment_eq_gradedChooseSum S β N S.embeddingDim]
  rw [bettiChooseMoment_expansion S β N hresolution he]
  rw [primitiveWeightProduct_eq, primitiveWeightSubOneSum_eq]
  -- The two signs cancel, leaving the ordinary derivative of `A * R₀`.
  have hsign : ((-1 : ℚ) ^ (S.embeddingDim - 1)) *
      ((-1 : ℚ) ^ (S.embeddingDim - 1)) = 1 := by
    rw [← mul_pow]
    norm_num
  have hcancel :
      ((-1 : ℚ) ^ (S.embeddingDim - 1) /
          ((S.mult : ℚ) * ∏ p ∈ S.primitives.erase S.mult, (p : ℚ))) *
        ((-1 : ℚ) ^ (S.embeddingDim - 1) *
          ((∑ w ∈ S.apery, (w : ℚ)) *
              (∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) +
            (S.mult : ℚ) *
              ((∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) *
                (∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1)) / 2))) =
        ((∑ w ∈ S.apery, (w : ℚ)) *
            (∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) +
          (S.mult : ℚ) *
            ((∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) *
              (∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1)) / 2)) /
          ((S.mult : ℚ) * ∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) := by
    calc
      _ = (((-1 : ℚ) ^ (S.embeddingDim - 1)) *
          ((-1 : ℚ) ^ (S.embeddingDim - 1))) *
          ((∑ w ∈ S.apery, (w : ℚ)) *
              (∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) +
            (S.mult : ℚ) *
              ((∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) *
                (∑ p ∈ S.primitives.erase S.mult, ((p : ℚ) - 1)) / 2)) /
          ((S.mult : ℚ) * ∏ p ∈ S.primitives.erase S.mult, (p : ℚ)) := by ring
      _ = _ := by rw [hsign]; ring
  rw [hcancel, apery_sum_cast]
  -- Clear the two nonzero denominators and expand the resulting identity.
  field_simp [hm, hP]
  ring

/-! ## Squarefree-divisor shifts and their combinatorics -/

/-- Membership of an integer shift in the semigroup, with no truncated
natural-number subtraction. -/
def shiftMem (S : NS) (z : ℤ) : Prop := ∃ t : ℕ, t ∈ S ∧ (t : ℤ) = z

/-- Membership of an integer shift in `PF(S)`. -/
def shiftPF (S : NS) (z : ℤ) : Prop := ∃ f : ℕ, f ∈ PF S ∧ (f : ℤ) = z

/-- The integer sum of a set of primitive weights. -/
noncomputable def primitiveZSum (S : NS) : ℤ := ∑ p ∈ S.primitives, (p : ℤ)

/-- The ordinary natural sum of primitive weights. -/
noncomputable def primitiveSum (S : NS) : ℕ := ∑ p ∈ S.primitives, p

/-- Faces of the squarefree-divisor complex in complementary coordinates. -/
def divisorGood (S : NS) (f : ℤ) (G : Finset ℕ) : Prop :=
  shiftMem S (f + ∑ p ∈ G, (p : ℤ))

/-- Faces in the paper's original coordinates `s - Σ_F P ∈ S`. -/
def divisorFace (S : NS) (s : ℕ) (F : Finset ℕ) : Prop :=
  shiftMem S ((s : ℤ) - ∑ p ∈ F, (p : ℤ))

/-- A finite sum of primitive elements belongs to the semigroup. -/
lemma sum_mem_of_subset_primitives (S : NS) {G : Finset ℕ}
    (hG : G ⊆ S.primitives) : (∑ p ∈ G, p) ∈ S := by
  classical
  induction G using Finset.induction with
  | empty =>
      change (0 : ℕ) ∈ S.carrier
      exact S.zero_mem
  | @insert a G ha ih =>
      rw [Finset.sum_insert ha]
      apply S.add_mem
      · exact ((S.mem_primitives).1 (hG (Finset.mem_insert_self a G))).1
      · apply ih
        intro p hp
        exact hG (Finset.mem_insert_of_mem hp)

/-- The sum of a nonempty set of primitives is positive. -/
lemma sum_pos_of_subset_primitives (S : NS) {G : Finset ℕ}
    (hG : G ⊆ S.primitives) (hne : G.Nonempty) : 0 < ∑ p ∈ G, p := by
  apply Finset.sum_pos _ hne
  intro p hp
  exact ((S.mem_primitives).1 (hG hp)).2.1

/-- Adding a set of primitive weights preserves shifted semigroup membership. -/
lemma divisorGood_of_shiftMem (S : NS) {f : ℤ} (hf : shiftMem S f)
    {G : Finset ℕ} (hG : G ⊆ S.primitives) : divisorGood S f G := by
  rcases hf with ⟨t, ht, rfl⟩
  refine ⟨t + ∑ p ∈ G, p, S.add_mem ht (sum_mem_of_subset_primitives S hG), ?_⟩
  push_cast
  ring

/-- A nonempty primitive sum preserves a pseudo-Frobenius shift. -/
lemma divisorGood_of_shiftPF (S : NS) {f : ℤ} (hf : shiftPF S f)
    {G : Finset ℕ} (hG : G ⊆ S.primitives) (hne : G.Nonempty) :
    divisorGood S f G := by
  rcases hf with ⟨f, hf, rfl⟩
  have hsum := sum_mem_of_subset_primitives S hG
  have hpos := sum_pos_of_subset_primitives S hG hne
  have hmem := ((mem_PF (S := S)).1 hf).2 (∑ p ∈ G, p) hsum hpos
  refine ⟨f + ∑ p ∈ G, p, hmem, ?_⟩
  push_cast
  ring

/-- The empty complement is not good for a pseudo-Frobenius shift. -/
lemma not_divisorGood_empty_of_shiftPF (S : NS) {f : ℤ} (hf : shiftPF S f) :
    ¬ divisorGood S f ∅ := by
  rcases hf with ⟨f, hf, rfl⟩
  rintro ⟨t, ht, heq⟩
  have hgap := ((mem_PF (S := S)).1 hf).1
  have htf : t = f := by
    simpa only [Finset.sum_empty, add_zero, Int.natCast_inj] using heq
  exact hgap (htf ▸ ht)

/-- Original faces are complementary good sets after putting `f = s - Σ P`. -/
lemma divisorFace_iff_divisorGood (S : NS) {s : ℕ} {F : Finset ℕ}
    (hF : F ⊆ S.primitives) :
    divisorFace S s F ↔
      divisorGood S ((s : ℤ) - primitiveZSum S) (S.primitives \ F) := by
  have hsum := Finset.sum_sdiff (f := fun p : ℕ => (p : ℤ)) hF
  have hz : (s : ℤ) - ∑ p ∈ F, (p : ℤ) =
      ((s : ℤ) - primitiveZSum S) + ∑ p ∈ S.primitives \ F, (p : ℤ) := by
    unfold primitiveZSum
    linarith
  unfold divisorFace divisorGood
  rw [hz]

/-- There is a primitive generator different from the multiplicity. -/
lemma exists_nonmultiplicity_primitive (S : NS) :
    ∃ p : ℕ, p ∈ S.primitives.erase S.mult := by
  have he := Paper31.two_le_embeddingDim S
  have hcard : 0 < (S.primitives.erase S.mult).card := by
    rw [Finset.card_erase_of_mem (mult_mem_primitives S)]
    unfold NS.embeddingDim at he
    omega
  exact Finset.card_pos.mp hcard

/-- Subtracting the multiplicity from another primitive leaves a nonmember;
otherwise the original primitive would decompose. -/
lemma primitive_sub_mult_not_mem (S : NS) {p : ℕ}
    (hp : p ∈ S.primitives.erase S.mult) : p - S.mult ∉ S := by
  have hp' := Finset.mem_erase.mp hp
  have hprim := (S.mem_primitives).1 hp'.2
  have hle := primitive_ge_mult S hp'.2
  have hlt : S.mult < p := by omega
  intro hmem
  exact hprim.2.2 S.mult (p - S.mult) S.mult_mem hmem S.mult_pos (by omega) (by omega)

/-- A list of primitive elements has its sum in the semigroup. -/
lemma list_sum_mem_of_primitives (S : NS) {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ S.primitives) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a l ih =>
      rw [List.sum_cons]
      apply S.add_mem ((S.mem_primitives).1 (hl a (by simp))).1
      apply ih
      intro p hp
      exact hl p (by simp [hp])

/-- If a positive semigroup translation of `f` fails, then some primitive
translation already fails: take the first summand of a primitive factorization. -/
lemma exists_primitive_translate_not_mem (S : NS) {f s : ℕ}
    (hs : s ∈ S) (hspos : 0 < s) (hf : f + s ∉ S) :
    ∃ p ∈ S.primitives, f + p ∉ S := by
  rcases Section5.exists_list_primitives S hs with ⟨l, hprim, hsum⟩
  cases l with
  | nil => simp at hsum; omega
  | cons a l =>
      have ha : a ∈ S.primitives := (S.mem_primitives).2 (hprim a (by simp))
      refine ⟨a, ha, ?_⟩
      intro hfa
      have hrest : l.sum ∈ S := by
        apply list_sum_mem_of_primitives S
        intro p hp
        exact (S.mem_primitives).2 (hprim p (by simp [hp]))
      apply hf
      rw [← hsum, List.sum_cons]
      have hadd := S.add_mem hfa hrest
      change f + (a + l.sum) ∈ S.carrier
      simpa only [Nat.add_assoc] using hadd

/-- Outside the semigroup and outside `PF`, some singleton primitive face is
missing.  This includes negative shifts; the special case `f = -m` uses any
nonmultiplicity primitive. -/
lemma exists_bad_singleton_of_not_mem_not_PF (S : NS) {f : ℤ}
    (hfS : ¬ shiftMem S f) (hfPF : ¬ shiftPF S f) :
    ∃ p ∈ S.primitives, ¬ divisorGood S f {p} := by
  by_cases hneg : f < 0
  · by_cases hfm : shiftMem S (f + (S.mult : ℤ))
    · -- Nonnegativity below `m` forces `f + m = 0`.
      rcases hfm with ⟨t, ht, heq⟩
      have htlt : t < S.mult := by
        by_contra hnot
        have hle : S.mult ≤ t := by omega
        have htpos : 0 < t := by omega
        have := S.mult_le ht htpos
        omega
      have ht0 : t = 0 := S.eq_zero_of_mem_lt_mult ht htlt
      have hfval : f = -(S.mult : ℤ) := by
        rw [ht0] at heq
        norm_num at heq
        omega
      obtain ⟨p, hp⟩ := exists_nonmultiplicity_primitive S
      refine ⟨p, (Finset.mem_erase.mp hp).2, ?_⟩
      intro hgood
      rcases hgood with ⟨u, hu, hueq⟩
      simp only [Finset.sum_singleton] at hueq
      apply primitive_sub_mult_not_mem S hp
      have huval : u = p - S.mult := by
        have hueq' : (u : ℤ) = ((p - S.mult : ℕ) : ℤ) := by
          rw [Nat.cast_sub (primitive_ge_mult S (Finset.mem_erase.mp hp).2)]
          rw [hfval] at hueq
          simpa [sub_eq_add_neg, add_comm] using hueq
        exact_mod_cast hueq'
      rwa [← huval]
    · refine ⟨S.mult, mult_mem_primitives S, ?_⟩
      simpa [divisorGood] using hfm
  · -- Write the nonnegative shift as a natural number.
    have hnonneg : 0 ≤ f := le_of_not_gt hneg
    let f₀ := f.toNat
    have hf₀ : (f₀ : ℤ) = f := Int.toNat_of_nonneg hnonneg
    have hf₀S : f₀ ∉ S := by
      intro hmem
      exact hfS ⟨f₀, hmem, hf₀⟩
    have hf₀PF : f₀ ∉ PF S := by
      intro hmem
      exact hfPF ⟨f₀, hmem, hf₀⟩
    have hnotall : ¬ ∀ s : ℕ, s ∈ S → 0 < s → f₀ + s ∈ S := by
      intro hall
      exact hf₀PF ((mem_PF (S := S)).mpr ⟨hf₀S, hall⟩)
    push_neg at hnotall
    rcases hnotall with ⟨s, hs, hspos, hbad⟩
    obtain ⟨p, hp, hpbad⟩ := exists_primitive_translate_not_mem S hs hspos hbad
    refine ⟨p, hp, ?_⟩
    rintro ⟨u, hu, hueq⟩
    simp only [Finset.sum_singleton] at hueq
    apply hpbad
    have huval : u = f₀ + p := by
      have hueq' : (u : ℤ) = ((f₀ + p : ℕ) : ℤ) := by
        push_cast
        rw [hf₀]
        exact hueq
      exact_mod_cast hueq'
    rwa [← huval]

/-- The standard top-homology computations needed for the squarefree-divisor
complex: boundary of a simplex, full simplex, and a missing singleton face.
`H S f` denotes reduced homology in degree `e-2` over `ℚ`, represented only
by its rank.  Crucially, these premises refer to face shapes, not to PF or to
the desired Betti formula. -/
def SquarefreeTopHomologyFacts (H : NS → ℤ → ℕ) : Prop := ∀ S : NS,
  (∀ f : ℤ, (∀ G ⊆ S.primitives, divisorGood S f G ↔ G.Nonempty) → H S f = 1) ∧
  (∀ f : ℤ, (∀ G ⊆ S.primitives, divisorGood S f G) → H S f = 0) ∧
  (∀ f : ℤ, (∃ p ∈ S.primitives, ¬ divisorGood S f {p}) → H S f = 0)

/-- Identification of the top graded Betti number with the squarefree-divisor
homology rank. -/
def SquarefreeDivisorBettiModel (S : NS) (β : ℕ → ℕ → ℕ) (H : NS → ℤ → ℕ) : Prop :=
  ∀ s : ℕ, β (S.embeddingDim - 1) s = H S ((s : ℤ) - primitiveZSum S)

/-- The first formula in Paper 17, `prop:topbetti`, conditional on the
standard squarefree-divisor homology model and its three classical computations. -/
theorem prop_topbetti_formula (S : NS) (β : ℕ → ℕ → ℕ) (H : NS → ℤ → ℕ)
    (hmodel : SquarefreeDivisorBettiModel S β H)
    (hfacts : SquarefreeTopHomologyFacts H) (s : ℕ) :
    β (S.embeddingDim - 1) s =
      if shiftPF S ((s : ℤ) - primitiveZSum S) then 1 else 0 := by
  rw [hmodel]
  by_cases hpf : shiftPF S ((s : ℤ) - primitiveZSum S)
  · rw [if_pos hpf]
    apply (hfacts S).1
    intro G hG
    constructor
    · intro hgood
      by_contra hne
      have hempty : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst G
      exact not_divisorGood_empty_of_shiftPF S hpf hgood
    · intro hne
      exact divisorGood_of_shiftPF S hpf hG hne
  · rw [if_neg hpf]
    by_cases hmem : shiftMem S ((s : ℤ) - primitiveZSum S)
    · apply (hfacts S).2.1
      intro G hG
      exact divisorGood_of_shiftMem S hmem hG
    · exact (hfacts S).2.2 _ (exists_bad_singleton_of_not_mem_not_PF S hmem hpf)

/-- The Frobenius number is pseudo-Frobenius. -/
lemma frob_mem_PF (S : NS) : S.frob ∈ PF S := by
  apply (mem_PF (S := S)).mpr
  refine ⟨S.frob_not_mem, ?_⟩
  intro s hs hspos
  by_contra hnot
  have hle := S.le_frob hnot
  omega

/-- A finite regularity candidate: `β_{i,r+i} ≠ 0`. -/
def IsRegularityCandidate (β : ℕ → ℕ → ℕ) (e r : ℕ) : Prop :=
  ∃ i : ℕ, i < e ∧ ∃ s : ℕ, β i s ≠ 0 ∧ r + i = s

/-- Castelnuovo–Mumford regularity computed over candidates below `N`. -/
noncomputable def regularityUpTo (β : ℕ → ℕ → ℕ) (e N : ℕ) : ℕ :=
  Nat.findGreatest (fun r => IsRegularityCandidate β e r) N

/-- The skeleton-vanishing input used in the regularity proof. -/
def RegularityVanishingBound (S : NS) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ i s : ℕ, i < S.embeddingDim →
    primitiveSum S + S.conductor - S.embeddingDim + i < s → β i s = 0

/-- The regularity formula in Paper 17, `prop:topbetti`, using the proved top
formula and an explicit high-degree vanishing premise. -/
theorem prop_topbetti_regularity (S : NS) (β : ℕ → ℕ → ℕ) (H : NS → ℤ → ℕ)
    (hmodel : SquarefreeDivisorBettiModel S β H)
    (hfacts : SquarefreeTopHomologyFacts H)
    (hvanish : RegularityVanishingBound S β) {N : ℕ}
    (hN : primitiveSum S + S.conductor - S.embeddingDim ≤ N) :
    regularityUpTo β S.embeddingDim N = primitiveSum S + S.conductor - S.embeddingDim := by
  have he : 0 < S.embeddingDim := by
    have := Paper31.two_le_embeddingDim S
    omega
  -- The total primitive weight is at least the embedding dimension.
  have heP : S.embeddingDim ≤ primitiveSum S := by
    have hsum : (∑ p ∈ S.primitives, 1) ≤ ∑ p ∈ S.primitives, p := by
      apply Finset.sum_le_sum
      intro p hp
      exact ((S.mem_primitives).1 hp).2.1
    simpa [NS.embeddingDim, primitiveSum] using hsum
  -- At the top shift `ΣP + F`, the PF formula gives a nonzero Betti number.
  have hPF : shiftPF S
      (((primitiveSum S + S.conductor - 1 : ℕ) : ℤ) - primitiveZSum S) := by
    refine ⟨S.frob, frob_mem_PF S, ?_⟩
    have hc : S.conductor = S.frob + 1 := rfl
    have hz : primitiveZSum S = (primitiveSum S : ℤ) := by
      simp [primitiveZSum, primitiveSum]
    rw [hz, Nat.cast_sub (by omega : 1 ≤ primitiveSum S + S.conductor)]
    push_cast
    omega
  have htop := prop_topbetti_formula S β H hmodel hfacts
    (primitiveSum S + S.conductor - 1)
  rw [if_pos hPF] at htop
  -- Apply the greatest-candidate characterization.
  unfold regularityUpTo
  apply (Nat.findGreatest_eq_iff).mpr
  refine ⟨hN, ?_, ?_⟩
  · intro hzero
    refine ⟨S.embeddingDim - 1, by omega,
      primitiveSum S + S.conductor - 1, by omega, ?_⟩
    omega
  · intro r hr hrN
    rintro ⟨i, hi, s, hβ, rfl⟩
    have hzero := hvanish i (r + i) hi (by omega)
    exact hβ hzero

/-- Combined form of Paper 17, `prop:topbetti`: the top Betti formula and
the regularity formula.  The first two premises encode the squarefree-divisor
construction; the third is the paper's high-degree skeleton-vanishing bound. -/
theorem prop_topbetti (S : NS) (β : ℕ → ℕ → ℕ) (H : NS → ℤ → ℕ)
    (hmodel : SquarefreeDivisorBettiModel S β H)
    (hfacts : SquarefreeTopHomologyFacts H)
    (hvanish : RegularityVanishingBound S β) {N : ℕ}
    (hN : primitiveSum S + S.conductor - S.embeddingDim ≤ N) (s : ℕ) :
    (β (S.embeddingDim - 1) s =
      if shiftPF S ((s : ℤ) - primitiveZSum S) then 1 else 0) ∧
    regularityUpTo β S.embeddingDim N = primitiveSum S + S.conductor - S.embeddingDim := by
  exact ⟨prop_topbetti_formula S β H hmodel hfacts s,
    prop_topbetti_regularity S β H hmodel hfacts hvanish hN⟩

/-! ## Finite-dimensional form of the stabilized monomial model -/

/-- The free vector space on the explicit degree-`d` monomial basis.  This is
a dimension model only; the tangent-cone multiplicative structure is treated
in the separate tangent-cone direction. -/
noncomputable abbrev tangentFiberModel (K : Type*) [Field K] (S : NS) (d : ℕ) : Type _ :=
  ↥(tangentOrderFinset S d) →₀ K

/-- The dimension of the free monomial model is the basis cardinality. -/
lemma tangentFiberModel_finrank (K : Type*) [Field K] (S : NS) (d : ℕ) :
    Module.finrank K (tangentFiberModel K S d) = (tangentOrderFinset S d).card := by
  unfold tangentFiberModel
  rw [Module.finrank_eq_card_basis
    (Finsupp.basisSingleOne (R := K) (ι := ↥(tangentOrderFinset S d)))]
  simp

/-- `prop:stabilization` stated as eventual vector-space dimension `m`. -/
theorem prop_stabilization_finrank (K : Type*) [Field K] (S : NS) :
    (∀ w ∈ S.apery, ∀ k : ℕ, w ≤ k →
      tangentDeficit S w k = tangentDeficit S w w) ∧
    (∀ d : ℕ, tangentStabilizationBound S ≤ d →
      Module.finrank K (tangentFiberModel K S d) = S.mult) := by
  refine ⟨(prop_stabilization S).1, ?_⟩
  intro d hd
  rw [tangentFiberModel_finrank, (prop_stabilization S).2 d hd]

end

end Paper17Hilbert
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper17Hilbert.thm_hilbert
#print axioms NumericalSemigroup.Paper17Hilbert.thm_genusformula
#print axioms NumericalSemigroup.Paper17Hilbert.prop_topbetti
#print axioms NumericalSemigroup.Paper17Hilbert.prop_stabilization
#print axioms NumericalSemigroup.Paper17Hilbert.prop_stabilization_finrank
#print axioms NumericalSemigroup.Paper17Hilbert.prop_toptype

#check NumericalSemigroup.Paper17Hilbert.thm_hilbert
#check NumericalSemigroup.Paper17Hilbert.thm_genusformula
#check NumericalSemigroup.Paper17Hilbert.prop_topbetti
#check NumericalSemigroup.Paper17Hilbert.prop_stabilization
#check NumericalSemigroup.Paper17Hilbert.prop_stabilization_finrank
#check NumericalSemigroup.Paper17Hilbert.prop_toptype
