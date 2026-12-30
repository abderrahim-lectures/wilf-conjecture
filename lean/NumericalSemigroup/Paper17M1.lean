import NumericalSemigroup.Paper16Marashdeh
import NumericalSemigroup.Section5
import NumericalSemigroup.Paper28Section2
import NumericalSemigroup.AperyCertificate

/-!
# Paper 17, direction D1: orders, Apéry maxima, and exact identities

All declarations in this independent module have the prefix `m1` (or live in
`Paper17M1`). The factorization order uses all primitive elements, unlike the
left-part order `Paper28.ordLT`.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace Paper17M1

open Section5

noncomputable section

attribute [local instance] Classical.propDecidable

/-- `m1HasFactorization S s k` says that `s` is a sum of exactly `k`
primitive elements of `S`; repetition and order of the summands are allowed. -/
def m1HasFactorization (S : NS) (s k : ℕ) : Prop :=
  s ∈ sumExact S.primitives k

/-- Every primitive element is at least the multiplicity. -/
lemma m1_primitive_ge_mult {S : NS} {a : ℕ} (ha : a ∈ S.primitives) :
    S.mult ≤ a := by
  -- Unpack primitivity and apply minimality of the multiplicity.
  exact S.mult_le ((S.mem_primitives).1 ha).1 ((S.mem_primitives).1 ha).2.1

/-- Every exact primitive factorization of length `k` has sum at least `k*m`. -/
lemma m1_factorization_ge {S : NS} {s k : ℕ} (h : m1HasFactorization S s k) :
    k * S.mult ≤ s := by
  -- Apply the general exact-sum lower bound to the primitive generators.
  exact sumExact_ge (fun _ ha => m1_primitive_ge_mult ha) h

/-- Every exact primitive factorization lies in the semigroup. -/
lemma m1_mem_of_factorization {S : NS} {s k : ℕ} (h : m1HasFactorization S s k) :
    s ∈ S := by
  -- Each primitive belongs to `S`, and `S` is closed under addition.
  exact sumExact_subset_of_subset
    (fun _ ha => ((S.mem_primitives).1 ha).1) h

/-- `m1Ord S s` is the greatest length of a primitive factorization of `s`.
The finite search bound `s/m` is valid because every summand is at least `m`.
For an element outside `S`, the value is the conventional default `0`. -/
noncomputable def m1Ord (S : NS) (s : ℕ) : ℕ :=
  Nat.findGreatest (m1HasFactorization S s) (s / S.mult)

/-- A factorization of any length bounded by `s/m` gives a lower bound on `m1Ord`. -/
lemma m1_le_ord_of_factorization {S : NS} {s k : ℕ}
    (h : m1HasFactorization S s k) : k ≤ m1Ord S s := by
  -- Bound the proposed length by the finite search interval.
  have hk : k ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2
      (by simpa [Nat.mul_comm] using m1_factorization_ge h)
  -- `findGreatest` dominates every feasible length in that interval.
  exact Nat.le_findGreatest hk h

/-- The defining upper bound for the factorization order. -/
lemma m1Ord_le (S : NS) (s : ℕ) : m1Ord S s ≤ s / S.mult := by
  -- This is the generic upper bound of `Nat.findGreatest`.
  exact Nat.findGreatest_le _

/-- For an element of `S`, the maximum is attained by an actual factorization. -/
lemma m1Ord_spec {S : NS} {s : ℕ} (hs : s ∈ S) :
    m1HasFactorization S s (m1Ord S s) := by
  -- Choose a primitive factorization supplied by the existing Section 5 API.
  obtain ⟨l, hl, hsum⟩ := exists_list_primitives S hs
  -- Convert its primitive proof to membership in the primitive finset.
  have hlP : ∀ a ∈ l, a ∈ S.primitives :=
    fun a ha => (S.mem_primitives).2 (hl a ha)
  -- Regard the list as an exact factorization of length `l.length`.
  have hfac : m1HasFactorization S s l.length := by
    rw [← hsum]
    exact list_sum_mem_sumExact hlP
  -- Its length is a feasible point in the finite search interval.
  have hlen : l.length ≤ s / S.mult :=
    (Nat.le_div_iff_mul_le S.mult_pos).2
      (by simpa [Nat.mul_comm] using m1_factorization_ge hfac)
  -- Maximality at a feasible point implies realization at the maximum.
  exact Nat.findGreatest_spec hlen hfac

/-- The order of every semigroup element satisfies `ord(s)*m ≤ s`. -/
lemma m1Ord_mul_mult_le {S : NS} {s : ℕ} (hs : s ∈ S) :
    m1Ord S s * S.mult ≤ s := by
  -- Apply the exact-sum lower bound to a maximizing factorization.
  exact m1_factorization_ge (m1Ord_spec hs)

/-- An exact factorization of length at least two is never primitive. -/
lemma m1_not_primitive_of_factorization {S : NS} {s k : ℕ}
    (hk : 2 ≤ k) (h : m1HasFactorization S s k) : ¬ S.IsPrimitive s := by
  -- Split off the last factor from the exact factorization.
  intro hs
  unfold m1HasFactorization at h
  rw [show k = (k - 1) + 1 by omega, mem_sumExact_succ] at h
  obtain ⟨y, hy, a, ha, hsum⟩ := h
  -- The remaining sum belongs to `S`.
  have hyS : y ∈ S := m1_mem_of_factorization hy
  -- The remaining sum is positive because it has positive length.
  have hyge : (k - 1) * S.mult ≤ y := m1_factorization_ge hy
  have hypos : 0 < y := by
    have hm := S.mult_pos
    have hprod : 0 < (k - 1) * S.mult := Nat.mul_pos (by omega) hm
    omega
  -- This contradicts primitivity of `s = y + a`.
  exact hs.2.2 y a hyS ((S.mem_primitives).1 ha).1 hypos
    ((S.mem_primitives).1 ha).2.1 hsum.symm

/-- A primitive element has factorization order exactly one. -/
lemma m1Ord_of_primitive {S : NS} {s : ℕ} (hs : s ∈ S.primitives) :
    m1Ord S s = 1 := by
  -- The singleton factorization gives the lower bound.
  have hone : m1HasFactorization S s 1 := mem_sumExact_one.mpr hs
  have hlo : 1 ≤ m1Ord S s := m1_le_ord_of_factorization hone
  -- A value at least two would contradict primitivity.
  have hhi : m1Ord S s < 2 := by
    by_contra hnot
    exact m1_not_primitive_of_factorization (by omega)
      (m1Ord_spec ((S.mem_primitives).1 hs).1) ((S.mem_primitives).1 hs)
  omega

/-- Among semigroup elements, order one characterizes primitivity. -/
lemma m1Ord_eq_one_iff {S : NS} {s : ℕ} (hs : s ∈ S) :
    m1Ord S s = 1 ↔ s ∈ S.primitives := by
  constructor
  · -- A maximizing factorization of length one is just a primitive element.
    intro hord
    have hfac := m1Ord_spec hs
    unfold m1HasFactorization at hfac
    rw [hord, mem_sumExact_one] at hfac
    exact hfac
  · -- The forward computation was proved above.
    exact m1Ord_of_primitive

/-- The empty factorization is the unique maximal factorization of zero. -/
lemma m1Ord_zero (S : NS) : m1Ord S 0 = 0 := by
  -- A maximizing factorization would have nonnegative length times `m` at most zero.
  have hge := m1Ord_mul_mult_le (S := S) (s := 0) S.zero_mem
  have hm := S.mult_pos
  -- Positivity of `m` forces the length to vanish.
  have hzero : m1Ord S 0 * S.mult = 0 := Nat.eq_zero_of_le_zero hge
  exact (Nat.mul_eq_zero.mp hzero).resolve_right (Nat.ne_of_gt hm)

/-- Outside the semigroup there are no primitive factorizations, so the order is zero. -/
lemma m1Ord_of_not_mem {S : NS} {s : ℕ} (hs : s ∉ S) : m1Ord S s = 0 := by
  -- Rule out every positive feasible length in the search interval.
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro k hk _ hfac
  -- Such a factorization would prove `s ∈ S`.
  exact hs (m1_mem_of_factorization hfac)

/-- Factorization order is superadditive on semigroup elements. -/
lemma m1Ord_add_le {S : NS} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    m1Ord S a + m1Ord S b ≤ m1Ord S (a + b) := by
  -- Concatenate maximizing exact factorizations of the two summands.
  have hfac : m1HasFactorization S (a + b) (m1Ord S a + m1Ord S b) :=
    sumExact_add_mem (m1Ord_spec ha) (m1Ord_spec hb)
  -- Maximality of the order of the sum finishes the proof.
  exact m1_le_ord_of_factorization hfac

/-- Adding the multiplicity increases the available factorization length by at least one. -/
lemma m1Ord_add_mult {S : NS} {s : ℕ} (hs : s ∈ S) :
    m1Ord S s + 1 ≤ m1Ord S (s + S.mult) := by
  -- The multiplicity is primitive, so it supplies a one-block factorization.
  have hmP : S.mult ∈ S.primitives := (S.mem_primitives).2 S.isPrimitive_mult
  have hm1 : m1Ord S S.mult = 1 := m1Ord_of_primitive hmP
  -- Apply superadditivity and rewrite the order of the multiplicity.
  have hadd := m1Ord_add_le hs S.mult_mem
  rw [hm1] at hadd
  exact hadd

/-- The canonical Apéry table, extended by zero outside the residue range. -/
noncomputable def m1AperyTable (S : NS) (r : ℕ) : ℕ :=
  if hr : r < S.mult then S.aperyRep ⟨r, hr⟩ else 0

/-- On an actual residue, the table is the canonical Apéry representative. -/
lemma m1AperyTable_of_lt (S : NS) {r : ℕ} (hr : r < S.mult) :
    m1AperyTable S r = S.aperyRep ⟨r, hr⟩ := by
  -- Reduce the dependent if using the residue bound.
  simp only [m1AperyTable, dif_pos hr]

/-- The canonical table satisfies the generic Apéry-table certificate interface. -/
lemma m1IsAperyTable (S : NS) : AperyCertificate.IsAperyTable S (m1AperyTable S) := by
  -- Prove the three table conditions separately on each actual residue.
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [m1AperyTable_of_lt S hr]
    exact (S.aperyRep_spec ⟨r, hr⟩).1
  · intro r hr
    rw [m1AperyTable_of_lt S hr]
    exact S.aperyRep_mod ⟨r, hr⟩
  · intro r hr
    rw [m1AperyTable_of_lt S hr]
    exact (S.aperyRep_apery ⟨r, hr⟩).2

/-- The exponent `x_r` in `w_r = r + m*x_r` for the canonical table. -/
noncomputable def m1AperyExponent (S : NS) (r : ℕ) : ℕ :=
  m1AperyTable S r / S.mult

/-- The residue-zero Apéry representative is zero. -/
lemma m1AperyTable_zero (S : NS) : m1AperyTable S 0 = 0 := by
  -- Rewrite the table as the canonical representative in residue zero.
  rw [m1AperyTable_of_lt S S.mult_pos]
  -- Minimality below the semigroup element zero forces equality with zero.
  apply Nat.eq_zero_of_le_zero
  apply S.aperyRep_le (r := ⟨0, S.mult_pos⟩) S.zero_mem
  simp

/-- Consequently the residue-zero exponent is zero. -/
lemma m1AperyExponent_zero (S : NS) : m1AperyExponent S 0 = 0 := by
  -- Expand the exponent and use the zero table entry.
  simp [m1AperyExponent, m1AperyTable_zero]

/-- The first genus identity: gaps are counted residue by residue by Apéry exponents. -/
theorem m1_genus_eq_sum_aperyExponents (S : NS) :
    S.genus = ∑ r ∈ Finset.range S.mult, m1AperyExponent S r := by
  classical
  -- The right side is the cardinality of pairs `(r,k)` with `k < x_r`.
  let G := (Finset.range S.mult).sigma
    (fun r => Finset.range (m1AperyTable S r / S.mult))
  -- Map a gap `n` to its residue and its multiple of `m`.
  have hbij : S.gapsFinset.card = G.card := by
    apply Finset.card_bij (fun n _ => (⟨n % S.mult, n / S.mult⟩ : Σ _ : ℕ, ℕ))
    · intro n hn
      -- A gap is strictly below the minimal semigroup element in its residue.
      have hnS : n ∉ S := (S.mem_gapsFinset).1 hn
      have hr : n % S.mult < S.mult := Nat.mod_lt n S.mult_pos
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr ?_⟩
      change n / S.mult < m1AperyTable S (n % S.mult) / S.mult
      -- If the quotient were not smaller, division with remainder would give `w_r ≤ n`.
      by_contra hnot
      have hlequot : m1AperyTable S (n % S.mult) / S.mult ≤ n / S.mult := by
        omega
      have hmod := (m1IsAperyTable S).mod hr
      have hdivw := Nat.div_add_mod (m1AperyTable S (n % S.mult)) S.mult
      have hdivn := Nat.div_add_mod n S.mult
      have hmul := Nat.mul_le_mul_left S.mult hlequot
      have hle : m1AperyTable S (n % S.mult) ≤ n := by omega
      -- The Apéry-table membership criterion then contradicts that `n` is a gap.
      exact hnS ((AperyCertificate.mem_iff_table (m1IsAperyTable S) n).2 hle)
    · intro a ha b hb hab
      -- Equality of residue-quotient pairs implies equality by division with remainder.
      have hmod : a % S.mult = b % S.mult := congrArg Sigma.fst hab
      have hdiv : a / S.mult = b / S.mult :=
        congrArg (fun p : Σ _ : ℕ, ℕ => p.2) hab
      have hdiva := Nat.div_add_mod a S.mult
      have hdivb := Nat.div_add_mod b S.mult
      have hmul : S.mult * (a / S.mult) = S.mult * (b / S.mult) :=
        congrArg (fun k => S.mult * k) hdiv
      omega
    · rintro ⟨r, k⟩ hp
      -- Conversely, start with `k < x_r` and form `r + m*k`.
      have hr : r < S.mult := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have hk : k < m1AperyTable S r / S.mult :=
        Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
      refine ⟨r + S.mult * k, ?_, ?_⟩
      · -- This number is a gap, since it is strictly below the Apéry representative.
        apply (S.mem_gapsFinset).2
        intro hnS
        have hmodn : (r + S.mult * k) % S.mult = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hle := (AperyCertificate.mem_iff_table (m1IsAperyTable S)
          (r + S.mult * k)).1 hnS
        rw [hmodn] at hle
        have hmodw := (m1IsAperyTable S).mod hr
        have hdivw := Nat.div_add_mod (m1AperyTable S r) S.mult
        have hmul : S.mult * k < S.mult * (m1AperyTable S r / S.mult) :=
          (Nat.mul_lt_mul_left S.mult_pos).2 hk
        omega
      · -- Division with remainder shows that the forward map recovers `(r,k)`.
        have hmodn : (r + S.mult * k) % S.mult = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hdivn : (r + S.mult * k) / S.mult = k := by
          rw [Nat.add_mul_div_left r k S.mult_pos, Nat.div_eq_of_lt hr, Nat.zero_add]
        rw [hmodn, hdivn]
  -- The sigma-fiber cardinalities are exactly the exponent ranges.
  change S.gapsFinset.card = _
  rw [hbij]
  simp [G, m1AperyExponent, Finset.card_sigma]

/-- The residue-zero term can be removed from the genus sum. -/
theorem m1_genus_eq_sum_nonzero_aperyExponents (S : NS) :
    S.genus = ∑ r ∈ (Finset.range S.mult).erase 0, m1AperyExponent S r := by
  -- Split off the zero residue from the preceding sum.
  have hzero : 0 ∈ Finset.range S.mult := Finset.mem_range.mpr S.mult_pos
  have hsum := Finset.sum_erase_add (s := Finset.range S.mult)
    (f := m1AperyExponent S) hzero
  rw [m1AperyExponent_zero] at hsum
  -- The deleted term is zero, so the two sums coincide.
  rw [m1_genus_eq_sum_aperyExponents]
  omega

/-- Every table entry decomposes as residue plus `m` times its Apéry exponent. -/
lemma m1AperyTable_eq_residue_add (S : NS) {r : ℕ} (hr : r < S.mult) :
    m1AperyTable S r = r + S.mult * m1AperyExponent S r := by
  -- Use division with remainder and the table's residue certificate.
  have hdiv := Nat.div_add_mod (m1AperyTable S r) S.mult
  have hmod := (m1IsAperyTable S).mod hr
  unfold m1AperyExponent
  omega

/-- **Paper 17, `lem:genus`**, including the sum-of-Apéry-elements formula. -/
theorem m1_lem_genus (S : NS) :
    S.genus = ∑ r ∈ (Finset.range S.mult).erase 0, m1AperyExponent S r ∧
    S.mult * S.genus = (∑ w ∈ S.apery, w) - S.mult * (S.mult - 1) / 2 := by
  refine ⟨m1_genus_eq_sum_nonzero_aperyExponents S, ?_⟩
  -- Reindex the Apéry sum by residues using the canonical table.
  have hapery := AperyCertificate.sum_apery_eq_sum_range (m1IsAperyTable S)
    (fun w => w)
  -- Expand each table entry into its residue and exponent contributions.
  have hsum : (∑ w ∈ S.apery, w) =
      S.mult * (S.mult - 1) / 2 + S.mult * S.genus := by
    rw [hapery]
    calc
      (∑ r ∈ Finset.range S.mult, m1AperyTable S r) =
          ∑ r ∈ Finset.range S.mult, (r + S.mult * m1AperyExponent S r) := by
            apply Finset.sum_congr rfl
            intro r hr
            exact m1AperyTable_eq_residue_add S (Finset.mem_range.mp hr)
      _ = (∑ r ∈ Finset.range S.mult, r) +
          ∑ r ∈ Finset.range S.mult, S.mult * m1AperyExponent S r := by
            rw [Finset.sum_add_distrib]
      _ = S.mult * (S.mult - 1) / 2 + S.mult * S.genus := by
            rw [← Finset.mul_sum, ← m1_genus_eq_sum_aperyExponents,
              Finset.sum_range_id]
  -- Natural subtraction is valid because the triangular term is a summand on the right.
  omega

/-- **Paper 17, `prop:45`**, using the already-proved Project Paper 16 result. -/
theorem m1_prop_45 (S : NS) (hq : 2 ≤ S.q) :
    S.dq = ∑ i ∈ Finset.range (S.q + 1), S.alpha i ∧
    S.dq = S.mult - S.p S.q ∧
    S.L.card = ∑ i ∈ Finset.range S.q, (S.q - i) * S.alpha i := by
  -- Cite the existing theorem without adding any external hypothesis.
  exact Paper16.prop_45 S hq

/-- **Paper 17, `prop:22`**, using the already-proved Project Paper 16 result. -/
theorem m1_prop_22 (S : NS) :
    S.W = S.W0 + (S.p S.q : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) := by
  -- Cite the existing exact integer identity.
  exact Paper16.prop_22 S

/-- **Paper 17, `lem:pf`**: nonzero maximal Apéry elements are exactly
pseudo-Frobenius elements translated by the multiplicity. -/
theorem m1_lem_pf (S : NS) :
    (∀ x : ℕ, x ∈ S.maximalQ ↔ ∃ f ∈ Paper16.PF S, x = f + S.mult) ∧
    S.maximalQ = (Paper16.PF S).image (fun f => f + S.mult) ∧
    S.maximalQ.card = Paper16.type S := by
  -- All three assertions are already proved in `Paper16Maximal`.
  exact ⟨Paper16.maximalQ_iff_PF_add_mult S,
    Paper16.maximalQ_eq_image_PF S, Paper16.card_maximalQ_eq_type S⟩

/-- **Paper 17, `prop:profile`**, with all subtraction interpreted in `ℤ`. -/
theorem m1_prop_profile (S : NS) :
    S.W0 = (S.Pleft.card : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        (S.q : ℤ) * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) + (S.rho : ℤ) ∧
    S.W = (S.embeddingDim : ℤ) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        (S.q : ℤ) * ((S.mult : ℤ) - (S.embeddingDim : ℤ)) + (S.rho : ℤ) := by
  -- Write `d_q = m-p_q` after casting the exact natural identity.
  have hdq : (S.dq : ℤ) = (S.mult : ℤ) - (S.p S.q : ℤ) := by
    have h : (S.p S.q : ℤ) + (S.dq : ℤ) = (S.mult : ℤ) := by
      exact_mod_cast S.p_q_add_dq
    linarith
  -- Write `c = q*m-ρ` after casting the exact natural identity.
  have hc : (S.conductor : ℤ) = (S.q : ℤ) * (S.mult : ℤ) - (S.rho : ℤ) := by
    have h : (S.conductor : ℤ) + (S.rho : ℤ) =
        (S.q : ℤ) * (S.mult : ℤ) := by
      exact_mod_cast S.conductor_add_rho
    linarith
  -- Expand the embedding dimension as `n+p_q`.
  have he := S.embeddingDim_eq_Pleft_add_pq
  -- Both formulas now follow by commutative-ring simplification.
  unfold NS.W0 NS.W
  rw [hdq, hc, he, Nat.cast_add]
  constructor <;> ring

/-- **Paper 17, `prop:gap`**, with all subtraction interpreted in `ℤ`. -/
theorem m1_prop_gap (S : NS) :
    (S.L.card : ℤ) * S.W0 -
        ((S.L.card : ℤ) - (S.q : ℤ)) *
          ((S.Pleft.card : ℤ) * (S.L.card : ℤ) - (S.conductor : ℤ)) =
      (S.q : ℤ) * S.W := by
  -- This is the third existing completion identity, with its two sides exchanged.
  exact (Paper7.lem_rewriteW S).2.2.symm

/-- Every top-level Apéry element is maximal in the nonzero Apéry poset. -/
lemma m1_Xlevel_q_subset_maximalQ (S : NS) :
    S.Xlevel S.q ⊆ S.maximalQ := by
  intro x hx
  -- Extract Apéry membership and the conductor lower bound for the top interval.
  have hx' := (S.mem_Xlevel).1 hx
  have hxc : S.conductor ≤ x := (S.inLevel_q_iff).1 hx'.2 |>.1
  -- Show membership in `Q` first; positivity follows from `c > 0`.
  have hxpos : 0 < x := lt_of_lt_of_le S.conductor_pos hxc
  rw [NS.maximalQ]
  apply Finset.mem_filter.mpr
  refine ⟨(NS.mem_Q).2 ⟨hx'.1, Nat.ne_of_gt hxpos⟩, ?_⟩
  -- Rule out a strictly larger Apéry element in the semigroup order.
  rintro ⟨z, hzQ, hxz, hdiff⟩
  have hzap : z ∈ S.apery := ((NS.mem_Q).1 hzQ).1
  have hzmax : z ≤ S.frob + S.mult := S.apery_le_frob_add_mult hzap
  -- The positive difference is in `S`, hence is at least `m`.
  have hdpos : 0 < z - x := Nat.sub_pos_of_lt hxz
  have hdm : S.mult ≤ z - x := S.mult_le hdiff hdpos
  -- Then `z ≥ c+m`, contradicting the universal Apéry upper bound `z ≤ F+m`.
  have hc : S.conductor = S.frob + 1 := rfl
  omega

/-- The cardinality of the top Apéry level is `p_q+α_q` for `q ≥ 2`. -/
lemma m1_card_Xlevel_q (S : NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card = S.p S.q + S.alpha S.q := by
  -- Split the top level into its primitive and nonprimitive parts.
  have h := Paper28Section2.card_Xlevel_q_eq_p_add_XqMinusP S hq
  -- At index `q`, `α_q` is definitionally the nonprimitive cardinality.
  have ha : S.alpha S.q = S.XqMinusP.card := by
    unfold NS.alpha
    rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
  omega

/-- The top-level cardinality is the complement of the lower `α`-sum. -/
lemma m1_card_Xlevel_q_eq_mult_sub_sum (S : NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card = S.mult - ∑ i ∈ Finset.range S.q, S.alpha i := by
  -- Use `d_q = Σ_{i≤q} α_i` and `p_q+d_q=m`.
  have hsum := (Paper16.prop_45 S hq).1
  rw [Finset.sum_range_succ] at hsum
  have hp := S.p_q_add_dq
  have htop := m1_card_Xlevel_q S hq
  omega

/-- **Paper 17, `thm:typebound`**. -/
theorem m1_thm_typebound (S : NS) (hq : 2 ≤ S.q) :
    (S.Xlevel S.q).card ≤ Paper16.type S ∧
    (S.Xlevel S.q).card = S.p S.q + S.alpha S.q ∧
    (S.Xlevel S.q).card = S.mult - ∑ i ∈ Finset.range S.q, S.alpha i := by
  -- Compare cardinalities using the top-level inclusion into maximal Apéry elements.
  have hcard : (S.Xlevel S.q).card ≤ S.maximalQ.card :=
    Finset.card_le_card (m1_Xlevel_q_subset_maximalQ S)
  -- Identify the maximal-Apéry cardinality with the type.
  rw [Paper16.card_maximalQ_eq_type] at hcard
  exact ⟨hcard, m1_card_Xlevel_q S hq, m1_card_Xlevel_q_eq_mult_sub_sum S hq⟩

/-- **Paper 17, `cor:typeequality`**, in the equivalent finite-set form. -/
theorem m1_cor_typeequality (S : NS) (hq : 2 ≤ S.q) :
    Paper16.type S = (S.Xlevel S.q).card ↔ S.maximalQ = S.Xlevel S.q := by
  constructor
  · -- Inclusion plus equality of cardinalities gives equality of finite sets.
    intro hcard
    apply (Finset.eq_of_subset_of_card_le
      (m1_Xlevel_q_subset_maximalQ S) ?_).symm
    rw [Paper16.card_maximalQ_eq_type, hcard]
  · -- Rewrite the maximal-Apéry cardinality as the type.
    intro hset
    rw [← Paper16.card_maximalQ_eq_type, hset]

/-- **Paper 17, `cor:typeineq`**, stated without truncated natural subtraction. -/
theorem m1_cor_typeineq (S : NS) (hq : 2 ≤ S.q) :
    S.mult + S.alpha S.q ≤ S.dq + Paper16.type S ∧
    S.p S.q + S.alpha S.q ≤ Paper16.type S := by
  -- Start with `p_q+α_q=|X_q|≤t`.
  have htop := m1_card_Xlevel_q S hq
  have hbound := (m1_thm_typebound S hq).1
  -- Combine this with `p_q+d_q=m` to obtain both untruncated equivalents.
  have hp := S.p_q_add_dq
  omega

end

end Paper17M1
end NumericalSemigroup


namespace NumericalSemigroup
namespace Paper17M1

open Section5

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The integer binomial identity behind the Eliahou--Fromentin Wilf computation. -/
lemma m1_ef_binomial_identity (n : ℕ) :
    (n : ℤ) * ((Nat.choose n 2 : ℤ) + 3 * n + 1) -
      4 * (Nat.choose (n + 2) 3 : ℤ) = -(Nat.choose n 3 : ℤ) := by
  -- Induct on `n`, using Pascal's rule for every binomial coefficient.
  induction n with
  | zero => norm_num
  | succ n ih =>
    -- Normalize all successor binomial coefficients by Pascal's rule.
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one] at *
    push_cast at *
    -- Supply the auxiliary identity `2*C(n,2) = n*(n-1)`.
    have h2nat : Nat.choose n 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_succ_right_eq, Nat.choose_one_right]
    -- Rewrite it without natural subtraction so that exact casting is immediate.
    have h2nat' : Nat.choose n 2 * 2 + n = n * n := by
      rw [h2nat]
      cases n with
      | zero => simp
      | succ n => simp [Nat.succ_sub_one]; ring
    have h2 : (Nat.choose n 2 : ℤ) * 2 + (n : ℤ) = (n : ℤ) * (n : ℤ) := by
      exact_mod_cast h2nat'
    -- The successor identity is now the induction hypothesis plus `2*C(n,2)+n=n^2`.
    linear_combination ih - h2

/-- The exact level invariants derived from the combinatorial EF `B_3` hypotheses.
This is a `Prop`, so using it as an external recalled input is explicit. -/
def M1EFLevelCertificate (S : NS) (n : ℕ) : Prop :=
  S.q = 4 ∧ S.rho = 0 ∧ S.Pleft.card = n ∧
  S.L.card = Nat.choose n 2 + 3 * n + 1 ∧
  S.dq = Nat.choose (n + 2) 3

/-- The Wilf conclusion follows unconditionally from the EF level certificate. -/
theorem m1_W0_of_efLevelCertificate {S : NS} {n : ℕ}
    (h : M1EFLevelCertificate S n) :
    S.W0 = -(Nat.choose n 3 : ℤ) := by
  -- Destructure the five level-invariant equations.
  obtain ⟨hq, hrho, hn, hL, hdq⟩ := h
  -- Expand `W₀` and substitute every certified invariant.
  unfold NS.W0
  rw [hq, hrho, hn, hL, hdq]
  -- Distribute casts through the certified natural-number arithmetic.
  push_cast
  -- Finish with the exact binomial identity proved above.
  simpa using m1_ef_binomial_identity n

/-- Distinctness modulo `m` of all sums of at most three elements of `A`.
Exact sumsets contain ordered representations, so equality of the two sums is the
appropriate conclusion; permutations automatically satisfy it. -/
def M1DistinctSumsMod (A : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i ≤ 3, ∀ j ≤ 3, ∀ x ∈ sumExact A i, ∀ y ∈ sumExact A j,
    x % m = y % m → x = y

/-- Distinctness in `ℕ` of all sums of at most three elements of `A`:
two representing lists with the same sum are permutations of each other. -/
def M1DistinctSums (A : Finset ℕ) : Prop :=
  ∀ l₁ l₂ : List ℕ, l₁.length ≤ 3 → l₂.length ≤ 3 →
    (∀ x ∈ l₁, x ∈ A) → (∀ x ∈ l₂, x ∈ A) →
    l₁.sum = l₂.sum → l₁.Perm l₂

/-- The carrier and multiplicity part of the printed truncated-generation model. -/
def M1EFCarrier (S : NS) (m : ℕ) (A : Finset ℕ) : Prop :=
  S.carrier = AperyCertificate.genCarrier (m :: A.toList) (4 * m) ∧ S.mult = m

/-- The full printed input to `prop:ef33`, with `a,b` required to occur as the
minimum and maximum of `A`. -/
def M1EF33Input (S : NS) (m a b n : ℕ) (A : Finset ℕ) : Prop :=
  0 < m ∧ 3 ≤ n ∧ (3 * m + 1) / 2 ≤ a ∧ a < b ∧
  b ≤ (5 * m - 1) / 3 ∧ A.card = n - 1 ∧
  (∀ x ∈ A, 0 < x) ∧ a ∈ A ∧ (∀ x ∈ A, a ≤ x) ∧
  b ∈ A ∧ (∀ x ∈ A, x ≤ b) ∧ M1DistinctSumsMod A m ∧
  M1EFCarrier S m A

/-- The recalled combinatorial bridge from the printed EF input to its level
invariants. It is a universally quantified `Prop`, never an axiom. -/
def M1RecEF33 : Prop :=
  ∀ (S : NS) (m a b n : ℕ) (A : Finset ℕ),
    M1EF33Input S m a b n A → M1EFLevelCertificate S n

/-- **Paper 17, `prop:ef33`**, conditional on the explicitly named recalled
combinatorial level-certificate bridge. -/
theorem m1_prop_ef33 (hrec : M1RecEF33)
    (S : NS) (m a b n : ℕ) (A : Finset ℕ)
    (h : M1EF33Input S m a b n A) :
    S.W0 = -(Nat.choose n 3 : ℤ) := by
  -- Apply the recalled bridge only to obtain level invariants, then use the proved algebra.
  exact m1_W0_of_efLevelCertificate (hrec S m a b n A h)

/-- The full printed input to `cor:ef34`. Here `A = a + A'`, `a = (3m+k)/2`,
and `r` is required to occur as the maximum of `A'`. -/
def M1EF34Input (S : NS) (m k r n : ℕ) (A A' : Finset ℕ) : Prop :=
  let a := (3 * m + k) / 2
  3 ≤ n ∧ r ∈ A' ∧ (∀ x ∈ A', x ≤ r) ∧ r + 1 ≤ k ∧
  3 * k + 6 * r + 2 ≤ m ∧ m % 2 = k % 2 ∧
  A'.card = n - 1 ∧ 0 ∈ A' ∧ M1DistinctSums A' ∧
  A = A'.image (fun x => a + x) ∧ M1EFCarrier S m A

/-- The recalled combinatorial bridge for the explicit translated-set construction. -/
def M1RecEF34 : Prop :=
  ∀ (S : NS) (m k r n : ℕ) (A A' : Finset ℕ),
    M1EF34Input S m k r n A A' → M1EFLevelCertificate S n

/-- **Paper 17, `cor:ef34`**, conditional on the explicitly named recalled
translated-set level-certificate bridge. -/
theorem m1_cor_ef34 (hrec : M1RecEF34)
    (S : NS) (m k r n : ℕ) (A A' : Finset ℕ)
    (h : M1EF34Input S m k r n A A') :
    S.W0 = -(Nat.choose n 3 : ℤ) := by
  -- Obtain the level certificate from the explicit recalled bridge and compute `W₀`.
  exact m1_W0_of_efLevelCertificate (hrec S m k r n A A' h)

end

end Paper17M1
end NumericalSemigroup


#print axioms NumericalSemigroup.Paper17M1.m1_prop_45
#print axioms NumericalSemigroup.Paper17M1.m1_prop_22
#print axioms NumericalSemigroup.Paper17M1.m1_lem_pf
#print axioms NumericalSemigroup.Paper17M1.m1_lem_genus
#print axioms NumericalSemigroup.Paper17M1.m1_prop_profile
#print axioms NumericalSemigroup.Paper17M1.m1_prop_gap
#print axioms NumericalSemigroup.Paper17M1.m1_thm_typebound
#print axioms NumericalSemigroup.Paper17M1.m1_cor_typeequality
#print axioms NumericalSemigroup.Paper17M1.m1_cor_typeineq
#print axioms NumericalSemigroup.Paper17M1.m1_W0_of_efLevelCertificate
#print axioms NumericalSemigroup.Paper17M1.m1_prop_ef33
#print axioms NumericalSemigroup.Paper17M1.m1_cor_ef34
#print axioms NumericalSemigroup.Paper17M1.m1Ord_spec
#print axioms NumericalSemigroup.Paper17M1.m1Ord_zero
#print axioms NumericalSemigroup.Paper17M1.m1Ord_of_primitive
#print axioms NumericalSemigroup.Paper17M1.m1Ord_add_le
#print axioms NumericalSemigroup.Paper17M1.m1Ord_add_mult


namespace NumericalSemigroup
namespace Paper17M1

open Section5

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Maximality in the full Apéry poset under the semigroup order. -/
def M1IsMaximalApery (S : NS) (x : ℕ) : Prop :=
  x ∈ S.apery ∧ ∀ y ∈ S.apery, Paper16.SLe S x y → y = x

/-- Zero is never maximal in the full Apéry poset of a numerical semigroup. -/
lemma m1_zero_not_isMaximalApery (S : NS) : ¬ M1IsMaximalApery S 0 := by
  -- Use the strictly positive Apéry element `F+m` as a strict upper element.
  intro h
  have hyap : S.frob + S.mult ∈ S.apery := S.frob_add_mult_apery
  have hyS : S.frob + S.mult ∈ S := ((S.mem_apery).1 hyap).1
  have hle : Paper16.SLe S 0 (S.frob + S.mult) :=
    ⟨S.frob + S.mult, hyS, Nat.zero_add _⟩
  have heq := h.2 (S.frob + S.mult) hyap hle
  have hm := S.mult_pos
  omega

/-- Full-Apéry maximality is exactly membership in the project's `maximalQ`. -/
lemma m1_isMaximalApery_iff_mem_maximalQ (S : NS) (x : ℕ) :
    M1IsMaximalApery S x ↔ x ∈ S.maximalQ := by
  constructor
  · intro h
    -- A maximal element cannot be zero, so it determines a `QType` element.
    have hx0 : x ≠ 0 := by
      intro hx
      subst x
      exact m1_zero_not_isMaximalApery S h
    let xq : Paper16.QType S := ⟨x, h.1, hx0⟩
    -- Translate the maximality predicate to `QType` and use Paper 16's equivalence.
    apply (Paper16.maxTypePred_iff_maximalQ S xq).1
    intro y hy
    apply Subtype.ext
    exact h.2 y.1 y.2.1 hy
  · intro hx
    -- Extract Apéry membership and nonzeroness from `maximalQ ⊆ Q`.
    have hxQ : x ∈ S.Q := by
      rw [NS.maximalQ] at hx
      exact (Finset.mem_filter.mp hx).1
    have hxQ' := (NS.mem_Q).1 hxQ
    let xq : Paper16.QType S := ⟨x, hxQ'.1, hxQ'.2⟩
    refine ⟨hxQ'.1, ?_⟩
    intro y hyap hxy
    -- A semigroup-order upper element of nonzero `x` is also nonzero.
    have hxley : x ≤ y := Paper16.SLe_le hxy
    have hy0 : y ≠ 0 := by
      intro hy
      subst y
      exact hxQ'.2 (Nat.eq_zero_of_le_zero hxley)
    let yq : Paper16.QType S := ⟨y, hyap, hy0⟩
    -- Apply maximality in `QType` and compare the underlying natural numbers.
    have heq := ((Paper16.maxTypePred_iff_maximalQ S xq).2 hx) yq hxy
    exact congrArg Subtype.val heq

/-- The finite set of all maximal elements of the full Apéry poset. -/
noncomputable def M1maximalApery (S : NS) : Finset ℕ := by
  classical
  exact S.apery.filter (M1IsMaximalApery S)

/-- The full maximal-Apéry finset is definitionally the nonzero `maximalQ` after filtering. -/
lemma m1_maximalApery_eq_maximalQ (S : NS) :
    M1maximalApery S = S.maximalQ := by
  -- Extensionality reduces to the just-proved full/nonzero maximality equivalence.
  ext x
  rw [M1maximalApery, Finset.mem_filter, m1_isMaximalApery_iff_mem_maximalQ]
  constructor
  · exact fun h => h.2
  · intro hx
    exact ⟨(m1_isMaximalApery_iff_mem_maximalQ S x).2 hx |>.1, hx⟩

/-- Full-poset form of **Paper 17, `lem:pf`**, with no encoding caveat. -/
theorem m1_lem_pf_full (S : NS) :
    (∀ x : ℕ, M1IsMaximalApery S x ↔ ∃ f ∈ Paper16.PF S, x = f + S.mult) ∧
    M1maximalApery S = (Paper16.PF S).image (fun f => f + S.mult) ∧
    (M1maximalApery S).card = Paper16.type S := by
  -- Rewrite full maximality as `maximalQ` and invoke the existing PF characterizations.
  have hiff : ∀ x : ℕ, M1IsMaximalApery S x ↔ ∃ f ∈ Paper16.PF S, x = f + S.mult := by
    intro x
    rw [m1_isMaximalApery_iff_mem_maximalQ, Paper16.maximalQ_iff_PF_add_mult]
  refine ⟨hiff, ?_, ?_⟩
  · rw [m1_maximalApery_eq_maximalQ, Paper16.maximalQ_eq_image_PF]
  · rw [m1_maximalApery_eq_maximalQ, Paper16.card_maximalQ_eq_type]

end

end Paper17M1
end NumericalSemigroup

#print axioms NumericalSemigroup.Paper17M1.m1_lem_pf_full
