import NumericalSemigroup.Basic

/-!
# Conjecture 4 (sharpened Apéry multiplicity bound) in Lean 4

Formalizes the inequality of Theorem 6.1 of
`results/counterexample-construction-3.md` (Conjecture 4 of the m5 report):

For every numerical semigroup `S` with `3 ≤ e < m` and `Δ = |L| - q ≥ 1`,
  `D = m - e ≤ (e - 1) Δ - (e - 2)`.

The proof is the pair-counting argument of `PROOF_CONJ4.md`:
sources `A_{>0} = (L \ {0}) \ mℕ`, primitives `P' = P \ {m}`, used pairs
`U_used = {(s,g) : s + g ∈ Ap(S,m)}`, good primitives, and collision counting
for distinct good primitives.  Only standard Mathlib axioms are used.
-/

namespace NumericalSemigroup
namespace Conj4

open NS

/-! ## Abstract pair-counting lemma -/

/-- Abstract collision-counting inequality.

`used` is a finite set of pairs `(s, g) ∈ A × P` with sums in `Ω`, and every
`ω ∈ Ω` has a representation in `used`.  `Good ⊆ P` is a set of "good"
primitives all of whose source pairs are used: for `g ∈ Good` and `s ∈ A`,
`(s,g) ∈ used`.  Then the number of used pairs exceeds `|Ω|` by at least
`choose |Good| 2`, because distinct good primitives collide two-by-two at
their sums. -/
theorem card_omega_add_choose_le_card_used
    (A P : Finset ℕ) (used : Finset (ℕ × ℕ)) (Ω : Finset ℕ)
    (hsum_mem : ∀ p ∈ used, p.1 + p.2 ∈ Ω)
    (hsurj : ∀ ω ∈ Ω, ∃ p ∈ used, p.1 + p.2 = ω)
    (Good : Finset ℕ) (hGoodA : Good ⊆ A) (hGoodP : Good ⊆ P)
    (hused : ∀ g ∈ Good, ∀ s ∈ A, (s, g) ∈ used) :
    Ω.card + Nat.choose Good.card 2 ≤ used.card := by
  classical
  -- A section of the sum map `used → Ω`
  let gfun : ℕ → ℕ × ℕ := fun ω =>
    if h : ω ∈ Ω then Classical.choose (hsurj ω h) else (0, 0)
  have gfun_mem : ∀ ω ∈ Ω, gfun ω ∈ used := by
    intro ω hω
    simp only [gfun, dif_pos hω]
    exact (Classical.choose_spec (hsurj ω hω)).1
  have gfun_sum : ∀ ω ∈ Ω, (gfun ω).1 + (gfun ω).2 = ω := by
    intro ω hω
    simp only [gfun, dif_pos hω]
    exact (Classical.choose_spec (hsurj ω hω)).2
  have gfun_inj : Set.InjOn gfun (Ω : Set ℕ) := by
    intro a ha b hb hab
    have h1 := gfun_sum a ha
    have h2 := gfun_sum b hb
    rw [← h1, ← h2, hab]
  let R : Finset (ℕ × ℕ) := Ω.image gfun
  have hR_card : R.card = Ω.card := Finset.card_image_of_injOn gfun_inj
  have hR_sub : R ⊆ used := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact gfun_mem ω hω
  -- The strictly ordered pairs of distinct good primitives
  let Pairs : Finset (ℕ × ℕ) := (Good ×ˢ Good).filter (fun p => p.1 < p.2)
  have hPairs_card : Pairs.card = Nat.choose Good.card 2 := by
    simpa [Pairs] using (Finset.card_product_filter_lt (s := Good))
  -- The displacement map: flip the chosen representative if necessary
  let φ : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p = gfun (p.1 + p.2) then (p.2, p.1) else p
  have hφ_cases : ∀ p : ℕ × ℕ, φ p = p ∨ φ p = (p.2, p.1) := by
    intro p
    dsimp only [φ]
    by_cases h : p = gfun (p.1 + p.2)
    · right; rw [if_pos h]
    · left; rw [if_neg h]
  have hmem_pairs : ∀ p ∈ Pairs, p.1 ∈ Good ∧ p.2 ∈ Good ∧ p.1 < p.2 := by
    intro p hp
    simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hused_pairs : ∀ p ∈ Pairs,
      p ∈ used ∧ (p.2, p.1) ∈ used := by
    intro p hp
    obtain ⟨h1, h2, hlt⟩ := hmem_pairs p hp
    have h1A : p.1 ∈ A := hGoodA h1
    have h2A : p.2 ∈ A := hGoodA h2
    exact ⟨hused p.2 h2 p.1 h1A, hused p.1 h1 p.2 h2A⟩
  have hφ_mem_used : ∀ p ∈ Pairs, φ p ∈ used := by
    intro p hp
    have h := hused_pairs p hp
    rcases hφ_cases p with h1 | h2
    · rw [h1]; exact h.1
    · rw [h2]; exact h.2
  have hφ_notin_R : ∀ p ∈ Pairs, φ p ∉ R := by
    intro p hp hmem
    obtain ⟨h1, h2, hlt⟩ := hmem_pairs p hp
    -- sum of every used pair lies in Ω
    have hpused : p ∈ used := (hused_pairs p hp).1
    have hωΩ : p.1 + p.2 ∈ Ω := hsum_mem p hpused
    rw [Finset.mem_image] at hmem
    obtain ⟨ω, hωΩ, hωeq⟩ := hmem
    -- sum of φ p is p.1 + p.2 = ω because both orientations have the same sum
    have hsumφ : (φ p).1 + (φ p).2 = p.1 + p.2 := by
      rcases hφ_cases p with h1 | h2
      · rw [h1]
      · rw [h2]; simp [Nat.add_comm]
    have hωeq' : ω = p.1 + p.2 := by
      rw [← gfun_sum ω hωΩ, hωeq, hsumφ]
    subst hωeq'
    have hthis : φ p = gfun (p.1 + p.2) := hωeq.symm
    dsimp only [φ] at hthis
    by_cases h : p = gfun (p.1 + p.2)
    · rw [if_pos h] at hthis
      rw [← h] at hthis
      have h21 : p.2 = p.1 := congrArg Prod.fst hthis
      exact absurd h21 (by omega)
    · rw [if_neg h] at hthis
      exact h hthis
  have hφ_inj : Set.InjOn φ (Pairs : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    obtain ⟨hp1, hp2, hplt⟩ := hmem_pairs p hp
    obtain ⟨hq1, hq2, hqlt⟩ := hmem_pairs q hq
    rcases hφ_cases p with hp' | hp'
    · rcases hφ_cases q with hq' | hq'
      · exact hp'.symm.trans (hpq.trans hq')
      · rw [hp', hq'] at hpq
        have h1 : p.1 = q.2 := congrArg Prod.fst hpq
        have h2 : p.2 = q.1 := congrArg Prod.snd hpq
        omega
    · rcases hφ_cases q with hq' | hq'
      · rw [hp', hq'] at hpq
        have h1 : p.2 = q.1 := congrArg Prod.fst hpq
        have h2 : p.1 = q.2 := congrArg Prod.snd hpq
        omega
      · rw [hp', hq'] at hpq
        have h1 : p.2 = q.2 := congrArg Prod.fst hpq
        have h2 : p.1 = q.1 := congrArg Prod.snd hpq
        exact Prod.ext h2 h1
  have hcard_le : Pairs.card ≤ (used \ R).card := by
    refine Finset.card_le_card_of_injOn φ ?_ hφ_inj
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hφ_mem_used p hp, hφ_notin_R p hp⟩
  rw [Finset.card_sdiff_of_subset hR_sub, hR_card, hPairs_card] at hcard_le
  have hΩle : Ω.card ≤ used.card := by
    rw [← hR_card]
    exact Finset.card_le_card hR_sub
  omega

/-! ## Numerical semigroup quantities -/

/-- `P' = P \ {m}`: the primitive generators other than the multiplicity. -/
noncomputable def Pprime (S : NS) : Finset ℕ := S.primitives.erase S.mult

/-- `A_{>0} = (L \ {0}) \ mℕ`: nonzero elements of the left part not divisible by `m`. -/
noncomputable def Apos (S : NS) : Finset ℕ :=
  (S.L.erase 0).filter (fun s => ¬ S.mult ∣ s)

/-- Decomposable Apéry elements: `Ap(S,m) \ {0}` minus the primitives. -/
noncomputable def Decomp (S : NS) : Finset ℕ :=
  (S.apery.erase 0).filter (fun ω => ω ∉ S.primitives)

/-- Used pairs: `(s,g) ∈ A_{>0} × P'` with `s + g ∈ Ap(S,m)`. -/
noncomputable def Uset (S : NS) : Finset (ℕ × ℕ) :=
  (Apos S ×ˢ Pprime S).filter (fun p => p.1 + p.2 ∈ S.apery)

/-- Good primitives: `g ∈ P'` such that `(s,g)` is used for every `s ∈ A_{>0}`. -/
noncomputable def Good (S : NS) : Finset ℕ :=
  (Pprime S).filter (fun g => ∀ s ∈ Apos S, (s, g) ∈ Uset S)

variable {S : NS}

lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  rw [S.mem_primitives]
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos heq
  have hyge : S.mult ≤ y := S.mult_le hy hypos
  have hzge : S.mult ≤ z := S.mult_le hz hzpos
  have hsum : S.mult + S.mult ≤ y + z := Nat.add_le_add hyge hzge
  have hlt : S.mult < S.mult + S.mult := Nat.lt_add_of_pos_right S.mult_pos
  rw [heq] at hsum hlt
  exact (Nat.not_lt_of_ge hsum) hlt

lemma mult_not_mem_apery (S : NS) : S.mult ∉ S.apery := by
  intro h
  rw [S.mem_apery] at h
  rcases h.2 with hlt | hnot
  · exact Nat.lt_irrefl _ hlt
  · have hz : S.mult - S.mult = 0 := Nat.sub_self _
    rw [hz] at hnot
    exact hnot S.zero_mem

lemma mem_apery_ne_zero_sub_not_mem {x : ℕ} (hx : x ∈ S.apery) (hx0 : x ≠ 0) :
    x - S.mult ∉ S := by
  rw [S.mem_apery] at hx
  rcases hx.2 with hlt | hnot
  · exfalso
    have hpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hmle : S.mult ≤ x := S.mult_le hx.1 hpos
    omega
  · exact hnot

lemma primitive_mem_apery_of_ne_mult {p : ℕ} (hp : p ∈ S.primitives) (hpm : p ≠ S.mult) :
    p ∈ S.apery := by
  rw [S.mem_primitives] at hp
  rw [S.mem_apery]
  refine ⟨hp.1, Or.inr ?_⟩
  intro hsub
  have hmle : S.mult ≤ p := S.mult_le hp.1 hp.2.1
  have hposdiff : 0 < p - S.mult := by
    by_contra h0
    have hp_eq : p = S.mult := by omega
    exact hpm hp_eq
  have hdecomp : p = S.mult + (p - S.mult) := (Nat.add_sub_cancel' hmle).symm
  exact hp.2.2 S.mult (p - S.mult) S.mult_mem hsub S.mult_pos hposdiff hdecomp

lemma Pprime_subset_apery : Pprime S ⊆ S.apery := by
  intro p hp
  rw [Pprime, Finset.mem_erase] at hp
  exact primitive_mem_apery_of_ne_mult hp.2 hp.1

lemma Pprime_card : (Pprime S).card = S.embeddingDim - 1 := by
  unfold Pprime embeddingDim
  have hm := mult_mem_primitives S
  have h := Finset.card_erase_add_one (s := S.primitives) (a := S.mult) hm
  omega

lemma Pprime_subset_primitives : Pprime S ⊆ S.primitives := by
  intro p hp
  rw [Pprime, Finset.mem_erase] at hp
  exact hp.2

lemma Pprime_card_le : (Pprime S).card ≤ S.mult - 1 := by
  have h0mem : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have hsub : Pprime S ⊆ S.apery.erase 0 := by
    intro p hp
    have hpprim := Pprime_subset_primitives hp
    rw [S.mem_primitives] at hpprim
    rw [Finset.mem_erase]
    exact ⟨ne_of_gt hpprim.2.1, Pprime_subset_apery hp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h0mem, S.apery_card] at hcard
  exact hcard

/-! ## Cardinality of `A_{>0}` -/

/-- Multiples of `m` below the conductor, `0, m, ..., (q-1)m`. -/
noncomputable def MultSet (S : NS) : Finset ℕ :=
  (Finset.range S.q).image (fun j => j * S.mult)

lemma mul_lt_conductor_of_lt_q {j : ℕ} (hj : j < S.q) : j * S.mult < S.conductor := by
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hm := S.mult_pos
  have h1 : (j + 1) * S.mult ≤ S.q * S.mult :=
    Nat.mul_le_mul_right S.mult (by omega)
  have h2 : (j + 1) * S.mult = j * S.mult + S.mult := by ring
  omega

lemma mem_multSet_subset_L {x : ℕ} (hx : x ∈ MultSet S) : x ∈ S.L := by
  rw [MultSet, Finset.mem_image] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [Finset.mem_range] at hj
  rw [S.mem_L]
  exact ⟨S.mul_mult_mem j, mul_lt_conductor_of_lt_q hj⟩

lemma multSet_card : (MultSet S).card = S.q := by
  rw [MultSet, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_right S.mult_pos hab

lemma L_eq_multSet_union_Apos : S.L = MultSet S ∪ Apos S := by
  ext x
  constructor
  · intro hx
    rw [S.mem_L] at hx
    by_cases hdvd : S.mult ∣ x
    · apply Finset.mem_union_left
      rcases hdvd with ⟨j, rfl⟩
      rw [MultSet, Finset.mem_image]
      refine ⟨j, ?_, by ring⟩
      rw [Finset.mem_range]
      by_contra hge
      push_neg at hge
      have hle : S.q * S.mult ≤ j * S.mult := Nat.mul_le_mul_right S.mult hge
      have hcq : S.conductor ≤ S.q * S.mult := S.conductor_le_q_mul
      have hcomm : S.mult * j = j * S.mult := Nat.mul_comm _ _
      omega
    · apply Finset.mem_union_right
      rw [Apos, Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨?_, (S.mem_L).2 hx⟩, hdvd⟩
      intro hx0
      subst hx0
      exact hdvd (dvd_zero S.mult)
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact mem_multSet_subset_L h
    · rw [Apos, Finset.mem_filter, Finset.mem_erase] at h
      exact h.1.2

lemma multSet_disjoint_Apos : Disjoint (MultSet S) (Apos S) := by
  rw [Finset.disjoint_left]
  intro x hxM hxA
  rw [Apos, Finset.mem_filter] at hxA
  rw [MultSet, Finset.mem_image] at hxM
  obtain ⟨j, hj, rfl⟩ := hxM
  exact hxA.2 ⟨j, by ring⟩

lemma Apos_card : (Apos S).card = S.L.card - S.q := by
  have hcard : S.L.card = (MultSet S).card + (Apos S).card := by
    rw [L_eq_multSet_union_Apos, Finset.card_union_of_disjoint multSet_disjoint_Apos]
  rw [multSet_card] at hcard
  omega

/-! ## Cardinality of the decomposable Apéry elements -/

lemma Pprime_subset_apery_erase_zero : Pprime S ⊆ S.apery.erase 0 := by
  intro p hp
  have hpprim := Pprime_subset_primitives hp
  rw [S.mem_primitives] at hpprim
  rw [Finset.mem_erase]
  exact ⟨ne_of_gt hpprim.2.1, Pprime_subset_apery hp⟩

lemma Decomp_eq_sdiff : Decomp S = (S.apery.erase 0) \ Pprime S := by
  ext ω
  constructor
  · intro h
    rw [Decomp, Finset.mem_filter, Finset.mem_erase] at h
    obtain ⟨⟨hωne, hωapery⟩, hωnprim⟩ := h
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_erase.mpr ⟨hωne, hωapery⟩, ?_⟩
    intro hmem
    exact hωnprim (Finset.mem_erase.mp hmem).2
  · intro h
    rw [Finset.mem_sdiff] at h
    obtain ⟨hωerase, hωnotP⟩ := h
    have hωe := Finset.mem_erase.mp hωerase
    rw [Decomp, Finset.mem_filter, Finset.mem_erase]
    refine ⟨⟨hωe.1, hωe.2⟩, ?_⟩
    intro hprim
    exact hωnotP (show ω ∈ Pprime S from
      Finset.mem_erase.mpr ⟨by
        intro hωm
        exact mult_not_mem_apery S (hωm ▸ hωe.2), hprim⟩)

lemma Decomp_card : (Decomp S).card = S.mult - S.embeddingDim := by
  rw [Decomp_eq_sdiff, Finset.card_sdiff_of_subset Pprime_subset_apery_erase_zero]
  have h0mem : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 S.isApery_zero
  have h1 : (S.apery.erase 0).card = S.mult - 1 := by
    rw [Finset.card_erase_of_mem h0mem, S.apery_card]
  rw [h1, Pprime_card]
  have hle := Pprime_card_le (S := S)
  rw [Pprime_card] at hle
  have hepos : 1 ≤ S.embeddingDim := by
    unfold NS.embeddingDim
    exact Finset.card_pos.mpr ⟨S.mult, mult_mem_primitives S⟩
  omega

/-! ## The used pairs and the decomposition lemma -/

lemma mem_Uset_iff {p : ℕ × ℕ} :
    p ∈ Uset S ↔ p.1 ∈ Apos S ∧ p.2 ∈ Pprime S ∧ p.1 + p.2 ∈ S.apery := by
  rw [Uset, Finset.mem_filter, Finset.mem_product]
  tauto

lemma Uset_subset_prod : Uset S ⊆ Apos S ×ˢ Pprime S := by
  intro p hp
  rw [Uset, Finset.mem_filter] at hp
  exact hp.1

lemma Uset_sum_mem {p : ℕ × ℕ} (hp : p ∈ Uset S) : p.1 + p.2 ∈ Decomp S := by
  rw [mem_Uset_iff] at hp
  obtain ⟨hsA, hgP, hapery⟩ := hp
  rw [Decomp, Finset.mem_filter, Finset.mem_erase]
  refine ⟨⟨?_, hapery⟩, ?_⟩
  · rw [Apos, Finset.mem_filter, Finset.mem_erase] at hsA
    have hgprim := (S.mem_primitives).1 (Pprime_subset_primitives hgP)
    have hspos : 0 < p.1 := Nat.pos_of_ne_zero hsA.1.1
    have hgpos : 0 < p.2 := hgprim.2.1
    omega
  · intro hprim
    rw [Apos, Finset.mem_filter, Finset.mem_erase] at hsA
    have hgprim := (S.mem_primitives).1 (Pprime_subset_primitives hgP)
    have hprim' := (S.mem_primitives).1 hprim
    have hsS : p.1 ∈ S := ((S.mem_L).1 hsA.1.2).1
    have hspos : 0 < p.1 := Nat.pos_of_ne_zero hsA.1.1
    exact hprim'.2.2 p.1 p.2 hsS hgprim.1 hspos hgprim.2.1 rfl

/-- Every decomposable Apéry element is a sum `s + g` with `g ∈ P'` and
`s ∈ S`, `s > 0`. -/
lemma exists_prim_add_of_decomp (x : ℕ) :
    x ∈ S.apery → x ≠ 0 → x ∉ S.primitives →
      ∃ g ∈ Pprime S, ∃ s ∈ S, 0 < s ∧ x = s + g := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxapery hx0 hxnprim
    have hxmem : x ∈ S := ((S.mem_apery).1 hxapery).1
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxsub : x - S.mult ∉ S := mem_apery_ne_zero_sub_not_mem hxapery hx0
    have hdecomp : ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ 0 < y ∧ 0 < z ∧ x = y + z := by
      by_contra h
      apply hxnprim
      rw [S.mem_primitives]
      refine ⟨hxmem, hxpos, ?_⟩
      intro y z hy hz hypos hzpos heq
      exact h ⟨y, z, hy, hz, hypos, hzpos, heq⟩
    obtain ⟨y, z, hyS, hzS, hypos, hzpos, hxyz⟩ := hdecomp
    have hyx : y < x := by omega
    have hz_lt : z < x := by omega
    have hyge : S.mult ≤ y := S.mult_le hyS hypos
    have hyA : y ∈ S.apery := by
      rw [S.mem_apery]
      refine ⟨hyS, Or.inr ?_⟩
      intro hysub
      apply hxsub
      have heq : x - S.mult = (y - S.mult) + z := by omega
      rw [heq]
      exact S.add_mem hysub hzS
    by_cases hyp : y ∈ S.primitives
    · have hym : y ≠ S.mult := by
        intro hym
        apply hxsub
        have hzeq : z = x - S.mult := by omega
        rw [← hzeq]
        exact hzS
      refine ⟨y, ?_, z, hzS, hzpos, by omega⟩
      rw [Pprime, Finset.mem_erase]
      exact ⟨hym, hyp⟩
    · have hyne0 : y ≠ 0 := by omega
      obtain ⟨g, hgP, s', hs'S, hs'pos, hys'g⟩ := ih y hyx hyA hyne0 hyp
      refine ⟨g, hgP, s' + z, S.add_mem hs'S hzS, by omega, by omega⟩

lemma Uset_surj {ω : ℕ} (hω : ω ∈ Decomp S) :
    ∃ p ∈ Uset S, p.1 + p.2 = ω := by
  rw [Decomp, Finset.mem_filter, Finset.mem_erase] at hω
  obtain ⟨⟨hωne, hωapery⟩, hωnprim⟩ := hω
  obtain ⟨g, hgP, s, hsS, hspos, hωeq⟩ :=
    exists_prim_add_of_decomp ω hωapery hωne hωnprim
  have hgprim := (S.mem_primitives).1 (Pprime_subset_primitives hgP)
  have hsA : s ∈ Apos S := by
    rw [Apos, Finset.mem_filter, Finset.mem_erase]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · omega
    · rw [S.mem_L]
      refine ⟨hsS, ?_⟩
      have hωle : ω ≤ S.frob + S.mult := S.apery_le_frob_add_mult hωapery
      have hgge : S.mult ≤ g := S.mult_le hgprim.1 hgprim.2.1
      have hc : S.conductor = S.frob + 1 := rfl
      omega
    · intro hdvd
      have hsmem : s - S.mult ∈ S := by
        rcases hdvd with ⟨a, ha⟩
        have ha1 : 1 ≤ a := by
          by_contra h0
          have : a = 0 := by omega
          rw [this, Nat.mul_zero] at ha
          omega
        have hmul : S.mult * a = S.mult * (a - 1) + S.mult := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        have hsub : s - S.mult = S.mult * (a - 1) := by
          rw [ha, hmul, Nat.add_sub_cancel]
        rw [hsub, Nat.mul_comm]
        exact S.mul_mult_mem (a - 1)
      have hsm : S.mult ≤ s := S.mult_le hsS hspos
      have hxm : ω - S.mult ∈ S := by
        have heq : ω - S.mult = (s - S.mult) + g := by omega
        rw [heq]
        exact S.add_mem hsmem hgprim.1
      exact mem_apery_ne_zero_sub_not_mem hωapery hωne hxm
  refine ⟨(s, g), ?_, by omega⟩
  rw [mem_Uset_iff]
  exact ⟨hsA, hgP, by rw [← hωeq]; exact hωapery⟩

/-! ## Good primitives -/

lemma Good_subset_Pprime : Good S ⊆ Pprime S := by
  intro g hg
  rw [Good, Finset.mem_filter] at hg
  exact hg.1

lemma Good_used {g : ℕ} (hg : g ∈ Good S) {s : ℕ} (hs : s ∈ Apos S) :
    (s, g) ∈ Uset S := by
  rw [Good, Finset.mem_filter] at hg
  exact hg.2 s hs

lemma Good_subset_Apos (hAne : (Apos S).Nonempty) : Good S ⊆ Apos S := by
  classical
  intro g hg
  have hgP : g ∈ Pprime S := Good_subset_Pprime hg
  have hgprim := (S.mem_primitives).1 (Pprime_subset_primitives hgP)
  rw [Pprime, Finset.mem_erase] at hgP
  have hgS : g ∈ S := hgprim.1
  have hgpos : 0 < g := hgprim.2.1
  have hgm : g ≠ S.mult := hgP.1
  obtain ⟨s0, hs0⟩ := hAne
  have hs0used : (s0, g) ∈ Uset S := Good_used hg hs0
  rw [mem_Uset_iff] at hs0used
  obtain ⟨hs0A, _, hsumapery⟩ := hs0used
  rw [Apos, Finset.mem_filter, Finset.mem_erase] at hs0A
  have hs0pos : 0 < s0 := Nat.pos_of_ne_zero hs0A.1.1
  have hs0S : s0 ∈ S := ((S.mem_L).1 hs0A.1.2).1
  have hs0ndvd : ¬ S.mult ∣ s0 := hs0A.2
  have hs0ge : S.mult ≤ s0 := S.mult_le hs0S hs0pos
  have hs0gt : S.mult < s0 := by
    rcases Nat.lt_or_ge S.mult s0 with h | h
    · exact h
    · exfalso
      have : s0 = S.mult := by omega
      exact hs0ndvd (this ▸ dvd_refl S.mult)
  have hglt : g < S.conductor := by
    by_contra hge
    push_neg at hge
    have hapery_le : s0 + g ≤ S.frob + S.mult := S.apery_le_frob_add_mult hsumapery
    have hc : S.conductor = S.frob + 1 := rfl
    omega
  have hgndvd : ¬ S.mult ∣ g := by
    intro hdvd
    rcases hdvd with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, Nat.mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro hk1
      subst hk1
      rw [Nat.mul_one] at hk
      exact hgm hk
    have hk2 : 2 ≤ k := by omega
    have hkmem : S.mult * (k - 1) ∈ S := by
      rw [Nat.mul_comm]
      exact S.mul_mult_mem (k - 1)
    have hkpos' : 0 < S.mult * (k - 1) := Nat.mul_pos S.mult_pos (by omega)
    have hmul : S.mult * k = S.mult * (k - 1) + S.mult := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have heq : g = S.mult + (S.mult * (k - 1)) := by
      rw [hk, hmul, Nat.add_comm]
    exact hgprim.2.2 S.mult (S.mult * (k - 1)) S.mult_mem hkmem S.mult_pos hkpos' heq
  rw [Apos, Finset.mem_filter, Finset.mem_erase]
  refine ⟨⟨ne_of_gt hgpos, (S.mem_L).2 ⟨hgS, hglt⟩⟩, hgndvd⟩

/-! ## Bad primitives inject into unused pairs -/

lemma bad_card_le_unused :
    (Pprime S).card - (Good S).card ≤
      (Apos S ×ˢ Pprime S).card - (Uset S).card := by
  classical
  let Bad : Finset ℕ := (Pprime S) \ (Good S)
  have hBad_card : Bad.card = (Pprime S).card - (Good S).card :=
    Finset.card_sdiff_of_subset (s := Good S) (t := Pprime S) Good_subset_Pprime
  have hex : ∀ g ∈ Bad, ∃ s ∈ Apos S, (s, g) ∉ Uset S := by
    intro g hg
    have hg' : g ∈ (Pprime S) \ (Good S) := hg
    rw [Finset.mem_sdiff] at hg'
    obtain ⟨hgP, hgng⟩ := hg'
    have hgnot : ¬ (g ∈ Pprime S ∧ ∀ s ∈ Apos S, (s, g) ∈ Uset S) := by
      intro hc
      exact hgng (Finset.mem_filter.mpr hc)
    push_neg at hgnot
    exact hgnot hgP
  let f : Bad → ℕ × ℕ := fun x => (Classical.choose (hex x.1 x.2), x.1)
  have hf_mem : ∀ x : Bad, f x ∈ (Apos S ×ˢ Pprime S) \ Uset S := by
    intro x
    have hspec := Classical.choose_spec (hex x.1 x.2)
    have hgP : x.1 ∈ Pprime S := by
      have hx : x.1 ∈ (Pprime S) \ (Good S) := x.2
      exact (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨hspec.1, hgP⟩, hspec.2⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h2 : x.1 = y.1 := congrArg Prod.snd hxy
    exact Subtype.ext h2
  have hcard : Fintype.card Bad ≤ ((Apos S ×ˢ Pprime S) \ Uset S).card := by
    have hle := Finset.card_le_card_of_injOn (fun x : Bad => f x)
      (s := (Finset.univ : Finset Bad))
      (t := ((Apos S ×ˢ Pprime S) \ Uset S))
      (by intro x hx; exact hf_mem x) hf_inj.injOn
    simpa using hle
  rw [Fintype.card_coe] at hcard
  rw [Finset.card_sdiff_of_subset (Uset_subset_prod (S := S)), hBad_card] at hcard
  exact hcard

/-! ## Elementary arithmetic -/

lemma choose_two_ge_sub_one : ∀ g : ℕ, 2 ≤ g → g - 1 ≤ Nat.choose g 2 := by
  intro g hg
  induction g with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · omega
    · rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
      have hih : n ≤ Nat.choose (n + 1) 2 := by
        rcases n with _ | n
        · simp
        · have := ih (by omega)
          omega
      omega

lemma arith_choose_sub (m0 g : ℕ) (hg : g ≤ m0) :
    m0 - 1 ≤ Nat.choose g 2 + (m0 - g) := by
  rcases Nat.lt_or_ge g 2 with h | h
  · have hg01 : g = 0 ∨ g = 1 := by omega
    rcases hg01 with rfl | rfl <;> simp
  · have hch := choose_two_ge_sub_one g h
    omega

lemma choose_two_ge_self : ∀ g : ℕ, 3 ≤ g → g ≤ Nat.choose g 2 := by
  intro g hg
  induction g with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · have hn : n = 2 := by omega
      subst hn
      decide
    · have hle := ih h
      have hC := choose_two_ge_sub_one n (by omega)
      have hgoal : (n + 1).choose 2 = n + Nat.choose n 2 := by
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
      rw [hgoal]
      omega

lemma choose_add_sub_eq_iff (m0 g : ℕ) (hm0 : 1 ≤ m0)
    (hg : g ≤ m0) :
    Nat.choose g 2 + (m0 - g) = m0 - 1 ↔ g = 1 ∨ g = 2 := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    rcases Nat.lt_or_ge g 2 with hlt | hge
    · have hg0 : g = 0 := by omega
      subst hg0
      simp at h
      omega
    · rcases Nat.lt_or_ge g 3 with hlt3 | hge3
      · have hg2 : g = 2 := by omega
        exact hne.2 hg2
      · have hC := choose_two_ge_self g hge3
        omega
  · intro h
    rcases h with rfl | rfl
    · simp
    · have hc2 : Nat.choose 2 2 = 1 := by decide
      rw [hc2]
      omega

/-! ## Theorem 6.1 (sharpened Apéry multiplicity bound) -/

/-- **Theorem 6.1 / Conjecture 4.**  For every numerical semigroup `S` with
`3 ≤ e < m` and `Δ = |L| - q ≥ 1`,
  `D = m - e ≤ (e - 1) Δ - (e - 2)`. -/
theorem conj4_ineq (S : NS) (he3 : 3 ≤ S.embeddingDim) (hem : S.embeddingDim < S.mult)
    (hΔ : 1 ≤ S.L.card - S.q) :
    (S.mult : ℤ) - (S.embeddingDim : ℤ) ≤
      ((S.embeddingDim : ℤ) - 1) * ((S.L.card : ℤ) - (S.q : ℤ)) -
        ((S.embeddingDim : ℤ) - 2) := by
  classical
  set e := S.embeddingDim
  set m := S.mult
  set Δ := S.L.card - S.q
  set g := (Good S).card
  have hAcard : (Apos S).card = Δ := Apos_card
  have hPcard : (Pprime S).card = e - 1 := Pprime_card
  have hDcard : (Decomp S).card = m - e := Decomp_card
  have hAne : (Apos S).Nonempty := by
    rw [← Finset.card_pos, hAcard]
    omega
  have hGoodA : Good S ⊆ Apos S := Good_subset_Apos hAne
  have hGoodP : Good S ⊆ Pprime S := Good_subset_Pprime
  have hcoll := card_omega_add_choose_le_card_used (Apos S) (Pprime S) (Uset S)
    (Decomp S) (fun p hp => Uset_sum_mem hp) (fun ω hω => Uset_surj hω)
    (Good S) hGoodA hGoodP (fun g' hg' s hs => Good_used hg' hs)
  have hbad := bad_card_le_unused (S := S)
  have hprod : (Apos S ×ˢ Pprime S).card = Δ * (e - 1) := by
    rw [Finset.card_product, hAcard, hPcard]
  have hUle : (Uset S).card ≤ (Apos S ×ˢ Pprime S).card :=
    Finset.card_le_card Uset_subset_prod
  have h1 : (Decomp S).card + Nat.choose g 2 ≤ (Uset S).card := by
    simpa [g] using hcoll
  have h2 : (Pprime S).card - g ≤
      (Apos S ×ˢ Pprime S).card - (Uset S).card := by
    simpa [g] using hbad
  have hPge : g ≤ (Pprime S).card := Finset.card_le_card hGoodP
  have h3 : (Decomp S).card + Nat.choose g 2 + ((Pprime S).card - g) ≤
      (Apos S ×ˢ Pprime S).card := by
    omega
  have harith : (Pprime S).card - 1 ≤ Nat.choose g 2 + ((Pprime S).card - g) :=
    arith_choose_sub (Pprime S).card g hPge
  have h4 : (Decomp S).card + (e - 2) ≤ Δ * (e - 1) := by
    have hP1 : (Pprime S).card - 1 = e - 2 := by
      rw [hPcard]
      omega
    rw [hprod] at h3
    omega
  have hemle : e ≤ m := by
    have hle := Pprime_card_le (S := S)
    rw [hPcard] at hle
    omega
  have hDZ : ((Decomp S).card : ℤ) = (m : ℤ) - (e : ℤ) := by
    rw [hDcard, Nat.cast_sub hemle]
  have h4Z : ((Decomp S).card : ℤ) + ((e : ℤ) - 2) ≤ (Δ : ℤ) * ((e : ℤ) - 1) := by
    have hcast : (((Decomp S).card + (e - 2) : ℕ) : ℤ) ≤ ((Δ * (e - 1) : ℕ) : ℤ) := by
      exact_mod_cast h4
    rw [Nat.cast_add, Nat.cast_mul] at hcast
    have he2 : ((e - 2 : ℕ) : ℤ) = (e : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ e)]
      norm_num
    have he1 : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ e)]
      norm_num
    rw [he2, he1] at hcast
    exact hcast
  rw [hDZ] at h4Z
  have hqle : S.q ≤ S.L.card := by omega
  have hΔZ : (Δ : ℤ) = (S.L.card : ℤ) - (S.q : ℤ) := by
    rw [Nat.cast_sub hqle]
  rw [hΔZ] at h4Z
  nlinarith [h4Z]


/-! ## Fibers of the used-pair sum map -/

/-- Fiber over `ω` of the sum map on used pairs. -/
noncomputable def fiber (S : NS) (ω : ℕ) : Finset (ℕ × ℕ) :=
  (Uset S).filter (fun p => p.1 + p.2 = ω)

lemma mem_fiber {ω : ℕ} {p : ℕ × ℕ} :
    p ∈ fiber S ω ↔ p ∈ Uset S ∧ p.1 + p.2 = ω :=
  Finset.mem_filter

lemma sum_fiber_card :
    ∑ ω ∈ Decomp S, (fiber S ω).card = (Uset S).card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Uset S) (t := Decomp S) (f := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => Uset_sum_mem hp)
  simpa [fiber] using h.symm

lemma fiber_card_pos {ω : ℕ} (hω : ω ∈ Decomp S) : 1 ≤ (fiber S ω).card := by
  obtain ⟨p, hp, hsum⟩ := Uset_surj hω
  exact Finset.card_pos.mpr ⟨p, (mem_fiber).2 ⟨hp, hsum⟩⟩

lemma excess_eq :
    (Uset S).card - (Decomp S).card =
      ∑ ω ∈ Decomp S, ((fiber S ω).card - 1) := by
  have hsum := sum_fiber_card (S := S)
  have hsplit : ∑ ω ∈ Decomp S, (fiber S ω).card =
      (∑ ω ∈ Decomp S, ((fiber S ω).card - 1)) + (Decomp S).card := by
    calc
      ∑ ω ∈ Decomp S, (fiber S ω).card
          = ∑ ω ∈ Decomp S, (((fiber S ω).card - 1) + 1) := by
            apply Finset.sum_congr rfl
            intro ω hω
            have := fiber_card_pos hω
            omega
      _ = (∑ ω ∈ Decomp S, ((fiber S ω).card - 1)) + (Decomp S).card := by
            rw [Finset.sum_add_distrib]
            simp
  have hDle : (Decomp S).card ≤ (Uset S).card := by omega
  omega

lemma fiber_two_le {ω : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ fiber S ω) (hq : q ∈ fiber S ω) (hpq : p ≠ q) :
    2 ≤ (fiber S ω).card := by
  have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ fiber S ω := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hcard : ({p, q} : Finset (ℕ × ℕ)).card = 2 := Finset.card_pair hpq
  rw [← hcard]
  exact Finset.card_le_card hsub

/-! ## Equality structure in Theorem 6.1 -/

/-- Under equality in Theorem 6.1, the pair-counting chain is tight:
the number of good primitives is `1` or `2`, the number of used pairs is
`D + choose g 2`, and the number of bad primitives equals the number of
unused pairs. -/
lemma equality_data {S : NS} (he3 : 3 ≤ S.embeddingDim)
    (hΔ : 1 ≤ S.L.card - S.q)
    (hEq : S.mult - S.embeddingDim =
      (S.L.card - S.q) * (S.embeddingDim - 1) - (S.embeddingDim - 2)) :
    ((Good S).card = 1 ∨ (Good S).card = 2) ∧
    (Uset S).card = (Decomp S).card + Nat.choose (Good S).card 2 ∧
    (Pprime S).card - (Good S).card =
      (Apos S ×ˢ Pprime S).card - (Uset S).card ∧
    (Decomp S).card + ((Pprime S).card - 1) =
      (Apos S).card * (Pprime S).card := by
  classical
  set e := S.embeddingDim
  set m := S.mult
  set Δ := S.L.card - S.q
  set g := (Good S).card
  have hAcard : (Apos S).card = Δ := Apos_card
  have hPcard : (Pprime S).card = e - 1 := Pprime_card
  have hDcard : (Decomp S).card = m - e := Decomp_card
  have hAne : (Apos S).Nonempty := by
    rw [← Finset.card_pos, hAcard]
    omega
  have hGoodA : Good S ⊆ Apos S := Good_subset_Apos hAne
  have hGoodP : Good S ⊆ Pprime S := Good_subset_Pprime
  have hcoll := card_omega_add_choose_le_card_used (Apos S) (Pprime S) (Uset S)
    (Decomp S) (fun p hp => Uset_sum_mem hp) (fun ω hω => Uset_surj hω)
    (Good S) hGoodA hGoodP (fun g' hg' s hs => Good_used hg' hs)
  have hbad := bad_card_le_unused (S := S)
  have hprod : (Apos S ×ˢ Pprime S).card = Δ * (e - 1) := by
    rw [Finset.card_product, hAcard, hPcard]
  have hUle : (Uset S).card ≤ (Apos S ×ˢ Pprime S).card :=
    Finset.card_le_card Uset_subset_prod
  have h1 : (Decomp S).card + Nat.choose g 2 ≤ (Uset S).card := by
    simpa [g] using hcoll
  have h2 : (Pprime S).card - g ≤
      (Apos S ×ˢ Pprime S).card - (Uset S).card := by
    simpa [g] using hbad
  have hPge : g ≤ (Pprime S).card := Finset.card_le_card hGoodP
  have h3 : (Decomp S).card + Nat.choose g 2 + ((Pprime S).card - g) ≤
      (Apos S ×ˢ Pprime S).card := by
    omega
  have harith : (Pprime S).card - 1 ≤ Nat.choose g 2 + ((Pprime S).card - g) :=
    arith_choose_sub (Pprime S).card g hPge
  -- rewrite the equality hypothesis in terms of D and m0
  have hD_eq : (Decomp S).card = Δ * (e - 1) - (e - 2) := by
    rw [hDcard]
    exact hEq
  have hBle : e - 2 ≤ Δ * (e - 1) := by
    have h1' : (e - 1) * 1 ≤ (e - 1) * Δ := Nat.mul_le_mul_left (e - 1) hΔ
    rw [Nat.mul_one] at h1'
    have h2' : e - 2 ≤ e - 1 := by omega
    have hcomm : (e - 1) * Δ = Δ * (e - 1) := Nat.mul_comm _ _
    omega
  have hDsum : (Decomp S).card + (e - 2) = Δ * (e - 1) := by
    rw [hD_eq]
    exact Nat.sub_add_cancel hBle
  have hP1 : (Pprime S).card - 1 = e - 2 := by
    rw [hPcard]; omega
  have hDsum' : (Decomp S).card + ((Pprime S).card - 1) = Δ * (e - 1) := by
    rw [hP1, hDsum]
  have hprod' : (Apos S ×ˢ Pprime S).card = Δ * (e - 1) := hprod
  -- key equalities
  have hEq1 : Nat.choose g 2 + ((Pprime S).card - g) = (Pprime S).card - 1 := by
    have h := h3
    rw [hprod'] at h
    rw [← hDsum'] at h
    omega
  have hsum : (Decomp S).card + Nat.choose g 2 + ((Pprime S).card - g) =
      Δ * (e - 1) := by
    calc (Decomp S).card + Nat.choose g 2 + ((Pprime S).card - g)
        = (Decomp S).card + (Nat.choose g 2 + ((Pprime S).card - g)) := by omega
      _ = (Decomp S).card + ((Pprime S).card - 1) := by rw [hEq1]
      _ = Δ * (e - 1) := hDsum'
  have hUleA : (Uset S).card ≤ Δ * (e - 1) := by
    rw [← hprod']
    exact hUle
  have hEq2 : (Uset S).card = (Decomp S).card + Nat.choose g 2 := by
    have hupper : (Uset S).card ≤ (Decomp S).card + Nat.choose g 2 := by
      have h := h2
      rw [hprod'] at h
      omega
    omega
  have hEq3 : (Pprime S).card - g = (Apos S ×ˢ Pprime S).card - (Uset S).card := by
    rw [hprod', hEq2]
    have hle : (Decomp S).card + Nat.choose g 2 ≤ Δ * (e - 1) := by omega
    omega
  have hg12 : g = 1 ∨ g = 2 := by
    have hm0 : 1 ≤ (Pprime S).card := by rw [hPcard]; omega
    exact (choose_add_sub_eq_iff (Pprime S).card g hm0 hPge).1 hEq1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [g] using hg12
  · simpa [g] using hEq2
  · simpa [g] using hEq3
  · simpa [hAcard, hPcard, hDsum'] using hDsum'


/-! ## Auxiliary properties of `A_{>0}`, `P'` and bad primitives -/

lemma Apos_ge_mult_add_one {s : ℕ} (hs : s ∈ Apos S) : S.mult + 1 ≤ s := by
  rw [Apos, Finset.mem_filter, Finset.mem_erase] at hs
  have hsS : s ∈ S := ((S.mem_L).1 hs.1.2).1
  have hspos : 0 < s := Nat.pos_of_ne_zero hs.1.1
  have hge := S.mult_le hsS hspos
  have hne : s ≠ S.mult := by
    intro h
    exact hs.2 (h ▸ dvd_refl S.mult)
  omega

lemma Pprime_mem_Apos_of_lt_conductor {h : ℕ} (hhP : h ∈ Pprime S)
    (hhc : h < S.conductor) : h ∈ Apos S := by
  have hhprim := (S.mem_primitives).1 (Pprime_subset_primitives hhP)
  rw [Pprime, Finset.mem_erase] at hhP
  have hhS : h ∈ S := hhprim.1
  have hhpos : 0 < h := hhprim.2.1
  have hhndvd : ¬ S.mult ∣ h := by
    intro hdvd
    rcases hdvd with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, Nat.mul_zero] at hk
      omega
    have hk1 : k ≠ 1 := by
      intro hk1
      subst hk1
      rw [Nat.mul_one] at hk
      exact hhP.1 hk
    have hk2 : 2 ≤ k := by omega
    have hmul : S.mult * k = S.mult * (k - 1) + S.mult := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hkmem : S.mult * (k - 1) ∈ S := by
      rw [Nat.mul_comm]
      exact S.mul_mult_mem (k - 1)
    have hkpos' : 0 < S.mult * (k - 1) := Nat.mul_pos S.mult_pos (by omega)
    have heq : h = S.mult + (S.mult * (k - 1)) := by
      rw [hk, hmul, Nat.add_comm]
    exact hhprim.2.2 S.mult (S.mult * (k - 1)) S.mult_mem hkmem S.mult_pos hkpos' heq
  rw [Apos, Finset.mem_filter, Finset.mem_erase]
  exact ⟨⟨ne_of_gt hhpos, (S.mem_L).2 ⟨hhS, hhc⟩⟩, hhndvd⟩

lemma bad_of_ge_conductor {h : ℕ} (hhc : S.conductor ≤ h)
    {s : ℕ} (hs : s ∈ Apos S) : (s, h) ∉ Uset S := by
  intro hmem
  rw [mem_Uset_iff] at hmem
  have hle := S.apery_le_frob_add_mult hmem.2.2
  have hsge := Apos_ge_mult_add_one hs
  have hc : S.conductor = S.frob + 1 := rfl
  omega

/-- Under equality in Theorem 6.1, every bad primitive has exactly one unused
source, and these are the only unused pairs. -/
lemma bad_unique_unused {h : ℕ}
    (heq : (Pprime S).card - (Good S).card =
      (Apos S ×ˢ Pprime S).card - (Uset S).card)
    (hbadP : h ∈ Pprime S) (hbadG : h ∉ Good S) :
    ∃ s ∈ Apos S, (s, h) ∉ Uset S ∧
      ∀ s' ∈ Apos S, (s', h) ∉ Uset S → s' = s := by
  classical
  let Bad : Finset ℕ := (Pprime S) \ (Good S)
  let Unused : Finset (ℕ × ℕ) := (Apos S ×ˢ Pprime S) \ (Uset S)
  have hBad_card : Bad.card = (Pprime S).card - (Good S).card :=
    Finset.card_sdiff_of_subset (s := Good S) (t := Pprime S) Good_subset_Pprime
  have hUnused_card : Unused.card = (Apos S ×ˢ Pprime S).card - (Uset S).card :=
    Finset.card_sdiff_of_subset (s := Uset S) (t := Apos S ×ˢ Pprime S)
      Uset_subset_prod
  have hcard_eq : Bad.card = Unused.card := by
    rw [hBad_card, hUnused_card, heq]
  have hex : ∀ x ∈ Bad, ∃ s ∈ Apos S, (s, x) ∉ Uset S := by
    intro g hg
    have hg' : g ∈ (Pprime S) \ (Good S) := hg
    rw [Finset.mem_sdiff] at hg'
    obtain ⟨hgP, hgng⟩ := hg'
    have hgnot : ¬ (g ∈ Pprime S ∧ ∀ s ∈ Apos S, (s, g) ∈ Uset S) := by
      intro hc
      exact hgng (Finset.mem_filter.mpr hc)
    push_neg at hgnot
    exact hgnot hgP
  let f : ℕ → ℕ × ℕ := fun x =>
    if hx : x ∈ Bad then (Classical.choose (hex x hx), x) else (0, 0)
  have hf_mem : ∀ x ∈ Bad, f x ∈ Unused := by
    intro x hx
    have hspec := Classical.choose_spec (hex x hx)
    have hxP : x ∈ Pprime S := (Finset.mem_sdiff.mp (by exact hx : x ∈ (Pprime S) \ (Good S))).1
    dsimp only [f]
    rw [dif_pos hx]
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨hspec.1, hxP⟩, hspec.2⟩
  have hf_inj : Set.InjOn f (Bad : Set ℕ) := by
    intro x1 hx1 x2 hx2 heq
    change x1 ∈ Bad at hx1
    change x2 ∈ Bad at hx2
    have h2 : (f x1).2 = (f x2).2 := congrArg Prod.snd heq
    dsimp only [f] at h2
    rw [dif_pos hx1, dif_pos hx2] at h2
    exact h2
  let fimg : Finset (ℕ × ℕ) := Bad.image f
  have hfimg_card : fimg.card = Bad.card := Finset.card_image_of_injOn hf_inj
  have hfimg_sub : fimg ⊆ Unused := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact hf_mem x hx
  have hfimg_eq : fimg = Unused := by
    refine Finset.eq_of_subset_of_card_le hfimg_sub ?_
    rw [hfimg_card, hcard_eq]
  have hbad : h ∈ Bad := Finset.mem_sdiff.mpr ⟨hbadP, hbadG⟩
  let s0 : ℕ := Classical.choose (hex h hbad)
  have hs0spec := Classical.choose_spec (hex h hbad)
  refine ⟨s0, hs0spec.1, hs0spec.2, ?_⟩
  intro s' hs'A hs'nu
  have hmem : (s', h) ∈ Unused :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hs'A, hbadP⟩, hs'nu⟩
  rw [← hfimg_eq, Finset.mem_image] at hmem
  obtain ⟨x, hx, hfx⟩ := hmem
  have hxeq : x = h := by
    have h2 := congrArg Prod.snd hfx
    dsimp only [f] at h2
    rw [dif_pos hx] at h2
    exact h2
  rw [hxeq] at hfx
  have hfx' : f h = (s', h) := hfx
  dsimp only [f] at hfx'
  rw [dif_pos hbad] at hfx'
  have h1 : Classical.choose (hex h hbad) = s' := congrArg Prod.fst hfx'
  show s' = s0
  rw [← h1]


/-! ## Fiber singleton bounds and collisions under equality -/

lemma fiber_card_le_one_of_excess_zero
    (hE : (Uset S).card = (Decomp S).card)
    {ω : ℕ} : (fiber S ω).card ≤ 1 := by
  by_cases hω : ω ∈ Decomp S
  · have hsum := excess_eq (S := S)
    rw [hE, Nat.sub_self] at hsum
    have hzero : (fiber S ω).card - 1 = 0 := by
      have hle : (fiber S ω).card - 1 ≤
          ∑ x ∈ Decomp S, ((fiber S x).card - 1) :=
        Finset.single_le_sum (f := fun x => (fiber S x).card - 1)
          (fun x hx => Nat.zero_le _) hω
      omega
    have hpos := fiber_card_pos hω
    omega
  · have hempty : fiber S ω = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_fiber] at hp
      exact hω (hp.2 ▸ Uset_sum_mem hp.1)
    rw [hempty]
    simp

lemma eq_of_mem_Uset_of_sum_eq_of_excess_zero
    (hE : (Uset S).card = (Decomp S).card)
    {p q : ℕ × ℕ} (hp : p ∈ Uset S) (hq : q ∈ Uset S)
    (hsum : p.1 + p.2 = q.1 + q.2) : p = q := by
  by_contra hpq
  have hω : p.1 + p.2 ∈ Decomp S := by
    rw [hsum]; exact Uset_sum_mem hq
  have hp' : p ∈ fiber S (p.1 + p.2) := (mem_fiber).2 ⟨hp, rfl⟩
  have hq' : q ∈ fiber S (p.1 + p.2) := (mem_fiber).2 ⟨hq, hsum.symm⟩
  have h2 := fiber_two_le hp' hq' hpq
  have h1 := fiber_card_le_one_of_excess_zero (S := S) hE (ω := p.1 + p.2)
  omega

lemma collision_eq_good_sum_of_excess_one
    (hAne : (Apos S).Nonempty)
    (hG2 : ∃ g1 g2, g1 ≠ g2 ∧ Good S = {g1, g2})
    (hE : (Uset S).card = (Decomp S).card + 1)
    {p q : ℕ × ℕ} (hp : p ∈ Uset S) (hq : q ∈ Uset S)
    (hpq : p ≠ q) (hsum : p.1 + p.2 = q.1 + q.2) :
    ∃ g1 g2, g1 ≠ g2 ∧ Good S = {g1, g2} ∧ p.1 + p.2 = g1 + g2 := by
  classical
  obtain ⟨g1, g2, hg12, hGood_eq⟩ := hG2
  have hGoodA : Good S ⊆ Apos S := Good_subset_Apos hAne
  have hg1A : g1 ∈ Apos S := by
    apply hGoodA
    rw [hGood_eq]; simp
  have hg2A : g2 ∈ Apos S := by
    apply hGoodA
    rw [hGood_eq]; simp
  have hg1G : g1 ∈ Good S := by rw [hGood_eq]; simp
  have hg2G : g2 ∈ Good S := by rw [hGood_eq]; simp
  -- the good-good pair collision at ω0 = g1 + g2
  have hused12 : (g2, g1) ∈ Uset S := Good_used hg1G hg2A
  have hused21 : (g1, g2) ∈ Uset S := Good_used hg2G hg1A
  have hpair_ne : (g2, g1) ≠ (g1, g2) := by
    intro h
    have := congrArg Prod.snd h
    exact hg12 this
  let ω0 : ℕ := g1 + g2
  have hω0mem : ω0 ∈ Decomp S := by
    have := Uset_sum_mem hused12
    simpa [ω0, Nat.add_comm] using this
  have hω0fiber : 2 ≤ (fiber S ω0).card := by
    apply fiber_two_le (p := (g2, g1)) (q := (g1, g2))
    · exact (mem_fiber).2 ⟨hused12, by simp [ω0, Nat.add_comm]⟩
    · exact (mem_fiber).2 ⟨hused21, by simp [ω0]⟩
    · exact hpair_ne
  -- total excess is 1
  have hsumEx : ∑ x ∈ Decomp S, ((fiber S x).card - 1) = 1 := by
    have := excess_eq (S := S)
    rw [hE] at this
    rw [show (Decomp S).card + 1 - (Decomp S).card = 1 by omega] at this
    exact this.symm
  -- current fiber has ≥ 2
  let ω : ℕ := p.1 + p.2
  have hωmem : ω ∈ Decomp S := by
    have := Uset_sum_mem hp
    simpa [ω] using this
  have hωfiber : 2 ≤ (fiber S ω).card := by
    apply fiber_two_le (p := p) (q := q)
    · exact (mem_fiber).2 ⟨hp, rfl⟩
    · exact (mem_fiber).2 ⟨hq, by simp [ω, hsum]⟩
    · exact hpq
  -- if ω ≠ ω0 the sum of two nonnegative terms exceeds 1
  have hωeq : ω = ω0 := by
    by_contra hne
    have hsub : ({ω, ω0} : Finset ℕ) ⊆ Decomp S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hωmem
      · exact hω0mem
    have hle := Finset.sum_le_sum_of_subset (s := ({ω, ω0} : Finset ℕ))
      (t := Decomp S) (f := fun x => (fiber S x).card - 1) hsub
    rw [Finset.sum_pair hne] at hle
    omega
  refine ⟨g1, g2, hg12, hGood_eq, ?_⟩
  simpa [ω, ω0] using hωeq


/-! ## Equality in Theorem 6.1 for `e ≥ 4` -/

/-- Under equality in Theorem 6.1 and `e ≥ 4`, both `Δ = |L| - q = 1` and
`D = m - e = 1`. -/
theorem conj4_equality_ge4 (S : NS) (he4 : 4 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hΔ : 1 ≤ S.L.card - S.q)
    (hEq : S.mult - S.embeddingDim =
      (S.L.card - S.q) * (S.embeddingDim - 1) - (S.embeddingDim - 2)) :
    S.L.card - S.q = 1 ∧ S.mult - S.embeddingDim = 1 := by
  classical
  set e := S.embeddingDim
  set m := S.mult
  set Δ := S.L.card - S.q
  have he3 : 3 ≤ e := by omega
  obtain ⟨hg12, hUeq, hbadeq, hDsum⟩ := equality_data (S := S) he3 hΔ hEq
  have hPcard : (Pprime S).card = e - 1 := Pprime_card
  have hAcard : (Apos S).card = Δ := Apos_card
  have hAne : (Apos S).Nonempty := by
    rw [← Finset.card_pos, hAcard]; omega
  have hGoodA : Good S ⊆ Apos S := Good_subset_Apos hAne
  have hGoodP : Good S ⊆ Pprime S := Good_subset_Pprime
  have hBadne : ((Pprime S) \ (Good S)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : Pprime S ⊆ Good S := by
      intro x hx
      by_contra hxg
      have hmem : x ∈ (Pprime S) \ (Good S) := Finset.mem_sdiff.mpr ⟨hx, hxg⟩
      rw [hemp] at hmem
      simp at hmem
    have hcard1 := Finset.card_le_card hsub
    have hcard2 := Finset.card_le_card hGoodP
    have hgeq : (Good S).card = (Pprime S).card := by omega
    rw [hPcard] at hgeq
    rcases hg12 with hg1 | hg2
    · rw [hg1] at hgeq; omega
    · rw [hg2] at hgeq; omega
  -- If `Δ ≥ 2`, every bad primitive is small (`< c`).
  have hall_small : 2 ≤ Δ → ∀ h ∈ (Pprime S) \ (Good S), h < S.conductor := by
    intro hΔ2 h hbad
    by_contra hge
    push_neg at hge
    rw [Finset.mem_sdiff] at hbad
    obtain ⟨hhP, hhng⟩ := hbad
    obtain ⟨sh, hshA, hshnu, hshuniq⟩ := bad_unique_unused (S := S) hbadeq hhP hhng
    have hsub : Apos S ⊆ {sh} := by
      intro s hs
      have hnu : (s, h) ∉ Uset S := bad_of_ge_conductor hge hs
      have := hshuniq s hs hnu
      simp [this]
    have hcard : (Apos S).card ≤ 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    rw [hAcard] at hcard
    omega
  -- Case `g = 1`
  have hcase1 : (Good S).card = 1 → 2 ≤ Δ → False := by
    intro hg1 hΔ2
    have hsmall := hall_small hΔ2
    obtain ⟨g, hGood_eq⟩ := Finset.card_eq_one.mp hg1
    have hgG : g ∈ Good S := by rw [hGood_eq]; simp
    have hgA : g ∈ Apos S := hGoodA hgG
    have hE0 : (Uset S).card = (Decomp S).card := by
      have h := hUeq
      rw [hg1] at h
      have hc : Nat.choose 1 2 = 0 := by decide
      rw [hc] at h
      simpa using h
    -- every unused source of a small bad primitive equals `g`
    have hs_eq_g : ∀ h ∈ (Pprime S) \ (Good S), ∀ s ∈ Apos S,
        (s, h) ∉ Uset S → s = g := by
      intro h hbad s hsA hnu
      have hbad' := hbad
      rw [Finset.mem_sdiff] at hbad'
      obtain ⟨hhP, hhng⟩ := hbad'
      obtain ⟨sh, hshA, hshnu, hshuniq⟩ := bad_unique_unused (S := S) hbadeq hhP hhng
      have hhs : s = sh := hshuniq s hsA hnu
      have hshg : sh = g := by
        have hhsmall : h < S.conductor := hsmall h hbad
        have hhA : h ∈ Apos S := Pprime_mem_Apos_of_lt_conductor hhP hhsmall
        have hh_g_used : (h, g) ∈ Uset S := Good_used hgG hhA
        by_contra hne
        have hg_h_used : (g, h) ∈ Uset S := by
          by_contra hg_h_nu
          exact hne (hshuniq g hgA hg_h_nu).symm
        have hpairne : (h, g) ≠ (g, h) := by
          intro heq
          have hhg : h = g := congrArg Prod.fst heq
          exact hhng (by rw [hGood_eq, hhg]; simp)
        have hcoll := eq_of_mem_Uset_of_sum_eq_of_excess_zero (S := S) hE0
          hh_g_used hg_h_used (by omega)
        exact hpairne hcoll
      exact hhs.trans hshg
    -- at most one bad primitive
    have hBad_le : ((Pprime S) \ (Good S)).card ≤ 1 := by
      by_contra hgt
      have h2 : 1 < ((Pprime S) \ (Good S)).card := by omega
      obtain ⟨h1, h1bad, h2', h2bad, h12⟩ := Finset.one_lt_card.mp h2
      have h1small : h1 < S.conductor := hsmall h1 h1bad
      have h2small : h2' < S.conductor := hsmall h2' h2bad
      have h1P : h1 ∈ Pprime S := (Finset.mem_sdiff.mp h1bad).1
      have h2P : h2' ∈ Pprime S := (Finset.mem_sdiff.mp h2bad).1
      have h1A : h1 ∈ Apos S := Pprime_mem_Apos_of_lt_conductor h1P h1small
      have h2A : h2' ∈ Apos S := Pprime_mem_Apos_of_lt_conductor h2P h2small
      have h2ne_g : h2' ≠ g := by
        intro heq
        exact (Finset.mem_sdiff.mp h2bad).2 (by rw [hGood_eq, heq]; simp)
      have h1ne_g : h1 ≠ g := by
        intro heq
        exact (Finset.mem_sdiff.mp h1bad).2 (by rw [hGood_eq, heq]; simp)
      have hp21_used : (h2', h1) ∈ Uset S := by
        by_contra hnu
        exact h2ne_g (hs_eq_g h1 h1bad h2' h2A hnu)
      have hp12_used : (h1, h2') ∈ Uset S := by
        by_contra hnu
        exact h1ne_g (hs_eq_g h2' h2bad h1 h1A hnu)
      have hpairne : (h2', h1) ≠ (h1, h2') := by
        intro heq
        have : h2' = h1 := congrArg Prod.fst heq
        exact h12 this.symm
      have hcoll := eq_of_mem_Uset_of_sum_eq_of_excess_zero (S := S) hE0
        hp21_used hp12_used (by omega)
      exact hpairne hcoll
    have hPle : (Pprime S).card ≤ 2 := by
      have hcard := Finset.card_sdiff_of_subset (s := Good S) (t := Pprime S) hGoodP
      rw [hg1] at hcard
      omega
    rw [hPcard] at hPle
    omega
  -- Case `g = 2`
  have hcase2 : (Good S).card = 2 → 2 ≤ Δ → False := by
    intro hg2 hΔ2
    have hsmall := hall_small hΔ2
    obtain ⟨g1, g2, hg12eq, hGood_eq⟩ := Finset.card_eq_two.mp hg2
    have hE1 : (Uset S).card = (Decomp S).card + 1 := by
      have h := hUeq
      rw [hg2] at h
      have hc : Nat.choose 2 2 = 1 := by decide
      rw [hc] at h
      exact h
    have hg1G : g1 ∈ Good S := by rw [hGood_eq]; simp
    have hg2G : g2 ∈ Good S := by rw [hGood_eq]; simp
    have hg1A : g1 ∈ Apos S := hGoodA hg1G
    have hg2A : g2 ∈ Apos S := hGoodA hg2G
    have hBad_empty : (Pprime S) \ (Good S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro h hbad
      rw [Finset.mem_sdiff] at hbad
      obtain ⟨hhP, hhng⟩ := hbad
      have hbadmem : h ∈ (Pprime S) \ (Good S) := Finset.mem_sdiff.mpr ⟨hhP, hhng⟩
      have hhsmall : h < S.conductor := hsmall h hbadmem
      have hhA : h ∈ Apos S := Pprime_mem_Apos_of_lt_conductor hhP hhsmall
      obtain ⟨sh, hshA, hshnu, hshuniq⟩ := bad_unique_unused (S := S) hbadeq hhP hhng
      have hnotboth : ∀ gi : ℕ, gi ∈ Good S → gi ∈ Apos S → h ≠ gi →
          ¬ ((h, gi) ∈ Uset S ∧ (gi, h) ∈ Uset S) := by
        intro gi hgiG hgiA hhne hboth
        obtain ⟨a, b, hab, hGeq, hsum_ab⟩ :=
          collision_eq_good_sum_of_excess_one (S := S) hAne
            ⟨g1, g2, hg12eq, hGood_eq⟩ hE1 hboth.1 hboth.2
            (by intro heq; exact hhne (congrArg Prod.fst heq)) (by omega)
        have hgi_cases : gi = g1 ∨ gi = g2 := by
          have := hgiG
          rw [hGood_eq] at this
          simpa using this
        have hset : ({a, b} : Finset ℕ) = {g1, g2} := by rw [← hGeq, hGood_eq]
        have hasum : a + b = g1 + g2 := by
          have hmem_a : a ∈ ({g1, g2} : Finset ℕ) := by
            rw [← hset]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem_a
          have hmem_b : b ∈ ({g1, g2} : Finset ℕ) := by
            rw [← hset]; simp
          rw [Finset.mem_insert, Finset.mem_singleton] at hmem_b
          rcases hmem_a with ha | ha <;> rcases hmem_b with hb | hb
          · exact absurd (ha.trans hb.symm) hab
          · omega
          · omega
          · exact absurd (ha.trans hb.symm) hab
        rcases hgi_cases with hg | hg
        · have hh_eq : h = g2 := by omega
          exact hhng (by rw [hGood_eq, hh_eq]; simp)
        · have hh_eq : h = g1 := by omega
          exact hhng (by rw [hGood_eq, hh_eq]; simp)
      -- one of `g1, g2` differs from `sh`
      have hdiff : g1 ≠ sh ∨ g2 ≠ sh := by
        by_contra hcon
        push_neg at hcon
        exact hg12eq (hcon.1.trans hcon.2.symm)
      rcases hdiff with hd | hd
      · have hused1 : (h, g1) ∈ Uset S := Good_used hg1G hhA
        have hused2 : (g1, h) ∈ Uset S := by
          by_contra hnu
          exact hd (hshuniq g1 hg1A hnu)
        exact hnotboth g1 hg1G hg1A (by
          intro heq
          exact (Finset.mem_sdiff.mp hbadmem).2 (by rw [hGood_eq, heq]; simp))
          ⟨hused1, hused2⟩
      · have hused1 : (h, g2) ∈ Uset S := Good_used hg2G hhA
        have hused2 : (g2, h) ∈ Uset S := by
          by_contra hnu
          exact hd (hshuniq g2 hg2A hnu)
        exact hnotboth g2 hg2G hg2A (by
          intro heq
          exact (Finset.mem_sdiff.mp hbadmem).2 (by rw [hGood_eq, heq]; simp))
          ⟨hused1, hused2⟩
    rw [hBad_empty] at hBadne
    simp at hBadne
  -- conclude Δ = 1
  have hΔ1 : Δ = 1 := by
    by_contra hne
    have hΔ2 : 2 ≤ Δ := by omega
    rcases hg12 with hg1 | hg2
    · exact hcase1 hg1 hΔ2
    · exact hcase2 hg2 hΔ2
  refine ⟨by simpa [Δ] using hΔ1, ?_⟩
  have hD : m - e = 1 := by
    rw [hΔ1] at hEq
    omega
  simpa [m, e] using hD

/-- Equality in Theorem 6.1 for `e ≥ 4`: `D = (e-1)Δ-(e-2)` iff
`Δ = 1` and `D = 1`. -/
theorem conj4_equality_iff_ge4 (S : NS) (he4 : 4 ≤ S.embeddingDim)
    (hem : S.embeddingDim < S.mult) (hΔ : 1 ≤ S.L.card - S.q) :
    (S.mult - S.embeddingDim =
        (S.L.card - S.q) * (S.embeddingDim - 1) - (S.embeddingDim - 2)) ↔
      (S.L.card - S.q = 1 ∧ S.mult - S.embeddingDim = 1) := by
  constructor
  · exact conj4_equality_ge4 S he4 hem hΔ
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    omega

end Conj4
end NumericalSemigroup
