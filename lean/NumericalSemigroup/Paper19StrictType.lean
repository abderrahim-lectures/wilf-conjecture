import NumericalSemigroup.Paper19Slack

/-!
# Strict type bound `t ≤ (e-2)τ` via unused slots

Formalizes Theorem 28 of `results/graph-type.md` (the unused-column
refinement `t ≤ (e-2)τ + 1 - u(τ-1)`) and deduces the strict bound
`t ≤ (e-2)τ` for `4 ≤ e < m`, `τ ≥ 2` (Theorem 3.1 of
`results/graph-type-2.md`, `e ≥ 4` part).
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

open Section5

variable {S : NS}

/-- `u = #{g_i : i ≥ 3, g_i - m ∈ PF(S)}` counted inside `Q = P \ {m, g_2}`. -/
noncomputable def uCount (S : NS) : ℕ :=
  (S.primQ.filter (fun p => p - S.mult ∈ S.PF)).card

lemma card_Q_eq (hne : (S.primitives.erase S.mult).Nonempty) :
    S.primQ.card = S.embeddingDim - 2 := S.card_primQ hne

lemma Q_primitive_ge (hne : (S.primitives.erase S.mult).Nonempty)
    {p : ℕ} (hp : p ∈ S.primQ) : S.mult ≤ p := by
  have hpPrim : p ∈ S.primitives := ((S.mem_primQ hne).1 hp).1
  have hpS : p ∈ S := ((S.mem_primitives).1 hpPrim).1
  have hppos : 0 < p := ((S.mem_primitives).1 hpPrim).2.1
  exact S.mult_le hpS hppos

lemma Q_primitive_ne_mult (hne : (S.primitives.erase S.mult).Nonempty)
    {p : ℕ} (hp : p ∈ S.primQ) : p ≠ S.mult := ((S.mem_primQ hne).1 hp).2.1

lemma embeddingDim_ge_two (hne : (S.primitives.erase S.mult).Nonempty) :
    2 ≤ S.embeddingDim := by
  classical
  have hm := S.mult_mem_primitives
  have hg := S.secondGen_mem_erase hne
  have hgmem : S.secondGen ∈ S.primitives := (Finset.mem_erase.mp hg).2
  have hgne : S.secondGen ≠ S.mult := (Finset.mem_erase.mp hg).1
  have hsub : ({S.mult, S.secondGen} : Finset ℕ) ⊆ S.primitives := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hm
    · exact hgmem
  have hcard := Finset.card_le_card hsub
  have hpair : ({S.mult, S.secondGen} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair]
    exact hgne.symm
  rw [hpair] at hcard
  unfold embeddingDim
  exact hcard

/-- The unused slots inside `Aaux × Q`. -/
noncomputable def unusedSlots (S : NS) : Finset (ℕ × ℕ) := by
  classical
  exact (S.Aaux ×ˢ S.primQ) \
    ((S.PF.filter (fun f => ¬ S.IsExceptionalPF f)).biUnion S.phi)

/-- Column lower bound: for `p ∈ Q`, the number of unused slots in column `p`
is at least `τ` if `p - m ∈ PF`, and at least `1` otherwise. -/
lemma column_unused_ge (hne : (S.primitives.erase S.mult).Nonempty)
    {p : ℕ} (hpQ : p ∈ S.primQ) :
    (if p - S.mult ∈ S.PF then (S.tau : ℤ) else 1) ≤
      (((S.unusedSlots).filter (fun x => x.2 = p)).card : ℤ) := by
  classical
  by_cases hPF : p - S.mult ∈ S.PF
  · -- `p - m ∈ PF`: every `(a,p)` with `a ∈ Aaux \ {0}` is unused.
    simp only [hPF, if_true]
    have hsub : ((S.Aaux.erase 0).image (fun a => (a, p))) ⊆
        S.unusedSlots.filter (fun x => x.2 = p) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter]
      constructor
      · rw [unusedSlots, Finset.mem_sdiff]
        constructor
        · rw [Finset.mem_product]
          exact ⟨(Finset.mem_erase.mp ha).2, hpQ⟩
        · intro hused
          rcases Finset.mem_biUnion.mp hused with ⟨f, hfD0, hphi⟩
          rw [Finset.mem_filter] at hfD0
          have hfPF : f ∈ S.PF := hfD0.1
          have hphi' := (S.mem_phi).1 hphi
          have haux : a ∈ S.Aaux := (Finset.mem_erase.mp ha).2
          have hane : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have haL : a ∈ S.L := (S.mem_Aaux).1 haux |>.1
          have haS : a ∈ S := (S.mem_L).1 haL |>.1
          have hapos : 0 < a := by
            by_contra h
            exact hane (by omega)
          have hpge : S.mult ≤ p := S.Q_primitive_ge hne hpQ
          have hpne : p ≠ S.mult := S.Q_primitive_ne_mult hne hpQ
          have heq : a + (p - S.mult) = f := by
            have := hphi'.2.2
            omega
          have hmem : a + (p - S.mult) ∈ S := by
            have hpf := (S.mem_PF).1 hPF
            have := hpf.2 a haS hapos
            simpa [Nat.add_comm] using this
          rw [heq] at hmem
          exact ((S.mem_PF).1 hfPF).1 hmem
      · simp
    have himgcard : ((S.Aaux.erase 0).image (fun a => (a, p))).card = (S.Aaux.erase 0).card := by
      apply Finset.card_image_of_injective
      intro a b hab
      exact congrArg Prod.fst hab
    have herase : (S.Aaux.erase 0).card = S.tau := by
      rw [Finset.card_erase_of_mem S.zero_mem_Aaux, S.card_Aaux]
      have := S.q_pos
      have := S.q_le_card_L
      unfold tau
      omega
    calc (S.tau : ℤ) = ((S.Aaux.erase 0).card : ℤ) := by rw [herase]
      _ = (((S.Aaux.erase 0).image (fun a => (a, p))).card : ℤ) := by rw [himgcard]
      _ ≤ (((S.unusedSlots).filter (fun x => x.2 = p)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card hsub
  · -- `p - m ∉ PF`: the slot `(0,p)` is unused.
    simp only [hPF, if_false]
    have hmem0 : (0, p) ∈ S.unusedSlots.filter (fun x => x.2 = p) := by
      rw [Finset.mem_filter]
      constructor
      · rw [unusedSlots, Finset.mem_sdiff]
        constructor
        · rw [Finset.mem_product]
          exact ⟨S.zero_mem_Aaux, hpQ⟩
        · intro hused
          rcases Finset.mem_biUnion.mp hused with ⟨f, hfD0, hphi⟩
          rw [Finset.mem_filter] at hfD0
          have hfPF : f ∈ S.PF := hfD0.1
          have hphi' := (S.mem_phi).1 hphi
          have hpge : S.mult ≤ p := S.Q_primitive_ge hne hpQ
          have hpne : p ≠ S.mult := S.Q_primitive_ne_mult hne hpQ
          have heq : f = p - S.mult := by
            have := hphi'.2.2
            omega
          exact hPF (heq ▸ hfPF)
      · rfl
    have hpos : 0 < (S.unusedSlots.filter (fun x => x.2 = p)).card :=
      Finset.card_pos.mpr ⟨(0, p), hmem0⟩
    omega

/-- Column-sum lower bound for unused slots. -/
lemma card_unusedSlots_ge (hne : (S.primitives.erase S.mult).Nonempty) :
    ((S.embeddingDim : ℤ) - 2) + (S.uCount : ℤ) * ((S.tau : ℤ) - 1) ≤
      (S.unusedSlots.card : ℤ) := by
  classical
  have hmaps : (↑S.unusedSlots : Set (ℕ × ℕ)).MapsTo (fun x : ℕ × ℕ => x.2) (↑S.primQ : Set ℕ) := by
    intro x hx
    rw [Finset.mem_coe, unusedSlots, Finset.mem_sdiff, Finset.mem_product] at hx
    exact hx.1.2
  have hcard := Finset.card_eq_sum_card_fiberwise (s := S.unusedSlots) (t := S.primQ)
    (f := fun x : ℕ × ℕ => x.2) hmaps
  have hcardZ : (S.unusedSlots.card : ℤ) =
      ∑ p ∈ S.primQ, (((S.unusedSlots.filter (fun x => x.2 = p)).card : ℤ)) := by
    rw [hcard]
    push_cast
    rfl
  have hterm : ∀ p ∈ S.primQ,
      (1 : ℤ) + (if p - S.mult ∈ S.PF then ((S.tau : ℤ) - 1) else 0) ≤
        (if p - S.mult ∈ S.PF then (S.tau : ℤ) else 1) := by
    intro p hp
    by_cases h : p - S.mult ∈ S.PF <;> simp [h]
  have hsum_term := Finset.sum_le_sum hterm
  have hsum_col : ∑ p ∈ S.primQ,
      (if p - S.mult ∈ S.PF then (S.tau : ℤ) else 1) ≤
        ∑ p ∈ S.primQ, (((S.unusedSlots.filter (fun x => x.2 = p)).card : ℤ)) :=
    Finset.sum_le_sum (fun p hp => column_unused_ge hne hp)
  have hsum_lhs : ∑ p ∈ S.primQ,
      ((1 : ℤ) + (if p - S.mult ∈ S.PF then ((S.tau : ℤ) - 1) else 0))
      = (S.primQ.card : ℤ) + (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p ∈ S.primQ, (1 : ℤ) = (S.primQ.card : ℤ) := by simp
    have h2 : ∑ p ∈ S.primQ, (if p - S.mult ∈ S.PF then ((S.tau : ℤ) - 1) else 0)
        = (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      unfold uCount
      simp [mul_comm]
    rw [h1, h2]
  have he3 : 2 ≤ S.embeddingDim := S.embeddingDim_ge_two hne
  have hcast : ((S.primQ.card : ℤ)) = (S.embeddingDim : ℤ) - 2 := by
    rw [S.card_Q_eq hne]
    omega
  calc ((S.embeddingDim : ℤ) - 2) + (S.uCount : ℤ) * ((S.tau : ℤ) - 1)
      = (S.primQ.card : ℤ) + (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by rw [hcast]
    _ = ∑ p ∈ S.primQ,
        ((1 : ℤ) + (if p - S.mult ∈ S.PF then ((S.tau : ℤ) - 1) else 0)) := by rw [hsum_lhs]
    _ ≤ ∑ p ∈ S.primQ, (if p - S.mult ∈ S.PF then (S.tau : ℤ) else 1) := hsum_term
    _ ≤ ∑ p ∈ S.primQ, (((S.unusedSlots.filter (fun x => x.2 = p)).card : ℤ)) := hsum_col
    _ = (S.unusedSlots.card : ℤ) := by rw [hcardZ]


/-- **Theorem 28 (unused-slot refinement)**:
`t ≤ (e-2)τ + 1 - u(τ-1)`, where `u = #{g_i : i ≥ 3, g_i - m ∈ PF(S)}`. -/
theorem type_le_e_minus_two_mul_tau_add_one_sub_u
    (he3 : 3 ≤ S.embeddingDim) :
    (S.type : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1
      - (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by
  classical
  have hne : (S.primitives.erase S.mult).Nonempty :=
    S.erase_mult_nonempty_of_embeddingDim_ge_two (by omega)
  let D0 := S.PF.filter (fun f => ¬ S.IsExceptionalPF f)
  let E := S.PF.filter S.IsExceptionalPF
  have hD0disj : (↑D0 : Set ℕ).PairwiseDisjoint S.phi := by
    intro f hf f' hf' hne'
    exact S.phi_disjoint hne'
  have hD0_nonempty : ∀ f ∈ D0, 1 ≤ (S.phi f).card := by
    intro f hf
    rw [Finset.mem_filter] at hf
    exact Finset.card_pos.mpr (S.phi_nonempty hne hf.1 hf.2)
  have hD0_le_union : D0.card ≤ (D0.biUnion S.phi).card := by
    rw [Finset.card_biUnion hD0disj]
    calc D0.card = ∑ f ∈ D0, 1 := by simp
      _ ≤ ∑ f ∈ D0, (S.phi f).card := Finset.sum_le_sum hD0_nonempty
  have hused_sub : D0.biUnion S.phi ⊆ S.Aaux ×ˢ S.primQ := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨f, hf, hxf⟩ := hx
    have h := (S.mem_phi).1 hxf
    exact Finset.mem_product.2 ⟨h.1, h.2.1⟩
  -- partition of the slot product into used and unused
  have hsubcast : ((S.unusedSlots.card : ℕ) : ℤ) =
      (((S.Aaux ×ˢ S.primQ).card : ℕ) : ℤ) - ((D0.biUnion S.phi).card : ℤ) := by
    have hcard := Finset.card_sdiff_of_subset hused_sub
    have hle := Finset.card_le_card hused_sub
    have hcard' : S.unusedSlots.card =
        (S.Aaux ×ˢ S.primQ).card - (D0.biUnion S.phi).card := by
      simpa [unusedSlots, D0] using hcard
    rw [hcard', Nat.cast_sub hle]
  have hprod : (((S.Aaux ×ˢ S.primQ).card : ℕ) : ℤ) =
      ((S.tau : ℤ) + 1) * ((S.embeddingDim : ℤ) - 2) := by
    rw [Finset.card_product, S.card_Aaux, S.card_primQ hne]
    have he2 : ((S.embeddingDim - 2 : ℕ) : ℤ) = (S.embeddingDim : ℤ) - 2 := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, he2]
  have hunused_ge := S.card_unusedSlots_ge hne
  have hused_le : (((D0.biUnion S.phi).card : ℕ) : ℤ) ≤
      (S.tau : ℤ) * ((S.embeddingDim : ℤ) - 2)
        - (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by
    linarith
  have hD0_le_used : (D0.card : ℤ) ≤ ((D0.biUnion S.phi).card : ℤ) := by
    exact_mod_cast hD0_le_union
  have hE_le_one : E.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f hf f' hf'
    rw [Finset.mem_filter] at hf hf'
    exact S.exceptional_unique hne hf.2 hf'.2
  have htype_split : S.type = E.card + D0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S.PF) (p := S.IsExceptionalPF)
    have h' : E.card + D0.card = S.PF.card := by
      simpa [E, D0] using h
    exact h'.symm
  have hE_le_oneZ : (E.card : ℤ) ≤ 1 := by exact_mod_cast hE_le_one
  calc (S.type : ℤ) = (E.card : ℤ) + (D0.card : ℤ) := by
        rw [htype_split]; push_cast; ring
    _ ≤ 1 + ((D0.biUnion S.phi).card : ℤ) := by linarith
    _ ≤ 1 + ((S.tau : ℤ) * ((S.embeddingDim : ℤ) - 2)
          - (S.uCount : ℤ) * ((S.tau : ℤ) - 1)) := by linarith
    _ = ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1
          - (S.uCount : ℤ) * ((S.tau : ℤ) - 1) := by ring



/-- If `τ > 0`, then the second generator `g_2` lies below the conductor.
Indeed, if `g_2 ≥ c`, every element of `L` is a multiple of `m`, so `L`
has exactly `q` elements and `τ = 0`. -/
lemma secondGen_lt_conductor_of_tau_pos (he3 : 3 ≤ S.embeddingDim)
    (hτ : 1 ≤ S.tau) : S.secondGen < S.conductor := by
  classical
  have hne : (S.primitives.erase S.mult).Nonempty :=
    S.erase_mult_nonempty_of_embeddingDim_ge_two (by omega)
  by_contra hlt
  have hge : S.conductor ≤ S.secondGen := Nat.le_of_not_gt hlt
  let M : Finset ℕ := (Finset.range S.q).image (fun i => i * S.mult)
  have hMsub : M ⊆ S.L := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact S.mul_mult_mem_L (Finset.mem_range.mp hi)
  have hMcard : M.card = S.q := by
    dsimp [M]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range S.q
    · intro i j hij
      exact Nat.mul_right_cancel S.mult_pos hij
  have hLsub : S.L ⊆ M := by
    intro x hx
    rw [mem_L] at hx
    obtain ⟨hxS, hxc⟩ := hx
    by_cases hx0 : x = 0
    · subst hx0
      apply Finset.mem_image.mpr
      exact ⟨0, Finset.mem_range.mpr S.q_pos, by simp⟩
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      obtain ⟨l, hlprim, hlsum⟩ := exists_list_primitives S hxS
      have hall : ∀ p ∈ l, p = S.mult := by
        intro p hp
        have hpPrim : S.IsPrimitive p := hlprim p hp
        by_contra hpm
        have hpMemPrim : p ∈ S.primitives := (S.mem_primitives).2 hpPrim
        have hpne : p ≠ S.mult := hpm
        have hpge : S.secondGen ≤ p := S.le_secondGen hne hpMemPrim hpne
        have hsum := sum_eq_add_sum_erase l p hp
        have hle : p ≤ x := by
          rw [← hlsum, hsum]
          omega
        omega
      have hsum_mul_all : ∀ l : List ℕ, (∀ p ∈ l, p = S.mult) →
          l.sum = l.length * S.mult := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
            have ha : a = S.mult := hl a (by simp)
            have ht : ∀ p ∈ t, p = S.mult := by
              intro p hp; exact hl p (by simp [hp])
            have ih' := iht ht
            simp only [List.sum_cons, List.length_cons, ha, ih']
            rw [Nat.add_mul, one_mul]
            omega
      have hsum_mul : l.sum = l.length * S.mult := hsum_mul_all l hall
      have hklt : l.length < S.q := by
        have hc := S.conductor_eq_q_mul_sub_rho
        have hrho := S.rho_lt_mult
        have hxm : x = l.length * S.mult := by rw [← hlsum, hsum_mul]
        by_contra hgek
        have h1 : S.q * S.mult ≤ l.length * S.mult :=
          Nat.mul_le_mul_right S.mult (Nat.le_of_not_gt hgek)
        omega
      apply Finset.mem_image.mpr
      exact ⟨l.length, Finset.mem_range.mpr hklt, by rw [← hsum_mul, hlsum]⟩
  have hLeq : S.L = M := Finset.Subset.antisymm hLsub hMsub
  have htau : S.tau = 0 := by
    unfold tau
    rw [hLeq, hMcard]
    omega
  omega

/-- The second generator `g_2` is not a multiple of `m`. -/
lemma secondGen_not_mul_mult (he3 : 3 ≤ S.embeddingDim) :
    ∀ i : ℕ, 1 ≤ i → i * S.mult ≠ S.secondGen := by
  intro i hi hEq
  have hne : (S.primitives.erase S.mult).Nonempty :=
    S.erase_mult_nonempty_of_embeddingDim_ge_two (by omega)
  have hgprim : S.IsPrimitive S.secondGen := S.secondGen_primitive hne
  have hgne : S.secondGen ≠ S.mult := S.secondGen_ne_mult hne
  have hlt : S.mult < S.secondGen := S.mult_lt_secondGen hne
  have hi2 : 2 ≤ i := by
    by_contra h
    have hi1 : i = 1 := by omega
    rw [hi1, one_mul] at hEq
    exact hgne hEq.symm
  have hdecomp : S.secondGen = S.mult + (i - 1) * S.mult := by
    have hieq : i = (i - 1) + 1 := by omega
    nth_rewrite 1 [hieq] at hEq
    rw [Nat.add_mul, one_mul] at hEq
    omega
  have hmem1 : S.mult ∈ S := S.mult_mem
  have hmem2 : (i - 1) * S.mult ∈ S := S.mul_mult_mem (i - 1)
  have hpos1 : 0 < S.mult := S.mult_pos
  have hpos2 : 0 < (i - 1) * S.mult := Nat.mul_pos (by omega) S.mult_pos
  exact hgprim.2.2 S.mult ((i - 1) * S.mult) hmem1 hmem2 hpos1 hpos2 hdecomp



/-- A primitive generator different from `m` is not a positive multiple `i m`
with `1 ≤ i < q`. -/
lemma primitive_not_mem_multsPos {p : ℕ} (hp : S.IsPrimitive p) (hpne : p ≠ S.mult) :
    p ∉ S.multsPos := by
  intro hmem
  rw [mem_multsPos] at hmem
  rcases hmem with ⟨i, hi1, hiq, heq⟩
  by_cases hi1eq : i = 1
  · subst hi1eq
    simp at heq
    exact hpne heq.symm
  · have hi2 : 2 ≤ i := by omega
    have hdecomp : p = S.mult + (i - 1) * S.mult := by
      rw [← heq]
      have hieq : i = (i - 1) + 1 := by omega
      nth_rewrite 1 [hieq]
      rw [Nat.add_mul, one_mul]
      omega
    exact hp.2.2 S.mult ((i - 1) * S.mult) S.mult_mem (S.mul_mult_mem (i - 1))
      S.mult_pos (Nat.mul_pos (by omega) S.mult_pos) hdecomp

/-- If `τ ≥ 1`, then `g_2 ∈ Aaux \ {0}`. -/
lemma secondGen_mem_Aaux (he3 : 3 ≤ S.embeddingDim) (hτ : 1 ≤ S.tau) :
    S.secondGen ∈ S.Aaux ∧ S.secondGen ≠ 0 := by
  have hne : (S.primitives.erase S.mult).Nonempty :=
    S.erase_mult_nonempty_of_embeddingDim_ge_two (by omega)
  have hlt : S.secondGen < S.conductor := S.secondGen_lt_conductor_of_tau_pos he3 hτ
  have hmemL : S.secondGen ∈ S.L := S.secondGen_mem_L hne hlt
  have hprim : S.IsPrimitive S.secondGen := S.secondGen_primitive hne
  have hpne : S.secondGen ≠ S.mult := S.secondGen_ne_mult hne
  have hnotmul : S.secondGen ∉ S.multsPos :=
    S.primitive_not_mem_multsPos hprim hpne
  refine ⟨?_, S.primitive_ne_zero hprim⟩
  rw [S.mem_Aaux]
  exact ⟨hmemL, hnotmul⟩



/-- **Strict type bound for `e ≥ 4`** (Theorem 3.1 of `results/graph-type-2.md`):
if `4 ≤ e < m` and `τ = |L| - q ≥ 2`, then `t ≤ (e-2)τ`. -/
theorem type_le_e_minus_two_mul_tau_of_ge_four
    (he4 : 4 ≤ S.embeddingDim) (_hem : S.embeddingDim < S.mult) (hτ : 2 ≤ S.tau) :
    (S.type : ℤ) ≤ ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) := by
  classical
  have he3 : 3 ≤ S.embeddingDim := by omega
  have hne : (S.primitives.erase S.mult).Nonempty :=
    S.erase_mult_nonempty_of_embeddingDim_ge_two (by omega)
  let D0 := S.PF.filter (fun f => ¬ S.IsExceptionalPF f)
  let E := S.PF.filter S.IsExceptionalPF
  have hD0disj : (↑D0 : Set ℕ).PairwiseDisjoint S.phi := by
    intro f hf f' hf' hne'
    exact S.phi_disjoint hne'
  have hD0_nonempty : ∀ f ∈ D0, 1 ≤ (S.phi f).card := by
    intro f hf
    rw [Finset.mem_filter] at hf
    exact Finset.card_pos.mpr (S.phi_nonempty hne hf.1 hf.2)
  have hD0_le_union : D0.card ≤ (D0.biUnion S.phi).card := by
    rw [Finset.card_biUnion hD0disj]
    calc D0.card = ∑ f ∈ D0, 1 := by simp
      _ ≤ ∑ f ∈ D0, (S.phi f).card := Finset.sum_le_sum hD0_nonempty
  have hused_sub : D0.biUnion S.phi ⊆ S.Aaux ×ˢ S.primQ := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨f, hf, hxf⟩ := hx
    have h := (S.mem_phi).1 hxf
    exact Finset.mem_product.2 ⟨h.1, h.2.1⟩
  have hsubcast : ((S.unusedSlots.card : ℕ) : ℤ) =
      (((S.Aaux ×ˢ S.primQ).card : ℕ) : ℤ) - ((D0.biUnion S.phi).card : ℤ) := by
    have hcard := Finset.card_sdiff_of_subset hused_sub
    have hle := Finset.card_le_card hused_sub
    have hcard' : S.unusedSlots.card =
        (S.Aaux ×ˢ S.primQ).card - (D0.biUnion S.phi).card := by
      simpa [unusedSlots, D0] using hcard
    rw [hcard', Nat.cast_sub hle]
  have hprod : (((S.Aaux ×ˢ S.primQ).card : ℕ) : ℤ) =
      ((S.tau : ℤ) + 1) * ((S.embeddingDim : ℤ) - 2) := by
    rw [Finset.card_product, S.card_Aaux, S.card_primQ hne]
    have he2 : ((S.embeddingDim - 2 : ℕ) : ℤ) = (S.embeddingDim : ℤ) - 2 := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, he2]
  have hE_le_one : E.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f hf f' hf'
    rw [Finset.mem_filter] at hf hf'
    exact S.exceptional_unique hne hf.2 hf'.2
  have htype_split : S.type = E.card + D0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S.PF) (p := S.IsExceptionalPF)
    have h' : E.card + D0.card = S.PF.card := by
      simpa [E, D0] using h
    exact h'.symm
  have hE_le_oneZ : (E.card : ℤ) ≤ 1 := by exact_mod_cast hE_le_one
  have hD0_le_usedZ : (D0.card : ℤ) ≤ ((D0.biUnion S.phi).card : ℤ) := by
    exact_mod_cast hD0_le_union
  -- contradiction hypothesis
  by_contra hcon
  push Not at hcon
  have hbound := S.type_le_e_minus_two_mul_tau_add_one_sub_u he3
  have hu0 : S.uCount = 0 := by
    have huZ : (0 : ℤ) ≤ (S.uCount : ℤ) := by exact_mod_cast Nat.zero_le _
    have hτ1 : (1 : ℤ) ≤ (S.tau : ℤ) - 1 := by
      have h2 : (2 : ℤ) ≤ (S.tau : ℤ) := by exact_mod_cast hτ
      linarith
    have hmul : (S.uCount : ℤ) * ((S.tau : ℤ) - 1) ≤ 0 := by linarith
    have hnonpos : (S.uCount : ℤ) ≤ 0 := by
      by_contra hpos
      have hpos' : 0 < (S.uCount : ℤ) := by linarith
      have hprodpos : 0 < (S.uCount : ℤ) * ((S.tau : ℤ) - 1) :=
        mul_pos hpos' (by linarith)
      linarith
    have hzero : (S.uCount : ℤ) = 0 := by linarith
    exact_mod_cast hzero
  have htype_eq : (S.type : ℤ) = ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) + 1 := by
    rw [hu0] at hbound
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hbound
    linarith
  have hunused_ge := S.card_unusedSlots_ge hne
  rw [hu0] at hunused_ge
  simp only [Nat.cast_zero, zero_mul, add_zero] at hunused_ge
  have hused_leZ : ((D0.biUnion S.phi).card : ℤ) ≤
      (S.tau : ℤ) * ((S.embeddingDim : ℤ) - 2) := by
    linarith
  have hsum_eq : (S.type : ℤ) = (E.card : ℤ) + (D0.card : ℤ) := by
    rw [htype_split]; push_cast; ring
  have hE_eq : (E.card : ℤ) = 1 := by linarith
  have hD0_eq_usedZ : (D0.card : ℤ) = ((D0.biUnion S.phi).card : ℤ) := by linarith
  have hused_eqZ : ((D0.biUnion S.phi).card : ℤ) =
      (S.tau : ℤ) * ((S.embeddingDim : ℤ) - 2) := by linarith
  have hD0_eq_used : D0.card = (D0.biUnion S.phi).card := by exact_mod_cast hD0_eq_usedZ
  -- every φ(f), f ∈ D0, is a singleton
  have hsum_phi : ∑ f ∈ D0, (S.phi f).card = D0.card := by
    rw [← Finset.card_biUnion hD0disj]
    exact hD0_eq_used.symm
  have hphi_one : ∀ f ∈ D0, (S.phi f).card = 1 := by
    intro f hf
    have hnonneg : ∀ g ∈ D0, (0 : ℕ) ≤ (S.phi g).card - 1 := by
      intro g hg
      have := hD0_nonempty g hg
      omega
    have hzero : ∑ g ∈ D0, ((S.phi g).card - 1) = 0 := by
      have hadd : (∑ g ∈ D0, ((S.phi g).card - 1)) + D0.card = D0.card := by
        calc (∑ g ∈ D0, ((S.phi g).card - 1)) + D0.card
            = (∑ g ∈ D0, ((S.phi g).card - 1)) + (∑ g ∈ D0, (1 : ℕ)) := by simp
          _ = ∑ g ∈ D0, (((S.phi g).card - 1) + 1) := by
              rw [Finset.sum_add_distrib]
          _ = ∑ g ∈ D0, (S.phi g).card := by
              apply Finset.sum_congr rfl
              intro g hg
              have := hD0_nonempty g hg
              omega
          _ = D0.card := hsum_phi
      omega
    have hfzero : (S.phi f).card - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero f hf
    have hge := hD0_nonempty f hf
    omega
  -- unused slots equal the `(0,p)`, `p ∈ Q`
  have hcastQ : ((S.primQ.card : ℤ)) = (S.embeddingDim : ℤ) - 2 := by
    rw [S.card_Q_eq hne]
    omega
  have hunused_eq_cardQ : S.unusedSlots.card = S.primQ.card := by
    have hunusedZ : (S.unusedSlots.card : ℤ) = (S.primQ.card : ℤ) := by linarith
    exact_mod_cast hunusedZ
  have hZsub : S.primQ.image (fun p => (0, p)) ⊆ S.unusedSlots := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hpQ, rfl⟩
    have hpnot : p - S.mult ∉ S.PF := by
      intro hmem
      have hmemf : p ∈ S.primQ.filter (fun p => p - S.mult ∈ S.PF) :=
        Finset.mem_filter.mpr ⟨hpQ, hmem⟩
      have hpos : 0 < S.uCount := Finset.card_pos.mpr ⟨p, hmemf⟩
      omega
    rw [unusedSlots, Finset.mem_sdiff]
    constructor
    · exact Finset.mem_product.mpr ⟨S.zero_mem_Aaux, hpQ⟩
    · intro hused
      rcases Finset.mem_biUnion.mp hused with ⟨f, hfD0, hphi⟩
      have hfPF : f ∈ S.PF := (Finset.mem_filter.mp hfD0).1
      have hphi' := (S.mem_phi).1 hphi
      have hpge := S.Q_primitive_ge hne hpQ
      have hpne := S.Q_primitive_ne_mult hne hpQ
      have heq : f = p - S.mult := by
        have := hphi'.2.2
        omega
      exact hpnot (heq ▸ hfPF)
  have hZcard : (S.primQ.image (fun p => (0, p))).card = S.primQ.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact congrArg Prod.snd hab
  have hunused_eq_Z : S.unusedSlots = S.primQ.image (fun p => (0, p)) := by
    have hEq : S.primQ.image (fun p => (0, p)) = S.unusedSlots :=
      Finset.eq_of_subset_of_card_le hZsub (by rw [hZcard, hunused_eq_cardQ])
    exact hEq.symm
  have slot_used : ∀ a p : ℕ, a ∈ S.Aaux → p ∈ S.primQ → a ≠ 0 →
      ∃ f ∈ D0, (a, p) ∈ S.phi f := by
    intro a p ha hp hane
    have hmemprod : (a, p) ∈ S.Aaux ×ˢ S.primQ := Finset.mem_product.mpr ⟨ha, hp⟩
    have hnotunused : (a, p) ∉ S.unusedSlots := by
      rw [hunused_eq_Z]
      intro hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, hqx⟩
      have hfirst : a = 0 := by
        have := congrArg Prod.fst hqx
        simpa using this.symm
      exact hane hfirst
    have hused : (a, p) ∈ D0.biUnion S.phi := by
      by_contra hnot
      exact hnotunused (Finset.mem_sdiff.mpr ⟨hmemprod, hnot⟩)
    exact Finset.mem_biUnion.mp hused
  have hg2A_pair : S.secondGen ∈ S.Aaux ∧ S.secondGen ≠ 0 :=
    S.secondGen_mem_Aaux he3 (by omega)
  have hg2A : S.secondGen ∈ S.Aaux := hg2A_pair.1
  have hg2ne0 : S.secondGen ≠ 0 := hg2A_pair.2
  have hQsub : ∀ p ∈ S.primQ, p ∈ S.Aaux ∧ p ≠ 0 := by
    intro p hpQ
    have hprim : p ∈ S.primitives := ((S.mem_primQ hne).1 hpQ).1
    have hp_prim : S.IsPrimitive p := (S.mem_primitives).1 hprim
    have hpne_m : p ≠ S.mult := ((S.mem_primQ hne).1 hpQ).2.1
    obtain ⟨f, hfD0, hphi⟩ := slot_used S.secondGen p hg2A hpQ hg2ne0
    have hfPF : f ∈ S.PF := (Finset.mem_filter.mp hfD0).1
    have hphi' := (S.mem_phi).1 hphi
    have hsum : S.secondGen + p = f + S.mult := hphi'.2.2
    have hmaxmem : f + S.mult ∈ S.apery :=
      (isAperyMax_add_mult ((S.mem_PF).1 hfPF)).1
    have hle := S.apery_le_frob_add_mult hmaxmem
    have hg2gt : S.mult < S.secondGen := S.mult_lt_secondGen hne
    have hp_lt_c : p < S.conductor := by
      unfold NS.conductor at hle ⊢
      omega
    have hpL : p ∈ S.L := (S.mem_L).2 ⟨hp_prim.1, hp_lt_c⟩
    have hpnotmul : p ∉ S.multsPos := S.primitive_not_mem_multsPos hp_prim hpne_m
    exact ⟨(S.mem_Aaux).2 ⟨hpL, hpnotmul⟩, S.primitive_ne_zero hp_prim⟩
  have hQcard_ge2 : 2 ≤ S.primQ.card := by
    rw [S.card_Q_eq hne]
    omega
  obtain ⟨p, hpQ, q, hqQ, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.primQ.card)
  have hpA := (hQsub p hpQ).1
  have hp0 := (hQsub p hpQ).2
  have hqA := (hQsub q hqQ).1
  have hq0 := (hQsub q hqQ).2
  obtain ⟨f, hfD0, hphip⟩ := slot_used p q hpA hqQ hp0
  obtain ⟨f', hf'D0, hphiq⟩ := slot_used q p hqA hpQ hq0
  have hfPF : f ∈ S.PF := (Finset.mem_filter.mp hfD0).1
  have hf'PF : f' ∈ S.PF := (Finset.mem_filter.mp hf'D0).1
  have hp1 := (S.mem_phi).1 hphip
  have hq1 := (S.mem_phi).1 hphiq
  have hfeq : f = f' := by
    have h1 := hp1.2.2
    have h2 := hq1.2.2
    omega
  rw [← hfeq] at hphiq
  have hsingle : (S.phi f).card ≤ 1 := le_of_eq (hphi_one f hfD0)
  have hpairEq : (p, q) = (q, p) :=
    Finset.card_le_one.mp hsingle (p, q) hphip (q, p) hphiq
  have hpqeq : p = q := congrArg Prod.fst hpairEq
  exact hpq hpqeq



/-- Natural-number form of the strict type bound for `e ≥ 4`. -/
theorem type_le_e_minus_two_mul_tau_nat
    (he4 : 4 ≤ S.embeddingDim) (hem : S.embeddingDim < S.mult) (hτ : 2 ≤ S.tau) :
    S.type ≤ (S.embeddingDim - 2) * S.tau := by
  have h := S.type_le_e_minus_two_mul_tau_of_ge_four he4 hem hτ
  have hcast : (((S.embeddingDim - 2) * S.tau : ℕ) : ℤ) =
      ((S.embeddingDim : ℤ) - 2) * (S.tau : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ S.embeddingDim)]
    norm_num
  rw [← hcast] at h
  exact_mod_cast h

/-- Equality in the sharpened D'Anna–Moscariello bound `t ≤ (e-2)(τ+1)+1`
in the maximal-embedding-dimension case `e = m ≥ 3` holds iff `τ = 0`. -/
theorem m5_bound_eq_iff_of_embeddingDim_eq_mult
    (he : S.embeddingDim = S.mult) (hm : 3 ≤ S.mult) :
    S.type = (S.embeddingDim - 2) * (S.tau + 1) + 1 ↔ S.tau = 0 := by
  have ht : S.type = S.mult - 1 := (S.type_eq_mult_sub_one_iff).2 he
  constructor
  · intro h
    rw [he, ht] at h
    have h2 : (S.mult - 2) * (S.tau + 1) = S.mult - 2 := by omega
    have hpos : 0 < S.mult - 2 := by omega
    have h3 : (S.mult - 2) * (S.tau + 1) = (S.mult - 2) * 1 := by
      rw [h2, Nat.mul_one]
    have h4 : S.tau + 1 = 1 := Nat.mul_left_cancel hpos h3
    omega
  · intro h
    rw [he, ht, h]
    have := hm
    omega


end NS
end NumericalSemigroup
