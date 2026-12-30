import NumericalSemigroup.Paper19Sumset

/-!
# Type bounds `t ≤ (e-2)τ + 1` and `t ≤ (e-2)τ` (Theorem 27 / Theorem 3.1)

We formalize the injection/unused-slot argument over the project `NS` library.
-/

open scoped BigOperators

namespace NumericalSemigroup
namespace NS

open Section5

variable {S : NS}

/-! ## General helpers -/

lemma mul_mem_of_mem {a : ℕ} (ha : a ∈ S) : ∀ k : ℕ, k * a ∈ S := by
  intro k
  induction k with
  | zero => simpa using (show (0:ℕ) ∈ S from S.zero_mem)
  | succ k ih =>
      rw [Nat.succ_mul]
      exact S.add_mem ih ha

lemma primitive_ge_mult {p : ℕ} (hp : S.IsPrimitive p) : S.mult ≤ p :=
  S.mult_le hp.1 hp.2.1

lemma primitive_ne_zero {p : ℕ} (hp : S.IsPrimitive p) : p ≠ 0 := by
  intro h; subst h; exact Nat.lt_irrefl 0 hp.2.1

/-! ## The second primitive generator `g₂` and the set `Q = P \ {m,g₂}` -/

noncomputable def secondGen (S : NS) : ℕ :=
  if h : (S.primitives.erase S.mult).Nonempty then
    (S.primitives.erase S.mult).min' h
  else 0

lemma secondGen_mem_erase (hne : (S.primitives.erase S.mult).Nonempty) :
    S.secondGen ∈ S.primitives.erase S.mult := by
  unfold secondGen
  rw [dif_pos hne]
  exact Finset.min'_mem _ _

lemma secondGen_primitive (hne : (S.primitives.erase S.mult).Nonempty) :
    S.IsPrimitive S.secondGen := by
  have h := (Finset.mem_erase.1 (S.secondGen_mem_erase hne)).2
  exact (S.mem_primitives).1 h

lemma secondGen_ne_mult (hne : (S.primitives.erase S.mult).Nonempty) :
    S.secondGen ≠ S.mult :=
  (Finset.mem_erase.1 (S.secondGen_mem_erase hne)).1

lemma le_secondGen (hne : (S.primitives.erase S.mult).Nonempty) {p : ℕ}
    (hp : p ∈ S.primitives) (hpne : p ≠ S.mult) : S.secondGen ≤ p := by
  unfold secondGen
  rw [dif_pos hne]
  exact Finset.min'_le _ p (Finset.mem_erase.mpr ⟨hpne, hp⟩)

lemma mult_lt_secondGen (hne : (S.primitives.erase S.mult).Nonempty) :
    S.mult < S.secondGen := by
  have hprim := S.secondGen_primitive hne
  have hne' := S.secondGen_ne_mult hne
  have hle := S.primitive_ge_mult hprim
  omega

lemma secondGen_mem_L (hne : (S.primitives.erase S.mult).Nonempty)
    (hlt : S.secondGen < S.conductor) : S.secondGen ∈ S.L := by
  rw [mem_L]
  exact ⟨(S.secondGen_primitive hne).1, hlt⟩

/-- `Q = P \ {m, g₂}` (valid when `P \ {m}` is nonempty). -/
noncomputable def primQ (S : NS) : Finset ℕ :=
  (S.primitives.erase S.mult).erase S.secondGen

lemma mem_primQ (hne : (S.primitives.erase S.mult).Nonempty) {p : ℕ} :
    p ∈ S.primQ ↔ p ∈ S.primitives ∧ p ≠ S.mult ∧ p ≠ S.secondGen := by
  unfold primQ
  rw [Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨hp2, hpne, hp⟩
    exact ⟨hp, hpne, hp2⟩
  · rintro ⟨hp, hpne, hp2⟩
    exact ⟨hp2, hpne, hp⟩

lemma card_primQ (hne : (S.primitives.erase S.mult).Nonempty) :
    S.primQ.card = S.embeddingDim - 2 := by
  unfold primQ embeddingDim
  have hm := S.mult_mem_primitives
  have hg := S.secondGen_mem_erase hne
  have hcard1 : (S.primitives.erase S.mult).card = S.primitives.card - 1 := by
    rw [Finset.card_erase_of_mem hm]
  have hcard2 : ((S.primitives.erase S.mult).erase S.secondGen).card
      = (S.primitives.erase S.mult).card - 1 := by
    rw [Finset.card_erase_of_mem hg]
  have hpos : 0 < (S.primitives.erase S.mult).card := Finset.card_pos.mpr hne
  omega

/-! ## The set `A = L \ {m,2m,...,(q-1)m}` -/

noncomputable def multsPos (S : NS) : Finset ℕ :=
  (Finset.Ico 1 S.q).image (fun i => i * S.mult)

lemma mem_multsPos {x : ℕ} :
    x ∈ S.multsPos ↔ ∃ i : ℕ, 1 ≤ i ∧ i < S.q ∧ i * S.mult = x := by
  unfold multsPos
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨hi1, hiq⟩, rfl⟩
    exact ⟨i, hi1, hiq, rfl⟩
  · rintro ⟨i, hi1, hiq, rfl⟩
    exact ⟨i, ⟨hi1, hiq⟩, rfl⟩

lemma card_multsPos : S.multsPos.card = S.q - 1 := by
  classical
  unfold multsPos
  have hinj : Function.Injective (fun i : ℕ => i * S.mult) := by
    intro i j hij
    exact Nat.mul_right_cancel S.mult_pos hij
  rw [Finset.card_image_of_injective _ hinj]
  rw [Nat.card_Ico]

lemma multsPos_subset_L : S.multsPos ⊆ S.L := by
  intro x hx
  rw [mem_multsPos] at hx
  obtain ⟨i, hi1, hiq, rfl⟩ := hx
  exact S.mul_mult_mem_L hiq

noncomputable def Aaux (S : NS) : Finset ℕ := S.L \ S.multsPos

lemma mem_Aaux {x : ℕ} :
    x ∈ S.Aaux ↔ x ∈ S.L ∧ x ∉ S.multsPos := by
  unfold Aaux
  exact Finset.mem_sdiff

lemma card_Aaux : S.Aaux.card = S.tau + 1 := by
  unfold Aaux tau
  rw [Finset.card_sdiff_of_subset S.multsPos_subset_L, card_multsPos]
  have hq := S.q_pos
  have hqL := S.q_le_card_L
  omega

lemma mem_Aaux_iff {x : ℕ} :
    x ∈ S.Aaux ↔ x ∈ S.L ∧ ∀ i : ℕ, 1 ≤ i → i < S.q → i * S.mult ≠ x := by
  rw [mem_Aaux, mem_multsPos]
  constructor
  · rintro ⟨hxL, hnot⟩
    refine ⟨hxL, ?_⟩
    intro i hi1 hiq heq
    exact hnot ⟨i, hi1, hiq, heq⟩
  · rintro ⟨hxL, hnot⟩
    refine ⟨hxL, ?_⟩
    rintro ⟨i, hi1, hiq, heq⟩
    exact hnot i hi1 hiq heq

lemma zero_mem_Aaux : (0 : ℕ) ∈ S.Aaux := by
  rw [mem_Aaux_iff]
  refine ⟨S.zero_mem_L', ?_⟩
  intro i hi1 hiq
  have hm := S.mult_pos
  have : 0 < i * S.mult := Nat.mul_pos (by omega) hm
  omega

lemma card_Aaux_pos : 0 < S.Aaux.card := by
  rw [card_Aaux]
  omega

/-! ## Factorization and slots -/

lemma list_sum_eq_two_generators (hne : (S.primitives.erase S.mult).Nonempty) :
    ∀ l : List ℕ, (∀ p ∈ l, p = S.mult ∨ p = S.secondGen) →
      ∃ a b : ℕ, l.sum = a * S.mult + b * S.secondGen := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, 0, by simp⟩
  | cons p t ih =>
      intro h
      have hp := h p (by simp)
      have ht : ∀ q ∈ t, q = S.mult ∨ q = S.secondGen := by
        intro q hq; exact h q (by simp [hq])
      obtain ⟨a, b, hab⟩ := ih ht
      rcases hp with hp | hp
      · refine ⟨a + 1, b, ?_⟩
        simp only [List.sum_cons, hp, hab]
        ring
      · refine ⟨a, b + 1, ?_⟩
        simp only [List.sum_cons, hp, hab]
        ring

/-- A pseudo-Frobenius number is exceptional if it has the form `b g₂ - m`. -/
def IsExceptionalPF (S : NS) (f : ℕ) : Prop :=
  f ∈ S.PF ∧ ∃ b : ℕ, 1 ≤ b ∧ f + S.mult = b * S.secondGen

/-- An exceptional pseudo-Frobenius number yields a valid slot `(s,p)` with
`p ∈ Q` and `s ∈ A`. -/
lemma exists_slot_of_pf (hne : (S.primitives.erase S.mult).Nonempty) {f : ℕ}
    (hf : f ∈ S.PF) (hnex : ¬ S.IsExceptionalPF f) :
    ∃ p ∈ S.primQ, ∃ s ∈ S.Aaux, s + p = f + S.mult := by
  classical
  have hfPF := (S.mem_PF).1 hf
  have hfmS : f + S.mult ∈ S := hfPF.2 S.mult S.mult_mem S.mult_pos
  obtain ⟨l, hprim, hsum⟩ := exists_list_primitives (S := S) hfmS
  by_cases hQ : ∃ p ∈ l, p ∈ S.primQ
  · obtain ⟨p, hp, hpQ⟩ := hQ
    have hpPrim : S.IsPrimitive p := hprim p hp
    have hpS : p ∈ S := hpPrim.1
    have hpge : S.mult ≤ p := S.primitive_ge_mult hpPrim
    let s := (l.erase p).sum
    have hsum_eq : l.sum = p + s := sum_eq_add_sum_erase l p hp
    have hsfm : s + p = f + S.mult := by
      rw [hsum] at hsum_eq
      omega
    have hsS : s ∈ S := by
      apply list_sum_mem_S
      intro a ha
      have hapl : a ∈ l := List.mem_of_mem_erase ha
      exact (hprim a hapl).1
    have hf_lt_c : f < S.conductor := isPF_lt_conductor hfPF
    have hsL : s ∈ S.L := by
      rw [mem_L]
      refine ⟨hsS, ?_⟩
      omega
    have hsAux : s ∈ S.Aaux := by
      rw [mem_Aaux]
      refine ⟨hsL, ?_⟩
      rw [mem_multsPos]
      rintro ⟨i, hi1, hiq, hsi⟩
      have hi_eq : i = (i - 1) + 1 := by omega
      have himul : i * S.mult = (i - 1) * S.mult + S.mult := by
        nth_rewrite 1 [hi_eq]
        rw [Nat.add_mul, one_mul]
      have hfeq : f = (i - 1) * S.mult + p := by
        have h1 : f + S.mult = ((i - 1) * S.mult + p) + S.mult := by
          calc f + S.mult = s + p := hsfm.symm
            _ = i * S.mult + p := by rw [hsi]
            _ = ((i - 1) * S.mult + S.mult) + p := by rw [himul]
            _ = ((i - 1) * S.mult + p) + S.mult := by omega
        omega
      have hmem1 : (i - 1) * S.mult ∈ S := S.mul_mem_of_mem S.mult_mem (i - 1)
      have hfS : f ∈ S := by rw [hfeq]; exact S.add_mem hmem1 hpS
      exact hfPF.1 hfS
    exact ⟨p, hpQ, s, hsAux, hsfm⟩
  · exfalso
    have hall : ∀ p ∈ l, p = S.mult ∨ p = S.secondGen := by
      intro p hp
      have hpPrim : p ∈ S.primitives := (S.mem_primitives).2 (hprim p hp)
      by_contra hbad
      push Not at hbad
      rcases hbad with ⟨hpm, hpg⟩
      have hpQ : p ∈ S.primQ := (S.mem_primQ hne).2 ⟨hpPrim, hpm, hpg⟩
      exact hQ ⟨p, hp, hpQ⟩
    obtain ⟨a, b, hab⟩ := list_sum_eq_two_generators hne l hall
    have hfm : f + S.mult = a * S.mult + b * S.secondGen := by rw [← hsum, hab]
    have hgS : S.secondGen ∈ S := (S.secondGen_primitive hne).1
    have hgpos : 0 < S.secondGen := S.primitive_ge_mult (S.secondGen_primitive hne) |> lt_of_lt_of_le S.mult_pos
    have ha0 : a = 0 := by
      by_contra ha
      have hapos : 1 ≤ a := by omega
      have hfeq : f = (a - 1) * S.mult + b * S.secondGen := by
        have haeq : a = (a - 1) + 1 := by omega
        have hamul : a * S.mult = (a - 1) * S.mult + S.mult := by
          nth_rewrite 1 [haeq]
          rw [Nat.add_mul, one_mul]
        rw [hamul] at hfm
        omega
      have hmem1 : (a - 1) * S.mult ∈ S := S.mul_mem_of_mem S.mult_mem (a - 1)
      have hmem2 : b * S.secondGen ∈ S := S.mul_mem_of_mem hgS b
      have hfS : f ∈ S := by rw [hfeq]; exact S.add_mem hmem1 hmem2
      exact hfPF.1 hfS
    rw [ha0] at hfm
    simp only [zero_mul, zero_add] at hfm
    have hb1 : 1 ≤ b := by
      by_contra hb
      have hb0 : b = 0 := by omega
      rw [hb0] at hfm
      simp at hfm
      have hm := S.mult_pos
      omega
    exact hnex ⟨hf, b, hb1, hfm⟩

lemma exceptional_unique (hne : (S.primitives.erase S.mult).Nonempty) {f f' : ℕ}
    (hf : S.IsExceptionalPF f) (hf' : S.IsExceptionalPF f') : f = f' := by
  obtain ⟨hfPF, b, hb1, hfb⟩ := hf
  obtain ⟨hf'PF, b', hb'1, hfb'⟩ := hf'
  have hgS : S.secondGen ∈ S := (S.secondGen_primitive hne).1
  have hgpos : 0 < S.secondGen := by
    have := S.primitive_ge_mult (S.secondGen_primitive hne)
    have hm := S.mult_pos
    omega
  by_cases hbb : b = b'
  · subst hbb
    omega
  · have hlt_or : b < b' ∨ b' < b := by omega
    rcases hlt_or with hlt | hlt
    · have hsub : 1 ≤ b' - b := by omega
      have hsS : (b' - b) * S.secondGen ∈ S := S.mul_mem_of_mem hgS (b' - b)
      have hs_pos : 0 < (b' - b) * S.secondGen := Nat.mul_pos (by omega) hgpos
      have hfeq : f' = f + (b' - b) * S.secondGen := by
        have hb'eq : b' = b + (b' - b) := by omega
        have h1 : b' * S.secondGen = b * S.secondGen + (b' - b) * S.secondGen := by
          nth_rewrite 1 [hb'eq]
          rw [Nat.add_mul]
        rw [h1] at hfb'
        omega
      have hfS : f + (b' - b) * S.secondGen ∈ S :=
        ((S.mem_PF).1 hfPF).2 _ hsS hs_pos
      rw [← hfeq] at hfS
      exact absurd hfS ((S.mem_PF).1 hf'PF).1
    · have hsub : 1 ≤ b - b' := by omega
      have hsS : (b - b') * S.secondGen ∈ S := S.mul_mem_of_mem hgS (b - b')
      have hs_pos : 0 < (b - b') * S.secondGen := Nat.mul_pos (by omega) hgpos
      have hfeq : f = f' + (b - b') * S.secondGen := by
        have hbeq : b = b' + (b - b') := by omega
        have h1 : b * S.secondGen = b' * S.secondGen + (b - b') * S.secondGen := by
          nth_rewrite 1 [hbeq]
          rw [Nat.add_mul]
        rw [h1] at hfb
        omega
      have hf'S : f' + (b - b') * S.secondGen ∈ S :=
        ((S.mem_PF).1 hf'PF).2 _ hsS hs_pos
      rw [← hfeq] at hf'S
      exact absurd hf'S ((S.mem_PF).1 hfPF).1

/-! ## The slot sets `φ(f)` and the counting bound (Theorem 27) -/

/-- The set of slots `(s,p) ∈ A × Q` witnessing `f`, i.e. `s + p = f + m`. -/
noncomputable def phi (S : NS) (f : ℕ) : Finset (ℕ × ℕ) :=
  (S.Aaux ×ˢ S.primQ).filter (fun sp => sp.1 + sp.2 = f + S.mult)

lemma mem_phi {f a p : ℕ} :
    (a, p) ∈ S.phi f ↔ a ∈ S.Aaux ∧ p ∈ S.primQ ∧ a + p = f + S.mult := by
  simp [phi, Finset.mem_product, and_assoc]

lemma phi_nonempty (hne : (S.primitives.erase S.mult).Nonempty) {f : ℕ}
    (hf : f ∈ S.PF) (hnex : ¬ S.IsExceptionalPF f) : (S.phi f).Nonempty := by
  obtain ⟨p, hpQ, a, haA, hap⟩ := S.exists_slot_of_pf hne hf hnex
  exact ⟨(a, p), (S.mem_phi).2 ⟨haA, hpQ, hap⟩⟩

lemma phi_disjoint {f f' : ℕ} (hff' : f ≠ f') :
    Disjoint (S.phi f) (S.phi f') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rcases x with ⟨a, p⟩
  rw [S.mem_phi] at hx hx'
  have h1 : f + S.mult = f' + S.mult := by rw [← hx.2.2, ← hx'.2.2]
  exact hff' (by omega)

lemma erase_mult_nonempty_of_embeddingDim_ge_two (he : 2 ≤ S.embeddingDim) :
    (S.primitives.erase S.mult).Nonempty := by
  classical
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hm := S.mult_mem_primitives
  have hcard : (S.primitives.erase S.mult).card = S.embeddingDim - 1 := by
    unfold embeddingDim
    rw [Finset.card_erase_of_mem hm]
  rw [hemp, Finset.card_empty] at hcard
  omega

/-- **Theorem 27** (sharpened D'Anna–Moscariello bound, `e ≥ 3`, `e < m` is not
needed for this form): `t ≤ (e-2)(τ+1) + 1`. -/
theorem type_le_e_minus_two_mul_tau_add_one (he : 3 ≤ S.embeddingDim) :
    S.type ≤ (S.embeddingDim - 2) * (S.tau + 1) + 1 := by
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
  have hunion_sub : D0.biUnion S.phi ⊆ S.Aaux ×ˢ S.primQ := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨f, hf, hxf⟩ := hx
    have h := (S.mem_phi).1 hxf
    exact Finset.mem_product.2 ⟨h.1, h.2.1⟩
  have hcard_prod : (S.Aaux ×ˢ S.primQ).card = S.Aaux.card * S.primQ.card := by
    rw [Finset.card_product]
  have hD0_le_slots : D0.card ≤ (S.tau + 1) * (S.embeddingDim - 2) := by
    calc D0.card ≤ (D0.biUnion S.phi).card := hD0_le_union
      _ ≤ (S.Aaux ×ˢ S.primQ).card := Finset.card_le_card hunion_sub
      _ = S.Aaux.card * S.primQ.card := hcard_prod
      _ = (S.tau + 1) * (S.embeddingDim - 2) := by rw [card_Aaux, card_primQ hne]
  have hE_le_one : E.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f hf f' hf'
    rw [Finset.mem_filter] at hf hf'
    exact S.exceptional_unique hne hf.2 hf'.2
  have htype_split : S.type = E.card + D0.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S.PF) (p := S.IsExceptionalPF)
    -- h : |filter p| + |filter not p| = |PF|
    have h' : E.card + D0.card = S.PF.card := by
      simpa [E, D0] using h
    exact h'.symm
  have hgoal : (S.embeddingDim - 2) * (S.tau + 1)
      = (S.tau + 1) * (S.embeddingDim - 2) := by ring
  rw [hgoal]
  omega

end NS
end NumericalSemigroup


