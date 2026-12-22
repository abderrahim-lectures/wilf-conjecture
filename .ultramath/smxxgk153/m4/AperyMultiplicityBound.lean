import Mathlib
import NumericalSemigroup.Section5

/-!
# Sharpened Apéry multiplicity bound (m5 Theorem 1, inequality part)

For a numerical semigroup `S` with multiplicity `m = S.mult`,
embedding dimension `e = S.embeddingDim`, `|L| = S.L.card`, depth
`q = S.q`, we formalize the injection proof of

  `m - 1 ≤ (e - 1) * (|L| - q + 1)`.

The auxiliary set `A = L \ {m, 2m, ..., (q-1)m}` has cardinality
`|L| - q + 1`; every nonzero Apéry element splits as `s + g` with
`s ∈ A`, `g ∈ P \ {m}`, and the split is unique, giving an injection
`Ap(S,m) \ {0} → A × (P \ {m})`.

All arithmetic is exact natural-number arithmetic.
-/

namespace NumericalSemigroup
namespace AperyMultiplicityBound

open scoped BigOperators
open Finset

variable {S : NS}

/-- The multiplicity `m` is a primitive element. -/
lemma mult_mem_primitives (S : NS) : S.mult ∈ S.primitives := by
  rw [S.mem_primitives]
  refine ⟨S.mult_mem, S.mult_pos, ?_⟩
  intro y z hy hz hypos hzpos hxy
  have h1 : S.mult ≤ y := S.mult_le hy hypos
  have h2 : S.mult ≤ z := S.mult_le hz hzpos
  omega

/-- Positive multiples `a*m`, `1 ≤ a ≤ q-1`, of the multiplicity. -/
noncomputable def Bset (S : NS) : Finset ℕ :=
  (Finset.Ico 1 S.q).image (fun a => a * S.mult)

/-- The set `A = L \ {m, 2m, ..., (q-1)m}`. -/
noncomputable def Aset (S : NS) : Finset ℕ :=
  S.L \ Bset S

/-- The primitive set with the multiplicity removed. -/
noncomputable def Pnonmult (S : NS) : Finset ℕ :=
  S.primitives.erase S.mult

/-- Nonzero Apéry elements. -/
noncomputable def XnonZero (S : NS) : Finset ℕ :=
  S.apery.erase 0

/-- Triples `(ω, s, g)` with `ω ∈ Ap \ {0}`, `s ∈ A`, `g ∈ P \ {m}`,
`ω = s + g`. -/
noncomputable def Trip (S : NS) : Finset (ℕ × ℕ × ℕ) :=
  ((XnonZero S) ×ˢ ((Aset S) ×ˢ (Pnonmult S))).filter
    (fun t => t.1 = t.2.1 + t.2.2)

lemma mem_Bset {x : ℕ} :
    x ∈ Bset S ↔ ∃ a ∈ Finset.Ico 1 S.q, a * S.mult = x := by
  simp [Bset]

lemma Bset_subset_L : Bset S ⊆ S.L := by
  intro x hx
  rw [mem_Bset] at hx
  rcases hx with ⟨a, ha, rfl⟩
  rw [Finset.mem_Ico] at ha
  rw [S.mem_L]
  refine ⟨S.mul_mult_mem a, ?_⟩
  have hc := S.conductor_eq_q_mul_sub_rho
  have hr := S.rho_lt_mult
  have hq := S.q_pos
  have hale : a ≤ S.q - 1 := by omega
  have h1 : a * S.mult ≤ (S.q - 1) * S.mult :=
    Nat.mul_le_mul_right S.mult hale
  have h2 : (S.q - 1) * S.mult = S.q * S.mult - S.mult := by
    rw [Nat.sub_mul]
    simp
  have hqm : S.mult ≤ S.q * S.mult := by
    have h := Nat.mul_le_mul_right S.mult (show 1 ≤ S.q by omega)
    simpa using h
  omega

lemma Bset_card : (Bset S).card = S.q - 1 := by
  unfold Bset
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    exact Nat.eq_of_mul_eq_mul_right S.mult_pos hab

lemma zero_mem_L (S : NS) : 0 ∈ S.L := by
  rw [S.mem_L]
  exact ⟨S.zero_mem, S.conductor_pos⟩

lemma zero_not_mem_Bset (S : NS) : 0 ∉ Bset S := by
  intro h
  rw [mem_Bset] at h
  rcases h with ⟨a, ha, hzero⟩
  rw [Finset.mem_Ico] at ha
  have hpos : 0 < a * S.mult := Nat.mul_pos (by omega) S.mult_pos
  omega

lemma q_le_L_card (S : NS) : S.q ≤ S.L.card := by
  have hB := Bset_subset_L (S := S)
  have h0 := zero_mem_L S
  have h0B := zero_not_mem_Bset S
  have hsub : insert 0 (Bset S) ⊆ S.L := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact h0
    · exact hB hx
  have hcard : (insert 0 (Bset S)).card = S.q := by
    rw [Finset.card_insert_of_notMem h0B, Bset_card]
    have hq := S.q_pos
    omega
  have := Finset.card_le_card hsub
  omega

lemma Aset_card (S : NS) : (Aset S).card = S.L.card - S.q + 1 := by
  unfold Aset
  rw [Finset.card_sdiff]
  have hBL : Bset S ⊆ S.L := Bset_subset_L
  have hinter : Bset S ∩ S.L = Bset S := Finset.inter_eq_left.mpr hBL
  rw [hinter, Bset_card]
  have hq := q_le_L_card S
  have hqpos := S.q_pos
  omega

lemma Pnonmult_card (S : NS) :
    (Pnonmult S).card = S.embeddingDim - 1 := by
  unfold Pnonmult
  rw [Finset.card_erase_of_mem (mult_mem_primitives S)]
  rfl

lemma XnonZero_card (S : NS) : (XnonZero S).card = S.mult - 1 := by
  unfold XnonZero
  have h0 : (0 : ℕ) ∈ S.apery := (S.mem_apery).2 (S.isApery_zero)
  rw [Finset.card_erase_of_mem h0, S.apery_card]

lemma list_sum_mem_S (S : NS) {l : List ℕ} (hl : ∀ p ∈ l, p ∈ S) :
    l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons a t ih =>
      rw [List.sum_cons]
      exact S.add_mem (hl a (by simp))
        (ih (fun p hp => hl p (by simp [hp])))

lemma sum_eq_len_mul {l : List ℕ} {m : ℕ} (h : ∀ p ∈ l, p = m) :
    l.sum = l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.sum_cons, List.length_cons, ih (fun p hp => h p (by simp [hp]))]
      rw [h a (by simp)]
      ring

lemma apery_nonzero_ge_mult {ω : ℕ} (hω : ω ∈ S.apery) (hω0 : ω ≠ 0) :
    S.mult ≤ ω := by
  have hω' := (S.mem_apery).1 hω
  exact S.mult_le hω'.1 (Nat.pos_of_ne_zero hω0)

lemma apery_sub_mult_not_mem {ω : ℕ} (hω : ω ∈ S.apery) (hω0 : ω ≠ 0) :
    ω - S.mult ∉ S := by
  have hω' := (S.mem_apery).1 hω
  have hge := apery_nonzero_ge_mult hω hω0
  rcases hω'.2 with hlt | hnot
  · omega
  · exact hnot

/-- Key splitting lemma: every nonzero Apéry element is `s + g` with
`s ∈ A` and `g ∈ P \ {m}`. -/
lemma exists_split (ω : ℕ) (hω : ω ∈ XnonZero S) :
    ∃ s ∈ Aset S, ∃ g ∈ Pnonmult S, ω = s + g := by
  have hωapery : ω ∈ S.apery := by
    have h := hω
    unfold XnonZero at h
    exact (Finset.mem_erase.mp h).2
  have hω0 : ω ≠ 0 := by
    have h := hω
    unfold XnonZero at h
    exact (Finset.mem_erase.mp h).1
  have hωS : ω ∈ S := ((S.mem_apery).1 hωapery).1
  have hge := apery_nonzero_ge_mult hωapery hω0
  have hsubnot := apery_sub_mult_not_mem hωapery hω0
  -- primitive decomposition of ω
  obtain ⟨l, hprim, hsum⟩ := Section5.exists_list_primitives S hωS
  -- some entry is not the multiplicity
  have hex : ∃ g ∈ l, g ≠ S.mult := by
    by_contra h
    push Not at h
    have hsumlen := sum_eq_len_mul (l := l) (m := S.mult) h
    have hlenpos : 0 < l.length := by
      by_contra hz
      have hl0 : l.length = 0 := by omega
      have : l = [] := List.length_eq_zero_iff.mp hl0
      subst this
      simp at hsum
      exact hω0 hsum.symm
    have hlpos : 0 < l.length := hlenpos
    rcases Nat.lt_or_ge l.length 2 with hlt | hge2
    · have hlen1 : l.length = 1 := by omega
      have hωm : ω = S.mult := by
        rw [← hsum, hsumlen, hlen1]
        simp
      apply hsubnot
      rw [hωm, Nat.sub_self]
      exact S.zero_mem
    · have hωval : ω = l.length * S.mult := by rw [← hsum, hsumlen]
      have hsub : ω - S.mult = (l.length - 1) * S.mult := by
        rw [hωval]
        have hlen1 : 1 ≤ l.length := by omega
        have hsplit : l.length * S.mult = (l.length - 1) * S.mult + S.mult := by
          calc l.length * S.mult = ((l.length - 1) + 1) * S.mult := by
                rw [Nat.sub_add_cancel hlen1]
            _ = (l.length - 1) * S.mult + 1 * S.mult := by rw [Nat.add_mul]
            _ = (l.length - 1) * S.mult + S.mult := by simp
        omega
      apply hsubnot
      rw [hsub]
      exact S.mul_mult_mem (l.length - 1)
  rcases hex with ⟨g, hgl, hgne⟩
  have hgprim : g ∈ S.primitives := (S.mem_primitives).mpr (hprim g hgl)
  have hgS : g ∈ S := (hprim g hgl).1
  have hgpos : 0 < g := (hprim g hgl).2.1
  have hgge : S.mult ≤ g := S.mult_le hgS hgpos
  refine ⟨(l.erase g).sum, ?_, g, ?_, ?_⟩
  · -- s ∈ Aset
    set s := (l.erase g).sum with hsdef
    have hsS : s ∈ S := by
      apply list_sum_mem_S S
      intro p hp
      have hp' : p ∈ l := List.mem_of_mem_erase hp
      exact (hprim p hp').1
    have hgs : g + s = ω := by
      have h := List.sum_erase (a := g) (l := l) hgl
      rw [hsum] at h
      exact h
    have hsEq : s = ω - g := by omega
    have hsL : s ∈ S.L := by
      rw [S.mem_L]
      refine ⟨hsS, ?_⟩
      have hωle : ω ≤ S.frob + S.mult := S.apery_le_frob_add_mult hωapery
      have hsc : S.conductor = S.frob + 1 := rfl
      omega
    have hsNotB : s ∉ Bset S := by
      intro hsB
      rw [mem_Bset] at hsB
      rcases hsB with ⟨a, ha, hsa⟩
      rw [Finset.mem_Ico] at ha
      have ha1 : 1 ≤ a := ha.1
      have hωm : ω - S.mult = g + (a - 1) * S.mult := by
        have hsa' : s = (a - 1) * S.mult + S.mult := by
          rw [← hsa]
          calc a * S.mult = ((a - 1) + 1) * S.mult := by
                rw [Nat.sub_add_cancel ha1]
            _ = (a - 1) * S.mult + 1 * S.mult := by rw [Nat.add_mul]
            _ = (a - 1) * S.mult + S.mult := by simp
        omega
      apply hsubnot
      rw [hωm]
      exact S.add_mem hgS (S.mul_mult_mem (a - 1))
    unfold Aset
    exact Finset.mem_sdiff.mpr ⟨hsL, hsNotB⟩
  · -- g ∈ Pnonmult
    unfold Pnonmult
    exact Finset.mem_erase.mpr ⟨hgne, hgprim⟩
  · -- ω = s + g
    have hgs : g + (l.erase g).sum = ω := by
      have h := List.sum_erase (a := g) (l := l) hgl
      rw [hsum] at h
      exact h
    omega


/-- The first-coordinate image of `Trip` is all of `X \ {0}`. -/
lemma image_fst_eq (S : NS) :
    (Trip S).image (fun t => t.1) = XnonZero S := by
  ext ω
  constructor
  · intro hω
    rw [Finset.mem_image] at hω
    rcases hω with ⟨t, ht, rfl⟩
    exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  · intro hω
    obtain ⟨s, hsA, g, hgP, heq⟩ := exists_split (S := S) ω hω
    rw [Finset.mem_image]
    refine ⟨(ω, s, g), ?_, rfl⟩
    show (ω, s, g) ∈ ((XnonZero S) ×ˢ ((Aset S) ×ˢ (Pnonmult S))).filter
      (fun t => t.1 = t.2.1 + t.2.2)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨hω, Finset.mem_product.mpr ⟨hsA, hgP⟩⟩, heq⟩

lemma XnonZero_card_le_Trip (S : NS) :
    (XnonZero S).card ≤ (Trip S).card := by
  rw [← image_fst_eq S]
  exact Finset.card_image_le

/-- Dropping the distinguished Apéry element gives an injection from
`Trip` into `A × (P \ {m})`. -/
lemma Trip_card_le_product (S : NS) :
    (Trip S).card ≤ (Aset S).card * (Pnonmult S).card := by
  have hmaps : Set.MapsTo (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2))
      (↑(Trip S)) (↑((Aset S) ×ˢ (Pnonmult S))) := by
    intro t ht
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    have h2 := Finset.mem_product.mp h1.2
    exact Finset.mem_product.mpr ⟨h2.1, h2.2⟩
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2)) (Trip S) := by
    intro t ht t' ht' heq
    have htf := (Finset.mem_filter.mp ht).2
    have ht'f := (Finset.mem_filter.mp ht').2
    have hs : t.2.1 = t'.2.1 := congrArg Prod.fst heq
    have hg : t.2.2 = t'.2.2 := congrArg Prod.snd heq
    rcases t with ⟨ω, s, g⟩
    rcases t' with ⟨ω', s', g'⟩
    simp only at hs hg htf ht'f
    subst hs
    subst hg
    exact Prod.ext (by omega) rfl
  have h := Finset.card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => (t.2.1, t.2.2))
    hmaps hinj
  simpa [Finset.card_product] using h

/-- **Sharpened Apéry multiplicity bound** (m5 Theorem 1, inequality):
`m - 1 ≤ (e - 1) * (|L| - q + 1)`. -/
theorem apery_multiplicity_bound (S : NS) :
    S.mult - 1 ≤ (S.embeddingDim - 1) * (S.L.card - S.q + 1) := by
  calc S.mult - 1 = (XnonZero S).card := (XnonZero_card S).symm
    _ ≤ (Trip S).card := XnonZero_card_le_Trip S
    _ ≤ (Aset S).card * (Pnonmult S).card := Trip_card_le_product S
    _ = (S.L.card - S.q + 1) * (S.embeddingDim - 1) := by
          rw [Aset_card, Pnonmult_card]
    _ = (S.embeddingDim - 1) * (S.L.card - S.q + 1) := Nat.mul_comm _ _

end AperyMultiplicityBound
end NumericalSemigroup
