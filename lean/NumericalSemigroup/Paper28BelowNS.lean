import NumericalSemigroup.Basic
import NumericalSemigroup.AperyCertificate
import NumericalSemigroup.Paper28TreeBase

/-!
# A finite below-conductor model for exact concrete certificates
-/

set_option linter.unusedVariables false

namespace NumericalSemigroup
namespace TreeTransforms

/-- Membership in the below-conductor carrier. -/
def memBelow (C : ℕ) (B : Finset ℕ) (n : ℕ) : Prop :=
  (n < C ∧ n ∈ B) ∨ C ≤ n

instance decMemBelow (C : ℕ) (B : Finset ℕ) (n : ℕ) : Decidable (memBelow C B n) := by
  unfold memBelow
  infer_instance

/-- Numerical semigroup from its elements below the conductor. -/
def ofBelow (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B)
    (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B)
    (hC : 0 < C) : NS where
  carrier := {n : ℕ | memBelow C B n}
  zero_mem := by
    change memBelow C B 0
    exact Or.inl ⟨hC, h0⟩
  add_mem := by
    intro a b ha hb
    change memBelow C B a at ha
    change memBelow C B b at hb
    change memBelow C B (a + b)
    rcases ha with ⟨haC, haB⟩ | haC
    · rcases hb with ⟨hbC, hbB⟩ | hbC
      · by_cases hab : a + b < C
        · exact Or.inl ⟨hab, hclosed a haB b hbB hab⟩
        · exact Or.inr (Nat.le_of_not_gt hab)
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  finite_compl := by
    apply Set.Finite.subset (Set.finite_Iio C)
    intro n hn
    change ¬ memBelow C B n at hn
    unfold memBelow at hn
    exact Nat.lt_of_not_ge (fun hge => hn (Or.inr hge))
  exists_gap := by
    refine ⟨C - 1, ?_⟩
    change ¬ memBelow C B (C - 1)
    unfold memBelow
    rintro (⟨_, hB⟩ | hge)
    · exact hgap hB
    · omega

lemma ofBelow_mem_iff (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) (n : ℕ) :
    n ∈ ofBelow C B h0 hlt hclosed hgap hC ↔ memBelow C B n := by
  change memBelow C B n ↔ memBelow C B n
  exact Iff.rfl

lemma ofBelow_frob (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) :
    (ofBelow C B h0 hlt hclosed hgap hC).frob = C - 1 := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  change S.frob = C - 1
  have hFnot' : C - 1 ∉ S := by
    intro hmem
    rw [ofBelow_mem_iff] at hmem
    rcases hmem with ⟨_, hB⟩ | hge
    · exact hgap hB
    · omega
  apply le_antisymm
  · by_contra hle
    have hnot : ¬ S.frob < C := by omega
    have hFnot : S.frob ∉ S := S.frob_not_mem
    exact hFnot (Or.inr (Nat.le_of_not_gt hnot))
  · exact S.le_frob hFnot'

lemma ofBelow_conductor (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) :
    (ofBelow C B h0 hlt hclosed hgap hC).conductor = C := by
  unfold NS.conductor
  rw [ofBelow_frob]
  omega

lemma ofBelow_L_eq (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) :
    (ofBelow C B h0 hlt hclosed hgap hC).L = B := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  ext x
  rw [NS.mem_L, ofBelow_conductor]
  constructor
  · intro hx
    rw [ofBelow_mem_iff] at hx
    rcases hx.1 with ⟨_, hxB⟩ | hge
    · exact hxB
    · omega
  · intro hxB
    refine ⟨?_, hlt x hxB⟩
    rw [ofBelow_mem_iff]
    exact Or.inl ⟨hlt x hxB, hxB⟩

lemma ofBelow_genus (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) :
    (ofBelow C B h0 hlt hclosed hgap hC).genus = C - B.card := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  rw [AperyCertificate.genus_eq_conductor_sub_L S, ofBelow_conductor, ofBelow_L_eq]

lemma ofBelow_mult (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C)
    {m : ℕ} (hmB : m ∈ B) (hmpos : 0 < m)
    (hmin : ∀ x ∈ B, 0 < x → m ≤ x) :
    (ofBelow C B h0 hlt hclosed hgap hC).mult = m := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  change S.mult = m
  apply le_antisymm
  · apply S.mult_le
    · rw [ofBelow_mem_iff]; exact Or.inl ⟨hlt m hmB, hmB⟩
    · exact hmpos
  · have hmem := S.mult_mem
    have hpos := S.mult_pos
    rw [ofBelow_mem_iff] at hmem
    rcases hmem with ⟨_, hB⟩ | hge
    · exact hmin S.mult hB hpos
    · have hmC : m < C := hlt m hmB
      omega

/-! ## Primitive elements and special gaps as finite decidable sets -/

lemma isPrimitive_iff_range (S : NS) (x : ℕ) :
    S.IsPrimitive x ↔ x ∈ S ∧ 0 < x ∧
      ∀ y ∈ Finset.range x,
        ¬ (y ∈ S ∧ x - y ∈ S ∧ 0 < y ∧ 0 < x - y) := by
  unfold NS.IsPrimitive
  constructor
  · rintro ⟨hxS, hxpos, hno⟩
    refine ⟨hxS, hxpos, ?_⟩
    intro y hy hcon
    rw [Finset.mem_range] at hy
    rcases hcon with ⟨hyS, hxyS, hypos, hxypos⟩
    exact hno y (x - y) hyS hxyS hypos hxypos (by omega)
  · rintro ⟨hxS, hxpos, hno⟩
    refine ⟨hxS, hxpos, ?_⟩
    intro y z hy hz hyp hzp heq
    have hylt : y < x := by omega
    apply hno y (Finset.mem_range.mpr hylt)
    exact ⟨hy, by rwa [show x - y = z by omega], hyp, by omega⟩

lemma ofBelow_isPrimitive_iff (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) (x : ℕ) :
    (ofBelow C B h0 hlt hclosed hgap hC).IsPrimitive x ↔
      memBelow C B x ∧ 0 < x ∧
        ∀ y ∈ Finset.range x,
          ¬ (memBelow C B y ∧ memBelow C B (x - y) ∧ 0 < y ∧ 0 < x - y) := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  rw [isPrimitive_iff_range]
  have hS : ∀ z, z ∈ S ↔ memBelow C B z := fun z => ofBelow_mem_iff C B h0 hlt hclosed hgap hC z
  constructor
  · rintro ⟨hx, hpos, hno⟩
    refine ⟨hS x |>.1 hx, hpos, ?_⟩
    intro y hy hcon
    apply hno y hy
    rcases hcon with ⟨h1, h2, h3, h4⟩
    exact ⟨(hS y).2 h1, (hS (x - y)).2 h2, h3, h4⟩
  · rintro ⟨hx, hpos, hno⟩
    refine ⟨(hS x).2 hx, hpos, ?_⟩
    intro y hy hcon
    apply hno y hy
    rcases hcon with ⟨h1, h2, h3, h4⟩
    exact ⟨(hS y).1 h1, (hS (x - y)).1 h2, h3, h4⟩

def primitivesBelow (C : ℕ) (B : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range (C + m)).filter (fun x =>
    memBelow C B x ∧ 0 < x ∧
      ∀ y ∈ Finset.range x,
        ¬ (memBelow C B y ∧ memBelow C B (x - y) ∧ 0 < y ∧ 0 < x - y))

lemma ofBelow_primitives_eq (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) {m : ℕ}
    (hmult : (ofBelow C B h0 hlt hclosed hgap hC).mult = m) :
    (ofBelow C B h0 hlt hclosed hgap hC).primitives = primitivesBelow C B m := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  ext p
  constructor
  · intro hp
    rw [NS.mem_primitives] at hp
    have hp_lt : p < S.conductor + S.mult := S.primitive_lt_conductor_add_mult hp
    have hpC : p < C + m := by
      rw [ofBelow_conductor, hmult] at hp_lt
      exact hp_lt
    rw [primitivesBelow, Finset.mem_filter, Finset.mem_range]
    refine ⟨hpC, ?_⟩
    exact (ofBelow_isPrimitive_iff C B h0 hlt hclosed hgap hC p).1 hp
  · intro hp
    rw [primitivesBelow, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨_, hform⟩
    rw [NS.mem_primitives]
    exact (ofBelow_isPrimitive_iff C B h0 hlt hclosed hgap hC p).2 hform

def specialBelow (C : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Finset.range C).filter (fun h =>
    h ∉ B ∧ memBelow C B (2 * h) ∧
      ∀ s ∈ B, 0 < s → memBelow C B (h + s))

lemma ofBelow_specialGap_iff_of_lt (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) {h : ℕ} (hhC : h < C) :
    IsSpecialGap (ofBelow C B h0 hlt hclosed hgap hC) h ↔
      h ∉ B ∧ memBelow C B (2 * h) ∧
        ∀ s ∈ B, 0 < s → memBelow C B (h + s) := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  constructor
  · rintro ⟨hhS, h2S, hsum⟩
    have hhB : h ∉ B := by
      intro hhB
      exact hhS ((ofBelow_mem_iff C B h0 hlt hclosed hgap hC h).2 (Or.inl ⟨hhC, hhB⟩))
    refine ⟨hhB, ?_, ?_⟩
    · exact (ofBelow_mem_iff C B h0 hlt hclosed hgap hC (2 * h)).1 h2S
    · intro s hsB hspos
      have hsS : s ∈ S := (ofBelow_mem_iff C B h0 hlt hclosed hgap hC s).2
        (Or.inl ⟨hlt s hsB, hsB⟩)
      exact (ofBelow_mem_iff C B h0 hlt hclosed hgap hC (h + s)).1 (hsum s hsS hspos)
  · rintro ⟨hhB, h2mem, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hhS
      rw [ofBelow_mem_iff] at hhS
      rcases hhS with ⟨_, hB⟩ | hge
      · exact hhB hB
      · omega
    · exact (ofBelow_mem_iff C B h0 hlt hclosed hgap hC (2 * h)).2 h2mem
    · intro s hsS hspos
      rw [ofBelow_mem_iff] at hsS
      rcases hsS with ⟨hsC, hsB⟩ | hsge
      · exact (ofBelow_mem_iff C B h0 hlt hclosed hgap hC (h + s)).2 (hsum s hsB hspos)
      · exact (ofBelow_mem_iff C B h0 hlt hclosed hgap hC (h + s)).2 (Or.inr (by omega))

lemma ofBelow_isSpecialGap_iff_mem (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) (h : ℕ) :
    IsSpecialGap (ofBelow C B h0 hlt hclosed hgap hC) h ↔ h ∈ specialBelow C B := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  rw [specialBelow, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hSG
    have hhnotS : h ∉ S := hSG.1
    have hhC : h < C := by
      by_contra hge
      have hge' : C ≤ h := by omega
      exact hhnotS ((ofBelow_mem_iff C B h0 hlt hclosed hgap hC h).2 (Or.inr hge'))
    have hiff := (ofBelow_specialGap_iff_of_lt C B h0 hlt hclosed hgap hC hhC).1 hSG
    exact ⟨hhC, hiff⟩
  · rintro ⟨hhC, hBcond⟩
    exact (ofBelow_specialGap_iff_of_lt C B h0 hlt hclosed hgap hC hhC).2 hBcond

lemma ofBelow_isSubFrob_iff (C : ℕ) (B : Finset ℕ)
    (h0 : 0 ∈ B) (hlt : ∀ x ∈ B, x < C)
    (hclosed : ∀ x ∈ B, ∀ y ∈ B, x + y < C → x + y ∈ B)
    (hgap : C - 1 ∉ B) (hC : 0 < C) (u : ℕ) :
    IsSubFrob (ofBelow C B h0 hlt hclosed hgap hC) u ↔
      u < C ∧ u ∉ B ∧ u ≠ C - 1 ∧
        ∀ v ∈ Finset.range C, v ∉ B → v ≠ C - 1 → v ≤ u := by
  let S := ofBelow C B h0 hlt hclosed hgap hC
  change IsSubFrob S u ↔ _
  have hF : S.frob = C - 1 := ofBelow_frob C B h0 hlt hclosed hgap hC
  constructor
  · rintro ⟨huS, huF, hmax⟩
    have huC : u < C := by
      by_contra hge
      have hge' : C ≤ u := by omega
      exact huS ((ofBelow_mem_iff C B h0 hlt hclosed hgap hC u).2 (Or.inr hge'))
    have huB : u ∉ B := by
      intro huB
      exact huS ((ofBelow_mem_iff C B h0 hlt hclosed hgap hC u).2 (Or.inl ⟨huC, huB⟩))
    have huF' : u ≠ C - 1 := by
      intro heq
      apply huF
      omega
    refine ⟨huC, huB, huF', ?_⟩
    intro v hvrange hvB hvF
    rw [Finset.mem_range] at hvrange
    have hvS : v ∉ S := by
      intro hv
      rw [ofBelow_mem_iff] at hv
      rcases hv with ⟨_, hvB'⟩ | hge
      · exact hvB hvB'
      · omega
    have hvF'' : v ≠ S.frob := by omega
    exact hmax v hvS hvF''
  · rintro ⟨huC, huB, huF, hmax⟩
    refine ⟨?_, ?_, ?_⟩
    · intro huS
      rw [ofBelow_mem_iff] at huS
      rcases huS with ⟨_, huB'⟩ | hge
      · exact huB huB'
      · omega
    · intro heq
      apply huF
      omega
    · intro v hvS hvF
      have hvC : v < C := by
        by_contra hge
        have hge' : C ≤ v := by omega
        exact hvS ((ofBelow_mem_iff C B h0 hlt hclosed hgap hC v).2 (Or.inr hge'))
      have hvB : v ∉ B := by
        intro hvB
        exact hvS ((ofBelow_mem_iff C B h0 hlt hclosed hgap hC v).2 (Or.inl ⟨hvC, hvB⟩))
      have hvF' : v ≠ C - 1 := by
        intro heq
        apply hvF
        omega
      exact hmax v (Finset.mem_range.mpr hvC) hvB hvF'

lemma memBelow_swap_iff (C : ℕ) {BU BS : Finset ℕ} {m u : ℕ}
    (hmC : m < C) (hBS : BS = insert u (BU.erase m)) (x : ℕ) :
    memBelow C BS x ↔ (memBelow C BU x ∧ x ≠ m) ∨ x = u := by
  constructor
  · intro hx
    rcases hx with ⟨hxC, hxS⟩ | hxC
    · rw [hBS, Finset.mem_insert, Finset.mem_erase] at hxS
      rcases hxS with rfl | ⟨hxm, hxB⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨Or.inl ⟨hxC, hxB⟩, hxm⟩
    · refine Or.inl ⟨Or.inr hxC, ?_⟩
      omega
  · rintro (⟨hxU, hxm⟩ | rfl)
    · rcases hxU with ⟨hxC, hxB⟩ | hxC
      · refine Or.inl ⟨hxC, ?_⟩
        rw [hBS, Finset.mem_insert, Finset.mem_erase]
        exact Or.inr ⟨hxm, hxB⟩
      · exact Or.inr hxC
    · rcases le_or_gt C x with hCx | hxC
      · exact Or.inr hCx
      · refine Or.inl ⟨hxC, ?_⟩
        rw [hBS, Finset.mem_insert]
        exact Or.inl rfl

end TreeTransforms
end NumericalSemigroup
