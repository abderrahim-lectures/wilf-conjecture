import NumericalSemigroup.Paper15GeneralKReduction
/-!
# Paper 15: additive collision bounds

The induction is valid in every additive commutative group.  The small-cardinality
base for integer sets is an explicit finite-check proposition, matching the
paper's exact linear-algebra computation for `4 ≤ K ≤ 8`.
-/

namespace Paper15.Concentrated

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Sum of an unordered pair in a commutative group. -/
def pairSumG (p : Sym2 G) : G :=
  Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩ p

/-- Sum of an unordered triple in a commutative group. -/
def tripleSumG (z : Sym G 3) : G := (z : Multiset G).sum

/-- The distinct pair sums `2X`, including doubles. -/
def twoX (X : Finset G) : Finset G := X.sym2.image pairSumG

/-- The distinct triple sums `3X`. -/
def threeX (X : Finset G) : Finset G := (X.sym 3).image tripleSumG

lemma card_image_le_card_sub_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (f : α → β) {p₁ p₂ : α}
    (hp₁ : p₁ ∈ D) (hp₂ : p₂ ∈ D) (h₁₂ : p₁ ≠ p₂) (hs₁₂ : f p₁ = f p₂) :
    (D.image f).card ≤ D.card - 1 := by
  classical
  have himg : D.image f = (D.erase p₂).image f := by
    apply Finset.Subset.antisymm
    · intro y hy
      rw [Finset.mem_image] at hy ⊢
      obtain ⟨p, hp, rfl⟩ := hy
      by_cases h : p = p₂
      · subst p
        exact ⟨p₁, Finset.mem_erase.mpr ⟨h₁₂, hp₁⟩, hs₁₂⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨h, hp⟩, rfl⟩
    · exact Finset.image_subset_image (Finset.erase_subset _ _)
  calc
    (D.image f).card = ((D.erase p₂).image f).card := congrArg Finset.card himg
    _ ≤ (D.erase p₂).card := Finset.card_image_le
    _ = D.card - 1 := Finset.card_erase_of_mem hp₂

/-- Two collisions allow two representatives to be deleted without changing
the image. -/
lemma card_image_le_card_sub_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (f : α → β) {p₁ p₂ p₃ p₄ : α}
    (hp₁ : p₁ ∈ D) (hp₂ : p₂ ∈ D) (h₁₂ : p₁ ≠ p₂) (hs₁₂ : f p₁ = f p₂)
    (hp₃ : p₃ ∈ D.erase p₂) (hp₄ : p₄ ∈ D.erase p₂)
    (h₃₄ : p₃ ≠ p₄) (hs₃₄ : f p₃ = f p₄) :
    (D.image f).card ≤ D.card - 2 := by
  classical
  have himg₁ : D.image f = (D.erase p₂).image f := by
    apply Finset.Subset.antisymm
    · intro y hy
      rw [Finset.mem_image] at hy ⊢
      obtain ⟨p, hp, rfl⟩ := hy
      by_cases h : p = p₂
      · subst p
        exact ⟨p₁, Finset.mem_erase.mpr ⟨h₁₂, hp₁⟩, hs₁₂⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨h, hp⟩, rfl⟩
    · exact Finset.image_subset_image (Finset.erase_subset _ _)
  have himg₂ : (D.erase p₂).image f = ((D.erase p₂).erase p₄).image f := by
    apply Finset.Subset.antisymm
    · intro y hy
      rw [Finset.mem_image] at hy ⊢
      obtain ⟨p, hp, rfl⟩ := hy
      by_cases h : p = p₄
      · subst p
        exact ⟨p₃, Finset.mem_erase.mpr ⟨h₃₄, hp₃⟩, hs₃₄⟩
      · exact ⟨p, Finset.mem_erase.mpr ⟨h, hp⟩, rfl⟩
    · exact Finset.image_subset_image (Finset.erase_subset _ _)
  calc
    (D.image f).card = ((D.erase p₂).image f).card := congrArg Finset.card himg₁
    _ = (((D.erase p₂).erase p₄).image f).card := congrArg Finset.card himg₂
    _ ≤ ((D.erase p₂).erase p₄).card := Finset.card_image_le
    _ = D.card - 2 := by
      rw [Finset.card_erase_of_mem hp₄, Finset.card_erase_of_mem hp₂]
      omega

/-- A deficiency of at least two yields two collisions, the second after
 deleting a representative of the first. -/
lemma exists_two_collisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (f : α → β) (hD : 2 ≤ D.card)
    (hdef : (D.image f).card ≤ D.card - 2) :
    ∃ p₁ ∈ D, ∃ p₂ ∈ D, p₁ ≠ p₂ ∧ f p₁ = f p₂ ∧
      ∃ p₃ ∈ D.erase p₂, ∃ p₄ ∈ D.erase p₂, p₃ ≠ p₄ ∧ f p₃ = f p₄ := by
  classical
  have hmaps : Set.MapsTo f (D : Set α) ((D.image f : Finset β) : Set β) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, h₁₂, hs₁₂⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := D) (t := D.image f)
      (by omega) hmaps
  have hmaps₂ : Set.MapsTo f ((D.erase p₂ : Finset α) : Set α)
      ((D.image f : Finset β) : Set β) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_of_mem_erase hp, rfl⟩
  obtain ⟨p₃, hp₃, p₄, hp₄, h₃₄, hs₃₄⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := D.erase p₂) (t := D.image f)
      (by rw [Finset.card_erase_of_mem hp₂]; omega) hmaps₂
  exact ⟨p₁, hp₁, p₂, hp₂, h₁₂, hs₁₂, p₃, hp₃, p₄, hp₄, h₃₄, hs₃₄⟩

lemma card_sym2_toFinset_le_two {α : Type*} [DecidableEq α] (p : Sym2 α) :
    p.toFinset.card ≤ 2 := by
  rw [Sym2.card_toFinset]
  split_ifs <;> omega

/-- For `K ≥ 9`, two pair-sum collisions leave some element of `X` outside
their support. -/
lemma exists_outside_collision_support (X : Finset G) (hK : 9 ≤ X.card)
    (hdef : (twoX X).card ≤ X.sym2.card - 2) :
    ∃ x ∈ X, ∃ p₁ ∈ (X.erase x).sym2, ∃ p₂ ∈ (X.erase x).sym2,
      p₁ ≠ p₂ ∧ pairSumG p₁ = pairSumG p₂ ∧
      ∃ p₃ ∈ (X.erase x).sym2.erase p₂, ∃ p₄ ∈ (X.erase x).sym2.erase p₂,
        p₃ ≠ p₄ ∧ pairSumG p₃ = pairSumG p₄ := by
  classical
  obtain ⟨p₁, hp₁, p₂, hp₂, h₁₂, hs₁₂, p₃, hp₃, p₄, hp₄, h₃₄, hs₃₄⟩ :=
    exists_two_collisions X.sym2 pairSumG (by
      rw [Finset.card_sym2]
      exact le_trans (by norm_num [Nat.choose] : 2 ≤ Nat.choose 10 2)
        (Nat.choose_le_choose 2 (by omega))) (by simpa [twoX] using hdef)
  let U := (p₁.toFinset ∪ p₂.toFinset) ∪ (p₃.toFinset ∪ p₄.toFinset)
  have hU : U.card ≤ 8 := by
    have h₁ := card_sym2_toFinset_le_two p₁
    have h₂ := card_sym2_toFinset_le_two p₂
    have h₃ := card_sym2_toFinset_le_two p₃
    have h₄ := card_sym2_toFinset_le_two p₄
    have hleft := Finset.card_union_le (p₁.toFinset ∪ p₂.toFinset)
      (p₃.toFinset ∪ p₄.toFinset)
    have h12 := Finset.card_union_le p₁.toFinset p₂.toFinset
    have h34 := Finset.card_union_le p₃.toFinset p₄.toFinset
    dsimp only [U]
    omega
  obtain ⟨x, hxX, hxU⟩ : ∃ x ∈ X, x ∉ U := by
    by_contra h
    push Not at h
    have hsub : X ⊆ U := h
    have := Finset.card_le_card hsub
    omega
  have hx₁ : x ∉ p₁.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  have hx₂ : x ∉ p₂.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  have hx₃ : x ∉ p₃.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  have hx₄ : x ∉ p₄.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  have hmem₁ : p₁ ∈ (X.erase x).sym2 := by
    rw [Finset.mem_sym2_iff] at hp₁ ⊢
    intro a ha
    exact Finset.mem_erase.mpr ⟨by
      intro hax
      subst a
      exact hx₁ (Sym2.mem_toFinset.mpr ha), hp₁ a ha⟩
  have hmem₂ : p₂ ∈ (X.erase x).sym2 := by
    rw [Finset.mem_sym2_iff] at hp₂ ⊢
    intro a ha
    exact Finset.mem_erase.mpr ⟨by
      intro hax
      subst a
      exact hx₂ (Sym2.mem_toFinset.mpr ha), hp₂ a ha⟩
  have hmem₃0 : p₃ ∈ (X.erase x).sym2 := by
    rw [Finset.mem_sym2_iff]
    intro a ha
    have hp₃X : p₃ ∈ X.sym2 := Finset.mem_of_mem_erase hp₃
    rw [Finset.mem_sym2_iff] at hp₃X
    exact Finset.mem_erase.mpr ⟨by
      intro hax
      subst a
      exact hx₃ (Sym2.mem_toFinset.mpr ha), hp₃X a ha⟩
  have hmem₃ : p₃ ∈ (X.erase x).sym2.erase p₂ :=
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hp₃, hmem₃0⟩
  have hmem₄0 : p₄ ∈ (X.erase x).sym2 := by
    rw [Finset.mem_sym2_iff]
    intro a ha
    have hp₄X : p₄ ∈ X.sym2 := Finset.mem_of_mem_erase hp₄
    rw [Finset.mem_sym2_iff] at hp₄X
    exact Finset.mem_erase.mpr ⟨by
      intro hax
      subst a
      exact hx₄ (Sym2.mem_toFinset.mpr ha), hp₄X a ha⟩
  have hmem₄ : p₄ ∈ (X.erase x).sym2.erase p₂ :=
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hp₄, hmem₄0⟩
  exact ⟨x, hxX, p₁, hmem₁, p₂, hmem₂, h₁₂, hs₁₂, p₃, hmem₃, p₄, hmem₄,
    h₃₄, hs₃₄⟩

/-- Deleting `x` splits `3X` into `3(X.erase x)` and a translate of `2X`. -/
lemma threeX_card_le_erase_add_twoX (X : Finset G) (x : G) :
    (threeX X).card ≤ (threeX (X.erase x)).card + (twoX X).card := by
  classical
  have hsub : threeX X ⊆ threeX (X.erase x) ∪ (twoX X).image (fun s => x + s) := by
    intro s hs
    rw [threeX, Finset.mem_image] at hs
    obtain ⟨z, hz, rfl⟩ := hs
    by_cases hxz : x ∈ z
    · obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem hxz
      obtain ⟨a, u, rfl⟩ := t.exists_eq_cons_of_succ
      obtain ⟨b, v, rfl⟩ := u.exists_eq_cons_of_succ
      have hv : v = Sym.nil := Sym.eq_nil_of_card_zero v
      subst v
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨pairSumG s(a, b), ?_, ?_⟩
      · rw [twoX, Finset.mem_image]
        refine ⟨s(a, b), ?_, rfl⟩
        rw [Finset.mk_mem_sym2_iff]
        constructor
        · exact (Finset.mem_sym_iff.mp hz) a (by simp)
        · exact (Finset.mem_sym_iff.mp hz) b (by simp)
      · simp [tripleSumG, pairSumG, Sym.coe_cons, Sym.coe_nil, Multiset.sum_cons]
    · apply Finset.mem_union_left
      rw [threeX, Finset.mem_image]
      refine ⟨z, ?_, rfl⟩
      rw [Finset.mem_sym_iff] at hz ⊢
      intro a ha
      exact Finset.mem_erase.mpr ⟨by
        intro hax
        subst a
        exact hxz ha, hz a ha⟩
  calc
    (threeX X).card ≤ (threeX (X.erase x) ∪ (twoX X).image (fun s => x + s)).card :=
      Finset.card_le_card hsub
    _ ≤ (threeX (X.erase x)).card + ((twoX X).image (fun s => x + s)).card :=
      Finset.card_union_le _ _
    _ = (threeX (X.erase x)).card + (twoX X).card := by
      rw [Finset.card_image_of_injective _ (add_right_injective x)]

/-- The elements of `3X` not lying in `X+δ`. -/
def residual (X : Finset G) (δ : G) : Finset G :=
  threeX X \ ((X.image (fun a => a + δ)) ∩ threeX X)

/-- Deleting `x` controls the residual triple sums by the residual on the
smaller set and the translate `x+2X` with its excluded value `x+δ` removed. -/
lemma residual_card_le_erase_add_twoX_sub_one (X : Finset G) (x δ : G)
    (hδ : δ ∈ twoX X) :
    (residual X δ).card ≤ (residual (X.erase x) δ).card + ((twoX X).card - 1) := by
  classical
  let T := (twoX X).image (fun s => x + s)
  have hxT : x + δ ∈ T := by
    dsimp only [T]
    exact Finset.mem_image.mpr ⟨δ, hδ, rfl⟩
  have hsub : residual X δ ⊆ residual (X.erase x) δ ∪ T.erase (x + δ) := by
    intro s hs
    have hs3 : s ∈ threeX X := (Finset.mem_sdiff.mp hs).1
    have hsnot : s ∉ X.image (fun a => a + δ) := by
      intro h
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mpr ⟨h, hs3⟩)
    rw [threeX, Finset.mem_image] at hs3
    obtain ⟨z, hz, rfl⟩ := hs3
    by_cases hxz : x ∈ z
    · obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem hxz
      obtain ⟨a, u, rfl⟩ := t.exists_eq_cons_of_succ
      obtain ⟨b, v, rfl⟩ := u.exists_eq_cons_of_succ
      have hv : v = Sym.nil := Sym.eq_nil_of_card_zero v
      subst v
      apply Finset.mem_union_right
      apply Finset.mem_erase.mpr
      refine ⟨?_, ?_⟩
      · intro heq
        have heq' : x + (a + b) = x + δ := by
          simpa [tripleSumG, Sym.coe_cons, Sym.coe_nil, Multiset.sum_cons] using heq
        have hab : a + b = δ := add_left_cancel heq' 
        apply hsnot
        rw [Finset.mem_image]
        have hxX : x ∈ X := (Finset.mem_sym_iff.mp hz) x (by simp)
        exact ⟨x, hxX, by simp [hab, tripleSumG, Sym.coe_cons, Sym.coe_nil,
          Multiset.sum_cons]⟩
      · dsimp only [T]
        rw [Finset.mem_image]
        refine ⟨a + b, ?_, by simp [tripleSumG, pairSumG, Sym.coe_cons, Sym.coe_nil,
          Multiset.sum_cons]⟩
        rw [twoX, Finset.mem_image]
        refine ⟨s(a, b), ?_, rfl⟩
        rw [Finset.mk_mem_sym2_iff]
        constructor
        · exact (Finset.mem_sym_iff.mp hz) a (by simp)
        · exact (Finset.mem_sym_iff.mp hz) b (by simp)
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      constructor
      · rw [threeX, Finset.mem_image]
        refine ⟨z, ?_, rfl⟩
        rw [Finset.mem_sym_iff] at hz ⊢
        intro a ha
        exact Finset.mem_erase.mpr ⟨by
          intro hax
          subst a
          exact hxz ha, hz a ha⟩
      · intro hshift
        apply hsnot
        have hshift' := (Finset.mem_inter.mp hshift).1
        rw [Finset.mem_image] at hshift' ⊢
        obtain ⟨a, ha, hsum⟩ := hshift' 
        exact ⟨a, Finset.mem_of_mem_erase ha, hsum⟩
  have hcardT : T.card = (twoX X).card := by
    dsimp only [T]
    exact Finset.card_image_of_injective _ (add_right_injective x)
  calc
    (residual X δ).card ≤ (residual (X.erase x) δ ∪ T.erase (x + δ)).card :=
      Finset.card_le_card hsub
    _ ≤ (residual (X.erase x) δ).card + (T.erase (x + δ)).card :=
      Finset.card_union_le _ _
    _ = (residual (X.erase x) δ).card + ((twoX X).card - 1) := by
      rw [Finset.card_erase_of_mem hxT, hcardT]

/-- The exact finite computation for `4 ≤ K ≤ 8`, valid for every
finite additive relation model in an additive commutative group. -/
def AddBoundsBaseCheckG (G : Type*) [AddCommGroup G] [DecidableEq G] : Prop :=
  ∀ X : Finset G, 4 ≤ X.card → X.card ≤ 8 →
    (twoX X).card ≤ Nat.choose (X.card + 1) 2 - 2 →
    (threeX X).card ≤ Nat.choose (X.card + 2) 3 - 2 * X.card

/-- The integer specialization of the finite base. -/
def AddBoundsBaseCheck : Prop := AddBoundsBaseCheckG ℤ

lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 := Nat.two_mul_choose_two n
    have h6 : 6 * Nat.choose n 2 = 3 * (n * (n - 1)) := by
      omega
    rw [h6]
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_sub_succ, Nat.sub_zero]
        ring

/-- First additive bound for integer sets, conditional only on the paper's
finite `4 ≤ K ≤ 8` computation. -/
theorem additive_bound_two_collisions {G : Type*} [AddCommGroup G] [DecidableEq G]
    (hbase : AddBoundsBaseCheckG G) :
    ∀ K : ℕ, ∀ X : Finset G, X.card = K → 4 ≤ K →
      (twoX X).card ≤ Nat.choose (K + 1) 2 - 2 →
      (threeX X).card ≤ Nat.choose (K + 2) 3 - 2 * K := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro X hXK hK hpair
    by_cases hsmall : K ≤ 8
    · rw [← hXK]
      exact hbase X (by omega) (by omega) (by simpa [hXK] using hpair)
    · have hK9 : 9 ≤ K := by omega
      have hdef : (twoX X).card ≤ X.sym2.card - 2 := by
        rw [Finset.card_sym2, hXK]
        exact hpair
      obtain ⟨x, hxX, p₁, hp₁, p₂, hp₂, h₁₂, hs₁₂,
        p₃, hp₃, p₄, hp₄, h₃₄, hs₃₄⟩ :=
        exists_outside_collision_support X (by omega) hdef
      let B := X.erase x
      have hBcard : B.card = K - 1 := by
        dsimp only [B]
        rw [Finset.card_erase_of_mem hxX, hXK]
      have hpairB : (twoX B).card ≤ Nat.choose (B.card + 1) 2 - 2 := by
        have h := card_image_le_card_sub_two B.sym2 pairSumG hp₁ hp₂ h₁₂ hs₁₂
          hp₃ hp₄ h₃₄ hs₃₄
        rw [Finset.card_sym2] at h
        simpa [twoX] using h
      have hpairB' : (twoX B).card ≤ Nat.choose ((K - 1) + 1) 2 - 2 := by
        simpa [hBcard] using hpairB
      have hrec := ih (K - 1) (by omega) B hBcard (by omega) hpairB' 
      have htri := threeX_card_le_erase_add_twoX X x
      change (threeX X).card ≤ (threeX B).card + (twoX X).card at htri
      have hpascal := Nat.choose_succ_succ (K + 1) 2
      have hC2 : 2 ≤ Nat.choose (K + 1) 2 := by
        have h := Nat.choose_le_choose 2 (show 10 ≤ K + 1 by omega)
        have h0 : Nat.choose 10 2 = 45 := by decide
        rw [h0] at h
        omega
      have hC3 : 2 * (K - 1) ≤ Nat.choose (K + 1) 3 := by
        have h6 := six_mul_choose_three (K + 1)
        simp only [Nat.succ_sub_succ] at h6
        have hfac : 12 ≤ (K + 1) * K := by nlinarith
        have hm := Nat.mul_le_mul_right (K - 1) hfac
        have hcancel : 6 * (2 * (K - 1)) ≤ 6 * Nat.choose (K + 1) 3 := by
          calc
            6 * (2 * (K - 1)) = 12 * (K - 1) := by ring
            _ ≤ (K + 1) * K * (K - 1) := hm
            _ = 6 * Nat.choose (K + 1) 3 := h6.symm
        exact Nat.le_of_mul_le_mul_left hcancel (by norm_num)
      have hCtot : 2 * K ≤ Nat.choose (K + 2) 3 := by
        have h6 := six_mul_choose_three (K + 2)
        simp only [Nat.succ_sub_succ] at h6
        have hfac : 12 ≤ (K + 2) * (K + 1) := by nlinarith
        have hm := Nat.mul_le_mul_right K hfac
        have hcancel : 6 * (2 * K) ≤ 6 * Nat.choose (K + 2) 3 := by
          calc
            6 * (2 * K) = 12 * K := by ring
            _ ≤ (K + 2) * (K + 1) * K := hm
            _ = 6 * Nat.choose (K + 2) 3 := h6.symm
        exact Nat.le_of_mul_le_mul_left hcancel (by norm_num)
      have hkm1 : K - 1 + 1 = K := by omega
      have hkm2 : K - 1 + 2 = K + 1 := by omega
      rw [hkm1] at hpairB'
      rw [hkm2] at hrec
      change Nat.choose (K + 2) 3 = Nat.choose (K + 1) 2 + Nat.choose (K + 1) 3 at hpascal
      omega

/-- Integer specialization of the first additive induction. -/
theorem additive_bound_two_collisions_int (hbase : AddBoundsBaseCheck) :
    ∀ K : ℕ, ∀ X : Finset ℤ, X.card = K → 4 ≤ K →
      (twoX X).card ≤ Nat.choose (K + 1) 2 - 2 →
      (threeX X).card ≤ Nat.choose (K + 2) 3 - 2 * K :=
  additive_bound_two_collisions hbase

/-- The exact finite computation for the residual bound at `4 ≤ K ≤ 6`. -/
def AddBoundsSecondBaseCheckG (G : Type*) [AddCommGroup G] [DecidableEq G] : Prop :=
  ∀ X : Finset G, 4 ≤ X.card → X.card ≤ 6 → ∀ δ : G,
    (twoX X).card ≤ Nat.choose (X.card + 1) 2 - 1 → δ ∈ twoX X →
    (residual X δ).card ≤ Nat.choose (X.card + 2) 3 - 2 * X.card

/-- The integer specialization of the second finite base. -/
def AddBoundsSecondBaseCheck : Prop := AddBoundsSecondBaseCheckG ℤ

/-- One pair collision and a representation of `δ` have at most six elements
in their support. -/
lemma exists_outside_pair_and_delta_support (X : Finset G) (δ : G) (hK : 7 ≤ X.card)
    (hdef : (twoX X).card ≤ X.sym2.card - 1) (hδ : δ ∈ twoX X) :
    ∃ x ∈ X, ∃ p₁ ∈ (X.erase x).sym2, ∃ p₂ ∈ (X.erase x).sym2,
      p₁ ≠ p₂ ∧ pairSumG p₁ = pairSumG p₂ ∧ δ ∈ twoX (X.erase x) := by
  classical
  have hmaps : Set.MapsTo pairSumG (X.sym2 : Set (Sym2 G))
      ((twoX X : Finset G) : Set G) := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, h₁₂, hs₁₂⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := X.sym2) (t := twoX X)
      (by
        have hpos : 0 < X.sym2.card := by
          rw [Finset.card_sym2]
          have h := Nat.choose_le_choose 2 (show 8 ≤ X.card + 1 by omega)
          have h0 : Nat.choose 8 2 = 28 := by decide
          rw [h0] at h
          omega
        omega) hmaps
  rw [twoX, Finset.mem_image] at hδ
  obtain ⟨t, ht, htsum⟩ := hδ
  let U := (p₁.toFinset ∪ p₂.toFinset) ∪ t.toFinset
  have hU : U.card ≤ 6 := by
    have h₁ := card_sym2_toFinset_le_two p₁
    have h₂ := card_sym2_toFinset_le_two p₂
    have ht₂ := card_sym2_toFinset_le_two t
    have hleft := Finset.card_union_le (p₁.toFinset ∪ p₂.toFinset) t.toFinset
    have h12 := Finset.card_union_le p₁.toFinset p₂.toFinset
    dsimp only [U]
    omega
  obtain ⟨x, hxX, hxU⟩ : ∃ x ∈ X, x ∉ U := by
    by_contra h
    push Not at h
    have hsub : X ⊆ U := h
    have := Finset.card_le_card hsub
    omega
  have hmem : ∀ p : Sym2 G, p ∈ X.sym2 → x ∉ p.toFinset → p ∈ (X.erase x).sym2 := by
    intro p hp hxp
    rw [Finset.mem_sym2_iff] at hp ⊢
    intro a ha
    exact Finset.mem_erase.mpr ⟨by
      intro hax
      subst a
      exact hxp (Sym2.mem_toFinset.mpr ha), hp a ha⟩
  have hx₁ : x ∉ p₁.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  have hx₂ : x ∉ p₂.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  have hxt : x ∉ t.toFinset := by
    intro hx
    exact hxU (by simp [U, hx])
  refine ⟨x, hxX, p₁, hmem p₁ hp₁ hx₁, p₂, hmem p₂ hp₂ hx₂, h₁₂, hs₁₂, ?_⟩
  rw [twoX, Finset.mem_image]
  exact ⟨t, hmem t ht hxt, htsum⟩

/-- Second additive bound for integer sets, conditional on its exact
`4 ≤ K ≤ 6` finite computation. -/
theorem additive_bound_one_collision {G : Type*} [AddCommGroup G] [DecidableEq G]
    (hbase : AddBoundsSecondBaseCheckG G) :
    ∀ K : ℕ, ∀ X : Finset G, X.card = K → 4 ≤ K → ∀ δ : G,
      (twoX X).card ≤ Nat.choose (K + 1) 2 - 1 → δ ∈ twoX X →
      (residual X δ).card ≤ Nat.choose (K + 2) 3 - 2 * K := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro X hXK hK δ hpair hδ
    by_cases hsmall : K ≤ 6
    · rw [← hXK]
      exact hbase X (by omega) (by omega) δ (by simpa [hXK] using hpair) hδ
    · have hK7 : 7 ≤ K := by omega
      have hdef : (twoX X).card ≤ X.sym2.card - 1 := by
        rw [Finset.card_sym2, hXK]
        exact hpair
      obtain ⟨x, hxX, p₁, hp₁, p₂, hp₂, h₁₂, hs₁₂, hδB⟩ :=
        exists_outside_pair_and_delta_support X δ (by omega) hdef hδ
      let B := X.erase x
      have hBcard : B.card = K - 1 := by
        dsimp only [B]
        rw [Finset.card_erase_of_mem hxX, hXK]
      have hpairB : (twoX B).card ≤ Nat.choose (B.card + 1) 2 - 1 := by
        have h := card_image_le_card_sub_one B.sym2 pairSumG hp₁ hp₂ h₁₂ hs₁₂
        rw [Finset.card_sym2] at h
        simpa [twoX] using h
      have hpairB' : (twoX B).card ≤ Nat.choose ((K - 1) + 1) 2 - 1 := by
        simpa [hBcard] using hpairB
      have hδB' : δ ∈ twoX B := hδB
      have hrec := ih (K - 1) (by omega) B hBcard (by omega) δ hpairB' hδB'
      have htri := residual_card_le_erase_add_twoX_sub_one X x δ hδ
      change (residual X δ).card ≤ (residual B δ).card + ((twoX X).card - 1) at htri
      have hpascal := Nat.choose_succ_succ (K + 1) 2
      have hC2 : 2 ≤ Nat.choose (K + 1) 2 := by
        have h := Nat.choose_le_choose 2 (show 8 ≤ K + 1 by omega)
        have h0 : Nat.choose 8 2 = 28 := by decide
        rw [h0] at h
        omega
      have hC3 : 2 * (K - 1) ≤ Nat.choose (K + 1) 3 := by
        have h6 := six_mul_choose_three (K + 1)
        simp only [Nat.succ_sub_succ] at h6
        have hfac : 12 ≤ (K + 1) * K := by nlinarith
        have hm := Nat.mul_le_mul_right (K - 1) hfac
        have hcancel : 6 * (2 * (K - 1)) ≤ 6 * Nat.choose (K + 1) 3 := by
          calc
            6 * (2 * (K - 1)) = 12 * (K - 1) := by ring
            _ ≤ (K + 1) * K * (K - 1) := hm
            _ = 6 * Nat.choose (K + 1) 3 := h6.symm
        exact Nat.le_of_mul_le_mul_left hcancel (by norm_num)
      have hCtot : 2 * K ≤ Nat.choose (K + 2) 3 := by
        have h6 := six_mul_choose_three (K + 2)
        simp only [Nat.succ_sub_succ] at h6
        have hfac : 12 ≤ (K + 2) * (K + 1) := by nlinarith
        have hm := Nat.mul_le_mul_right K hfac
        have hcancel : 6 * (2 * K) ≤ 6 * Nat.choose (K + 2) 3 := by
          calc
            6 * (2 * K) = 12 * K := by ring
            _ ≤ (K + 2) * (K + 1) * K := hm
            _ = 6 * Nat.choose (K + 2) 3 := h6.symm
        exact Nat.le_of_mul_le_mul_left hcancel (by norm_num)
      have hkm1 : K - 1 + 1 = K := by omega
      have hkm2 : K - 1 + 2 = K + 1 := by omega
      rw [hkm1] at hpairB'
      rw [hkm2] at hrec
      change Nat.choose (K + 2) 3 = Nat.choose (K + 1) 2 + Nat.choose (K + 1) 3 at hpascal
      omega

/-- Universal finite-base predicates for the full additive-group statements. -/
def UniversalAddBoundsFiniteCheck.{u} : Prop :=
  (∀ (G : Type u) [AddCommGroup G] [DecidableEq G], AddBoundsBaseCheckG G) ∧
  (∀ (G : Type u) [AddCommGroup G] [DecidableEq G], AddBoundsSecondBaseCheckG G)

/-- **Paper 15, `prop:addbounds`**, with its two finite relation-model base
computations made explicit.  Torsion-freeness is not needed by this proof. -/
theorem prop_addbounds (hcheck : UniversalAddBoundsFiniteCheck.{u})
    {G : Type u} [AddCommGroup G] [DecidableEq G] {K : ℕ} (X : Finset G)
    (hXK : X.card = K) (hK : 4 ≤ K) :
    ((twoX X).card ≤ Nat.choose (K + 1) 2 - 2 →
      (threeX X).card ≤ Nat.choose (K + 2) 3 - 2 * K) ∧
    ((twoX X).card ≤ Nat.choose (K + 1) 2 - 1 → ∀ δ : G, δ ∈ twoX X →
      (residual X δ).card ≤ Nat.choose (K + 2) 3 - 2 * K) := by
  exact ⟨additive_bound_two_collisions (hcheck.1 G) K X hXK hK,
    (fun hpair δ => additive_bound_one_collision (hcheck.2 G) K X hXK hK δ hpair)⟩

/-- Integer specialization of the second additive induction. -/
theorem additive_bound_one_collision_int (hbase : AddBoundsSecondBaseCheck) :
    ∀ K : ℕ, ∀ X : Finset ℤ, X.card = K → 4 ≤ K → ∀ δ : ℤ,
      (twoX X).card ≤ Nat.choose (K + 1) 2 - 1 → δ ∈ twoX X →
      (residual X δ).card ≤ Nat.choose (K + 2) 3 - 2 * K :=
  additive_bound_one_collision hbase

/-- Both finite computations used in `prop:addbounds` for integer sets. -/
def AddBoundsFiniteCheck : Prop := AddBoundsBaseCheck ∧ AddBoundsSecondBaseCheck

/-- Integer-set form of **`prop:addbounds`**, conditional on the exact finite
computations for `4 ≤ K ≤ 8` and `4 ≤ K ≤ 6`. -/
theorem prop_addbounds_int (hcheck : AddBoundsFiniteCheck) {K : ℕ} (X : Finset ℤ)
    (hXK : X.card = K) (hK : 4 ≤ K) :
    ((twoX X).card ≤ Nat.choose (K + 1) 2 - 2 →
      (threeX X).card ≤ Nat.choose (K + 2) 3 - 2 * K) ∧
    ((twoX X).card ≤ Nat.choose (K + 1) 2 - 1 → ∀ δ : ℤ, δ ∈ twoX X →
      (residual X δ).card ≤ Nat.choose (K + 2) 3 - 2 * K) := by
  exact ⟨additive_bound_two_collisions_int hcheck.1 K X hXK hK,
    (fun hpair δ => additive_bound_one_collision_int hcheck.2 K X hXK hK δ hpair)⟩

end Paper15.Concentrated

#print axioms Paper15.Concentrated.additive_bound_two_collisions_int
#print axioms Paper15.Concentrated.additive_bound_one_collision_int
#print axioms Paper15.Concentrated.prop_addbounds
#print axioms Paper15.Concentrated.UniversalAddBoundsFiniteCheck
#print axioms Paper15.Concentrated.prop_addbounds_int
