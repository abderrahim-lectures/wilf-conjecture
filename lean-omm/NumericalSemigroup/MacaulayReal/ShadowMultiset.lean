import NumericalSemigroup.MacaulayReal.ShadowTheorem1

/-!
# Kruskal–Macaulay lower shadow bound for monomials (multiset form)

For a finite family `A` of `d`-element multisets over a type `α` with decidable
equality, the shadow `mshadow A` consists of all multisets `m.erase x` with
`m ∈ A`, `x ∈ m`.  We prove

  `kmShadow d A.card ≤ (mshadow A).card`

by the induction of Ábrego–Fernández-Merchant–Llano, using Theorem 1
(`kmShadow_add_ge_aux`).
-/

namespace NumericalSemigroup.Macaulay

open Multiset

variable {α : Type*} [DecidableEq α]

/-- Deleting one element from each multiset of a family. -/
noncomputable def mshadow (A : Finset (Multiset α)) : Finset (Multiset α) :=
  A.biUnion fun m => m.toFinset.image fun x => m.erase x

lemma mem_mshadow {A : Finset (Multiset α)} {n : Multiset α} :
    n ∈ mshadow A ↔ ∃ m ∈ A, ∃ x ∈ m, n = m.erase x := by
  classical
  simp only [mshadow, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨m, hm, x, hx, rfl⟩
  · rintro ⟨m, hm, x, hx, rfl⟩
    exact ⟨m, hm, x, hx, rfl⟩

lemma mshadow_mono {A C : Finset (Multiset α)} (h : A ⊆ C) :
    mshadow A ⊆ mshadow C := by
  intro n hn
  rw [mem_mshadow] at hn ⊢
  rcases hn with ⟨m, hm, x, hx, rfl⟩
  exact ⟨m, h hm, x, hx, rfl⟩

lemma erase_inj_on_mem {m n : Multiset α} {x : α} (hm : x ∈ m) (hn : x ∈ n)
    (h : m.erase x = n.erase x) : m = n := by
  calc m = x ::ₘ m.erase x := (Multiset.cons_erase hm).symm
    _ = x ::ₘ n.erase x := by rw [h]
    _ = n := Multiset.cons_erase hn

/-- The part of `A` containing `x`. -/
noncomputable def A1 (x : α) (A : Finset (Multiset α)) : Finset (Multiset α) :=
  A.filter fun m => x ∈ m

/-- The part of `A` not containing `x`. -/
noncomputable def A2 (x : α) (A : Finset (Multiset α)) : Finset (Multiset α) :=
  A.filter fun m => x ∉ m

/-- Deleting one `x` from the elements of `A` that contain `x`. -/
noncomputable def Bfam (x : α) (A : Finset (Multiset α)) : Finset (Multiset α) :=
  (A1 x A).image fun m => m.erase x

lemma mem_A1 {x : α} {A : Finset (Multiset α)} {m : Multiset α} :
    m ∈ A1 x A ↔ m ∈ A ∧ x ∈ m := by
  simp [A1]

lemma mem_A2 {x : α} {A : Finset (Multiset α)} {m : Multiset α} :
    m ∈ A2 x A ↔ m ∈ A ∧ x ∉ m := by
  simp [A2]

lemma mem_Bfam {x : α} {A : Finset (Multiset α)} {n : Multiset α} :
    n ∈ Bfam x A ↔ ∃ m ∈ A, x ∈ m ∧ n = m.erase x := by
  classical
  simp only [Bfam, Finset.mem_image, mem_A1]
  constructor
  · rintro ⟨m, ⟨hmA, hxm⟩, rfl⟩
    exact ⟨m, hmA, hxm, rfl⟩
  · rintro ⟨m, hmA, hxm, rfl⟩
    exact ⟨m, ⟨hmA, hxm⟩, rfl⟩

lemma card_A1_add_A2 (x : α) (A : Finset (Multiset α)) :
    (A1 x A).card + (A2 x A).card = A.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun m => x ∈ m)
  simpa [A1, A2] using h

lemma card_Bfam (x : α) (A : Finset (Multiset α)) :
    (Bfam x A).card = (A1 x A).card := by
  classical
  unfold Bfam
  apply Finset.card_image_of_injOn
  intro m hm n hn hmn
  exact erase_inj_on_mem (mem_A1.mp hm).2 (mem_A1.mp hn).2 hmn

/-- The shadow decomposition at a letter `x` present in at least one element. -/
lemma mshadow_decomp (x : α) (A : Finset (Multiset α)) :
    mshadow A =
      (mshadow (A2 x A) ∪ (Bfam x A).filter (fun n => x ∉ n))
        ∪ (mshadow (Bfam x A)).image (fun n => x ::ₘ n) := by
  classical
  ext n
  simp only [mem_mshadow, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    mem_A2, mem_Bfam]
  constructor
  · rintro ⟨m, hmA, y, hym, rfl⟩
    by_cases hxm : x ∈ m
    · by_cases hyx : y = x
      · cases hyx
        by_cases hxn : x ∈ m.erase x
        · right
          refine ⟨(m.erase x).erase x, ⟨m.erase x, ⟨m, hmA, hxm, rfl⟩, x, hxn, rfl⟩, ?_⟩
          exact Multiset.cons_erase hxn
        · left; right
          exact ⟨⟨m, hmA, hxm, rfl⟩, hxn⟩
      · right
        have hxerase : x ∈ m.erase y := (Multiset.mem_erase_of_ne (Ne.symm hyx)).mpr hxm
        have hyerase : y ∈ m.erase x := (Multiset.mem_erase_of_ne hyx).mpr hym
        refine ⟨(m.erase y).erase x, ⟨m.erase x, ⟨m, hmA, hxm, rfl⟩, y, hyerase, ?_⟩, ?_⟩
        · exact Multiset.erase_comm m y x
        · exact Multiset.cons_erase hxerase
    · left; left
      exact ⟨m, ⟨hmA, hxm⟩, y, hym, rfl⟩
  · intro hn
    rcases hn with (⟨m, ⟨hmA, hxm⟩, y, hym, rfl⟩ | ⟨⟨m, hmA, hxm, rfl⟩, hxn⟩)
      | ⟨h, hmemB, rfl⟩
    · exact ⟨m, hmA, y, hym, rfl⟩
    · exact ⟨m, hmA, x, hxm, rfl⟩
    · rcases hmemB with ⟨b, hbB, y, hyb, rfl⟩
      rcases hbB with ⟨m, hmA, hxm, rfl⟩
      by_cases hyx : y = x
      · cases hyx
        have heq : x ::ₘ (m.erase x).erase x = m.erase x := Multiset.cons_erase hyb
        rw [heq]
        exact ⟨m, hmA, x, hxm, rfl⟩
      · have hym : y ∈ m := Multiset.mem_of_mem_erase hyb
        have heq : x ::ₘ (m.erase x).erase y = m.erase y := by
          calc x ::ₘ (m.erase x).erase y = (x ::ₘ m.erase x).erase y :=
                (Multiset.erase_cons_tail (a := y) (b := x) (s := m.erase x) (Ne.symm hyx)).symm
            _ = m.erase y := by rw [Multiset.cons_erase hxm]
        rw [heq]
        exact ⟨m, hmA, y, hym, rfl⟩

/-- The two pieces of the shadow decomposition are disjoint. -/
lemma disjoint_shadow_pieces (x : α) (A : Finset (Multiset α)) :
    Disjoint (mshadow (A2 x A) ∪ (Bfam x A).filter (fun n => x ∉ n))
      ((mshadow (Bfam x A)).image (fun n => x ::ₘ n)) := by
  classical
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  rw [← hab] at hb
  have hax : x ∉ a := by
    rcases Finset.mem_union.mp ha with h1 | h2
    · rw [mem_mshadow] at h1
      rcases h1 with ⟨m, hm, y, hy, rfl⟩
      intro hxb
      have hxm : x ∈ m := Multiset.mem_of_mem_erase hxb
      exact (mem_A2.mp hm).2 hxm
    · exact (Finset.mem_filter.mp h2).2
  rcases Finset.mem_image.mp hb with ⟨h, hh, rfl⟩
  exact hax (Multiset.mem_cons_self x h)

/-- Elements of `B` still containing `x` inject into the shadow of `B`. -/
lemma card_B1_le_mshadow_B (x : α) (A : Finset (Multiset α)) :
    ((Bfam x A).filter (fun n => x ∈ n)).card ≤ (mshadow (Bfam x A)).card := by
  classical
  let B1 := (Bfam x A).filter (fun n => x ∈ n)
  have hinj : Set.InjOn (fun b : Multiset α => b.erase x) (B1 : Set (Multiset α)) := by
    intro b hb c hc hbc
    have hxb : x ∈ b := (Finset.mem_filter.mp hb).2
    have hxc : x ∈ c := (Finset.mem_filter.mp hc).2
    exact erase_inj_on_mem hxb hxc hbc
  have himg : B1.image (fun b : Multiset α => b.erase x) ⊆ mshadow (Bfam x A) := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨b, hb, rfl⟩
    have hbB : b ∈ Bfam x A := (Finset.mem_filter.mp hb).1
    have hxb : x ∈ b := (Finset.mem_filter.mp hb).2
    exact (mem_mshadow).mpr ⟨b, hbB, x, hxb, rfl⟩
  calc B1.card = (B1.image (fun b : Multiset α => b.erase x)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (mshadow (Bfam x A)).card := Finset.card_le_card himg

/-- Main lower shadow bound for families of `d`-multisets. -/
theorem card_mshadow_ge_kmShadow_aux :
    ∀ (N : ℕ) (A : Finset (Multiset α)) (d : ℕ),
      d + A.card ≤ N → (∀ m ∈ A, Multiset.card m = d) →
        kmShadow d A.card ≤ (mshadow A).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A d hN hA
    by_cases hAempty : A = ∅
    · subst hAempty
      have hms : mshadow (∅ : Finset (Multiset α)) = ∅ := by simp [mshadow]
      rw [Finset.card_empty, hms, Finset.card_empty]
      by_cases hd : d = 0
      · subst hd; simp [kmShadow]
      · rw [kmShadow_zero d (by omega)]
    · by_cases hd0 : d = 0
      · subst hd0
        have hzero : ∀ m ∈ A, m = 0 := by
          intro m hm
          exact Multiset.card_eq_zero.mp (by simpa using hA m hm)
        have hms : mshadow A = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro n hn
          rw [mem_mshadow] at hn
          rcases hn with ⟨m, hm, x, hx, rfl⟩
          rw [hzero m hm] at hx
          simp at hx
        rw [hms]
        simp [kmShadow]
      · have hdpos : 1 ≤ d := by omega
        have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
        obtain ⟨m0, hm0⟩ := hAne
        have hcard0 : m0.card = d := hA m0 hm0
        have hpos0 : 0 < m0.card := by omega
        obtain ⟨x, hxm0⟩ := Multiset.card_pos_iff_exists_mem.mp hpos0
        have hA1ne : (A1 x A).Nonempty := ⟨m0, mem_A1.mpr ⟨hm0, hxm0⟩⟩
        have hA1pos : 0 < (A1 x A).card := Finset.card_pos.mpr hA1ne
        have hpart := card_A1_add_A2 x A
        have hBcard : (Bfam x A).card = (A1 x A).card := card_Bfam x A
        have hA2_deg : ∀ m ∈ A2 x A, Multiset.card m = d := by
          intro m hm; exact hA m (mem_A2.mp hm).1
        have hB_deg : ∀ n ∈ Bfam x A, Multiset.card n = d - 1 := by
          intro n hn
          rcases mem_Bfam.mp hn with ⟨m, hmA, hxm, rfl⟩
          have hc := Multiset.card_erase_add_one hxm
          rw [hA m hmA] at hc
          omega
        have hA2_lt : d + (A2 x A).card < N := by omega
        have hB_lt : (d - 1) + (Bfam x A).card < N := by omega
        have ihA2 := ih (d + (A2 x A).card) hA2_lt (A2 x A) d (by omega) hA2_deg
        have ihB := ih ((d - 1) + (Bfam x A).card) hB_lt (Bfam x A) (d - 1) (by omega) hB_deg
        have hcard_mshadow : (mshadow A).card =
            (mshadow (A2 x A) ∪ (Bfam x A).filter (fun n => x ∉ n)).card +
            (mshadow (Bfam x A)).card := by
          rw [mshadow_decomp x A, Finset.card_union_of_disjoint (disjoint_shadow_pieces x A)]
          congr 1
          rw [Finset.card_image_of_injOn]
          intro b _ c _ hbc
          exact (Multiset.cons_inj_right x).mp hbc
        by_cases hcase : kmShadow d A.card ≤ (Bfam x A).card
        · -- Case 1
          have hB1 := card_B1_le_mshadow_B x A
          have hBsplit := Finset.card_filter_add_card_filter_not
            (s := Bfam x A) (p := fun n => x ∈ n)
          have hT1 : ((Bfam x A).filter (fun n => x ∉ n)).card ≤
              (mshadow (A2 x A) ∪ (Bfam x A).filter (fun n => x ∉ n)).card :=
            Finset.card_le_card (Finset.subset_union_right)
          omega
        · -- Case 2
          have hlt : (Bfam x A).card < kmShadow d A.card := Nat.lt_of_not_ge hcase
          have hBleA : (Bfam x A).card ≤ A.card := by omega
          have hdK : d - 1 + 1 = d := by omega
          have hT := kmShadow_add_ge_aux (d - 1) (n := A.card) (a := (Bfam x A).card) hBleA (by simpa [hdK] using hlt)
          rw [hdK] at hT
          have hsub : A.card - (Bfam x A).card = (A2 x A).card := by omega
          rw [hsub] at hT
          have hA2le : (mshadow (A2 x A)).card ≤
              (mshadow (A2 x A) ∪ (Bfam x A).filter (fun n => x ∉ n)).card :=
            Finset.card_le_card (Finset.subset_union_left)
          omega

theorem card_mshadow_ge_kmShadow {d : ℕ} (A : Finset (Multiset α))
    (hA : ∀ m ∈ A, Multiset.card m = d) :
    kmShadow d A.card ≤ (mshadow A).card :=
  card_mshadow_ge_kmShadow_aux (d + A.card) A d (le_refl _) hA

end NumericalSemigroup.Macaulay
