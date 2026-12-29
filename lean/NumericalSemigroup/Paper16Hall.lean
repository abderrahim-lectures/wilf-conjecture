import NumericalSemigroup.Paper16Poset

/-!
# Paper 16: Hall's chain formula

This module proves Hall's chain expansion for the Möbius function of a finite
poset and prepares the reduced Möbius identities of Section 6.
-/

open scoped BigOperators
open Finset

namespace NumericalSemigroup
namespace Paper16

noncomputable section

section Hall

variable {P : Type*} [PartialOrder P] [Fintype P]
attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

lemma neg_one_pow_eq_neg_sub_one {n : ℕ} (hn : 0 < n) :
    (-1 : ℤ) ^ n = - (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one, pow_succ]
  ring

/-- A canonical maximal element of a nonempty finite set. -/
noncomputable def chainMax (s : Finset P) (hs : s.Nonempty) : P :=
  Classical.choose (s.exists_maximal hs)

lemma chainMax_mem (s : Finset P) (hs : s.Nonempty) : chainMax s hs ∈ s :=
  (Classical.choose_spec (s.exists_maximal hs)).1

lemma chainMax_ge {s : Finset P} (hs : s.Nonempty) (hchain : IsChain s) {a : P}
    (ha : a ∈ s) : a ≤ chainMax s hs := by
  have hmax := Classical.choose_spec (s.exists_maximal hs)
  have hmem := chainMax_mem s hs
  rcases hchain a ha (chainMax s hs) hmem with h | h
  · exact h
  · exact hmax.2 (y := a) ha h

lemma chainMax_eq_of_ge {s : Finset P} (hs : s.Nonempty) (hchain : IsChain s)
    {z : P} (hz : z ∈ s) (hzmax : ∀ a ∈ s, a ≤ z) : chainMax s hs = z := by
  have h1 : chainMax s hs ≤ z := hzmax _ (chainMax_mem s hs)
  have h2 : z ≤ chainMax s hs := chainMax_ge hs hchain hz
  exact le_antisymm h1 h2

/-- The Hall chain-sum recursion: for `x < y`, removing the maximum `y` from a
chain gives a chain ending at some `z ∈ [x,y)`. -/
lemma HallSum_rec {x y : P} (hxy : x < y) :
    HallSum (P := P) x y = -∑ z ∈ Finset.Ico x y, HallSum (P := P) x z := by
  classical
  let F : Finset (Finset P) := HallFam (P := P) x y
  let T : Finset (Σ z : P, Finset P) :=
    (Finset.Ico x y).sigma (fun z => HallFam (P := P) x z)
  have hy_mem : ∀ {s : Finset P}, s ∈ F → y ∈ s := by
    intro s hs; exact (mem_HallFam.mp hs).2.2.1
  have hx_mem : ∀ {s : Finset P}, s ∈ F → x ∈ s := by
    intro s hs; exact (mem_HallFam.mp hs).2.1
  have hsub_Icc : ∀ {s : Finset P}, s ∈ F → s ⊆ Finset.Icc x y := by
    intro s hs; exact (mem_HallFam.mp hs).2.2.2
  have hchainF : ∀ {s : Finset P}, s ∈ F → IsChain s := by
    intro s hs; exact (mem_HallFam.mp hs).1
  have hbase : ({x, y} : Finset P) ∈ F := by
    rw [mem_HallFam]
    refine ⟨?_, by simp, by simp, ?_⟩
    · intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]; exact Or.inl le_rfl
      · rw [ha, hb]; exact Or.inl (le_of_lt hxy)
      · rw [ha, hb]; exact Or.inr (le_of_lt hxy)
      · rw [ha, hb]; exact Or.inl le_rfl
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha
      · rw [ha]; exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hxy⟩
      · rw [ha]; exact Finset.mem_Icc.mpr ⟨le_of_lt hxy, le_rfl⟩
  -- forward map: remove y and take the canonical maximal element
  let i : {s : Finset P // s ∈ F} → (Σ z : P, Finset P) := fun s =>
    let d := s.1.erase y
    have hd : d.Nonempty := by
      refine ⟨x, ?_⟩
      rw [Finset.mem_erase]
      exact ⟨ne_of_lt hxy, hx_mem s.2⟩
    ⟨chainMax d hd, d⟩
  -- backward map: insert y
  let j : (Σ z : P, Finset P) → {s : Finset P // s ∈ F} := fun p =>
    if hp : p ∈ T then
      have hp' := Finset.mem_sigma.mp hp
      have hzI : p.1 ∈ Finset.Ico x y := hp'.1
      have hzle : p.1 ≤ y := le_of_lt (Finset.mem_Ico.mp hzI).2
      have hdl := mem_HallFam.mp hp'.2
      have hdchain : IsChain p.2 := hdl.1
      have hxpd : x ∈ p.2 := hdl.2.1
      have hdsub : p.2 ⊆ Finset.Icc x p.1 := hdl.2.2.2
      have hinsert : insert y p.2 ∈ F := by
        rw [mem_HallFam]
        refine ⟨?_, ?_, by simp, ?_⟩
        · intro a ha b hb
          simp only [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact Or.inl le_rfl
          · exact Or.inr ((Finset.mem_Icc.mp (hdsub hb)).2.trans hzle)
          · exact Or.inl ((Finset.mem_Icc.mp (hdsub ha)).2.trans hzle)
          · exact hdchain a ha b hb
        · simp [hxpd]
        · intro a ha
          simp only [Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · exact Finset.mem_Icc.mpr ⟨le_of_lt hxy, le_rfl⟩
          · have ha' := Finset.mem_Icc.mp (hdsub ha)
            exact Finset.mem_Icc.mpr ⟨ha'.1, ha'.2.trans hzle⟩
      ⟨insert y p.2, hinsert⟩
    else ⟨{x, y}, hbase⟩
  -- membership of i
  have hi_mem : ∀ s : {s : Finset P // s ∈ F}, i s ∈ T := by
    intro s
    dsimp only [i]
    set d := s.1.erase y
    have hxmem : x ∈ s.1 := hx_mem s.2
    have hd : d.Nonempty := by
      refine ⟨x, ?_⟩
      rw [Finset.mem_erase]
      exact ⟨ne_of_lt hxy, hxmem⟩
    set z := chainMax d hd
    have hdsub_s : d ⊆ s.1 := Finset.erase_subset _ _
    have hdchain : IsChain d := by
      intro a ha b hb
      exact hchainF s.2 a (hdsub_s ha) b (hdsub_s hb)
    have hz_d : z ∈ d := chainMax_mem d hd
    have hz_s : z ∈ s.1 := hdsub_s hz_d
    have hz_ne : z ≠ y := (Finset.mem_erase.mp hz_d).1
    have hzIcc := Finset.mem_Icc.mp (hsub_Icc s.2 hz_s)
    have hzIco : z ∈ Finset.Ico x y := by
      rw [Finset.mem_Ico]
      exact ⟨hzIcc.1, lt_of_le_of_ne hzIcc.2 hz_ne⟩
    have hdHall : d ∈ HallFam (P := P) x z := by
      rw [mem_HallFam]
      refine ⟨hdchain, ?_, hz_d, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨ne_of_lt hxy, hxmem⟩
      · intro a ha
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp (hsub_Icc s.2 (hdsub_s ha))).1,
          chainMax_ge hd hdchain ha⟩
    rw [Finset.mem_sigma]
    exact ⟨hzIco, hdHall⟩
  -- membership of j
  have hj_mem : ∀ p : (Σ z : P, Finset P), p ∈ T → j p ∈ F.attach := by
    intro p hp
    simp only [j, dif_pos hp]
    exact Finset.mem_attach F _
  -- left inverse
  have hleft : ∀ s : {s : Finset P // s ∈ F}, j (i s) = s := by
    intro s
    have hsF : s.1 ∈ F := s.2
    have hy : y ∈ s.1 := hy_mem hsF
    have hxmem : x ∈ s.1 := hx_mem hsF
    dsimp only [i]
    set d := s.1.erase y
    have hd : d.Nonempty := by
      refine ⟨x, ?_⟩
      rw [Finset.mem_erase]
      exact ⟨ne_of_lt hxy, hxmem⟩
    set z := chainMax d hd
    have hdsub_s : d ⊆ s.1 := Finset.erase_subset _ _
    have hdchain : IsChain d := by
      intro a ha b hb
      exact hchainF hsF a (hdsub_s ha) b (hdsub_s hb)
    have hz_d : z ∈ d := chainMax_mem d hd
    have hz_s : z ∈ s.1 := hdsub_s hz_d
    have hz_ne : z ≠ y := (Finset.mem_erase.mp hz_d).1
    have hzIcc := Finset.mem_Icc.mp (hsub_Icc hsF hz_s)
    have hzIco : z ∈ Finset.Ico x y := by
      rw [Finset.mem_Ico]
      exact ⟨hzIcc.1, lt_of_le_of_ne hzIcc.2 hz_ne⟩
    have hdHall : d ∈ HallFam (P := P) x z := by
      rw [mem_HallFam]
      refine ⟨hdchain, ?_, hz_d, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨ne_of_lt hxy, hxmem⟩
      · intro a ha
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp (hsub_Icc hsF (hdsub_s ha))).1,
          chainMax_ge hd hdchain ha⟩
    have hmemT : (⟨z, d⟩ : Σ z : P, Finset P) ∈ T := by
      rw [Finset.mem_sigma]
      exact ⟨hzIco, hdHall⟩
    have hmemT' : (⟨z, (s.1.erase y)⟩ : Σ z : P, Finset P) ∈ T := hmemT
    simp only [j, dif_pos hmemT']
    apply Subtype.ext
    simp only [Finset.insert_erase hy]
  -- right inverse
  have hright : ∀ p : (Σ z : P, Finset P), p ∈ T → i (j p) = p := by
    intro p hp
    obtain ⟨z, d⟩ := p
    have hp' := Finset.mem_sigma.mp hp
    have hzI : z ∈ Finset.Ico x y := hp'.1
    have hdl := mem_HallFam.mp hp'.2
    have hdchain : IsChain d := hdl.1
    have hz_d : z ∈ d := hdl.2.2.1
    have hzlt : z < y := (Finset.mem_Ico.mp hzI).2
    have hdsub : d ⊆ Finset.Icc x z := hdl.2.2.2
    have hy_not_d : y ∉ d := by
      intro hyd
      have hle := (Finset.mem_Icc.mp (hdsub hyd)).2
      exact (not_le_of_gt hzlt) hle
    have hmemT : (⟨z, d⟩ : Σ z : P, Finset P) ∈ T := by
      rw [Finset.mem_sigma]; exact ⟨hzI, hp'.2⟩
    have hj_memF : insert y d ∈ F := by
      have hval := (j ⟨z, d⟩).2
      simpa only [j, dif_pos hmemT] using hval
    have hj_eq : j ⟨z, d⟩ = ⟨insert y d, hj_memF⟩ := by
      apply Subtype.ext
      simp only [j, dif_pos hmemT]
    rw [hj_eq]
    dsimp only [i]
    have herase : (insert y d).erase y = d := Finset.erase_insert hy_not_d
    have hdne : d.Nonempty := ⟨z, hz_d⟩
    have hzmax : ∀ a ∈ d, a ≤ z := fun a ha => (Finset.mem_Icc.mp (hdsub ha)).2
    let s' := (insert y d).erase y
    have hs'ne : s'.Nonempty := by
      simp only [s', herase]
      exact hdne
    have hs'chain : IsChain s' := by
      intro a ha b hb
      have ha' : a ∈ d := by
        have hnot : a ≠ y := (Finset.mem_erase.mp ha).1
        have hin : a ∈ insert y d := (Finset.mem_erase.mp ha).2
        rcases Finset.mem_insert.mp hin with h | h
        · exact False.elim (hnot h)
        · exact h
      have hb' : b ∈ d := by
        have hnot : b ≠ y := (Finset.mem_erase.mp hb).1
        have hin : b ∈ insert y d := (Finset.mem_erase.mp hb).2
        rcases Finset.mem_insert.mp hin with h | h
        · exact False.elim (hnot h)
        · exact h
      exact hdchain a ha' b hb'
    have hz_s' : z ∈ s' := by
      simp only [s', herase]
      exact hz_d
    have hzmax' : ∀ a ∈ s', a ≤ z := by
      intro a ha
      have ha' : a ∈ d := by
        simp only [s', herase] at ha
        exact ha
      exact hzmax a ha' 
    have hmax' : chainMax s' hs'ne = z := chainMax_eq_of_ge hs'ne hs'chain hz_s' hzmax'
    have hmax : chainMax ((insert y d).erase y) (by rw [herase]; exact hdne) = z := by
      change chainMax s' hs'ne = z
      exact hmax'
    change (⟨chainMax ((insert y d).erase y) (by rw [herase]; exact hdne),
      (insert y d).erase y⟩ : Σ z : P, Finset P) = ⟨z, d⟩
    rw [hmax, herase]
  -- sum comparison
  have hsign : ∀ s : {s : Finset P // s ∈ F},
      (-1 : ℤ) ^ (s.1.card - 1) = - (-1 : ℤ) ^ ((i s).2.card - 1) := by
    intro s
    have hsF := s.2
    have hy : y ∈ s.1 := hy_mem hsF
    have hcard : (s.1.erase y).card + 1 = s.1.card := Finset.card_erase_add_one hy
    have hdne : (s.1.erase y).Nonempty := by
      refine ⟨x, ?_⟩
      rw [Finset.mem_erase]
      exact ⟨ne_of_lt hxy, hx_mem hsF⟩
    have hpos : 0 < (s.1.erase y).card := Finset.card_pos.mpr hdne
    have hcard' : s.1.card - 1 = (s.1.erase y).card := by omega
    dsimp only [i]
    rw [hcard']
    exact neg_one_pow_eq_neg_sub_one hpos
  have hsum := Finset.sum_nbij'
    (s := F.attach) (t := T)
    (f := fun s : {s : Finset P // s ∈ F} => (-1 : ℤ) ^ (s.1.card - 1))
    (g := fun p : (Σ z : P, Finset P) => - (-1 : ℤ) ^ (p.2.card - 1))
    i j (by intro s _; exact hi_mem s) hj_mem
    (by intro s _; exact hleft s)
    (by intro p hp; exact hright p hp)
    (by intro s _; exact hsign s)
  rw [HallSum_eq_sum_fam, ← Finset.sum_attach F (fun s => (-1 : ℤ) ^ (s.card - 1))]
  rw [hsum]
  dsimp only [T]
  rw [Finset.sum_sigma]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [HallSum_eq_sum_fam, ← Finset.sum_neg_distrib]

/-- Hall's formula: `μ_P(x,y)` is the alternating sum over all chains with
endpoints `x,y` inside `[x,y]`. -/
theorem hall_formula {x y : P} (hxy : x ≤ y) :
    muP x y = HallSum (P := P) x y := by
  classical
  let motive : ℕ → Prop := fun n =>
    ∀ x y : P, (Finset.Icc x y).card = n → x ≤ y → muP x y = HallSum (P := P) x y
  have h : ∀ n, motive n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hcard hxy
      by_cases hxy_eq : x = y
      · subst y
        rw [muP_self]
        exact (HallSum_self x).symm
      · have hlt : x < y := lt_of_le_of_ne hxy hxy_eq
        rw [muP_eq_neg_sum_Ico hxy_eq, HallSum_rec hlt]
        congr 1
        apply Finset.sum_congr rfl
        intro z hz
        have hzmem := Finset.mem_Ico.mp hz
        have hxz : x ≤ z := hzmem.1
        have hzy : z < y := hzmem.2
        have hstrict : Finset.Icc x z ⊂ Finset.Icc x y := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨y, Finset.mem_Icc.mpr ⟨hxy, le_rfl⟩, ?_⟩
            intro hyIn
            exact (not_le_of_gt hzy) (Finset.mem_Icc.mp hyIn).2
          · intro a ha
            rw [Finset.mem_Icc] at ha ⊢
            exact ⟨ha.1, ha.2.trans (le_of_lt hzy)⟩
        have hcardlt : (Finset.Icc x z).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hstrict
        exact ih (Finset.Icc x z).card hcardlt x z rfl hxz
  exact h (Finset.Icc x y).card x y rfl hxy

end Hall

end

end Paper16
end NumericalSemigroup

namespace NumericalSemigroup
namespace Paper16
namespace Hall

noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P]
attribute [local instance] Classical.propDecidable Fintype.toLocallyFiniteOrder

/-- The canonical embedding `P → Adjoined P`. -/
def embAdj (a : P) : Adjoined P := Adjoined.mid a

lemma embAdj_injective : Function.Injective (embAdj : P → Adjoined P) := by
  intro a b h
  exact Adjoined.mid.inj h

lemma embAdj_pos : ∀ a : P, (⊥ : Adjoined P) < embAdj a := by
  intro a
  exact lt_of_le_of_ne Adjoined.bot_le_any (by intro h; cases h)

lemma embAdj_lt_top : ∀ a : P, embAdj a < (⊤ : Adjoined P) := by
  intro a
  exact lt_of_le_of_ne Adjoined.any_le_top (by intro h; cases h)

lemma embAdj_le_embAdj {a b : P} : embAdj a ≤ embAdj b ↔ a ≤ b := Iff.rfl

lemma embAdj_ne_bot (a : P) : embAdj a ≠ (⊥ : Adjoined P) :=
  ne_of_gt (embAdj_pos a)

lemma embAdj_ne_top (a : P) : embAdj a ≠ (⊤ : Adjoined P) :=
  ne_of_lt (embAdj_lt_top a)

lemma exists_preimage_adj (x : Adjoined P) (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    ∃ a : P, embAdj a = x := by
  cases x with
  | bot => exact False.elim (hbot rfl)
  | mid a => exact ⟨a, rfl⟩
  | top => exact False.elim (htop rfl)

/-- A nonempty chain of `P` embedded into `Adjoined P`, with endpoints
adjoined. -/
def chainLift (D : ChainType P) : Finset (Adjoined P) :=
  insert (⊥ : Adjoined P) (insert (⊤ : Adjoined P) (D.1.image embAdj))

lemma chainLift_mem_HallFam (D : ChainType P) :
    chainLift D ∈ HallFam (P := Adjoined P) (⊥ : Adjoined P) (⊤ : Adjoined P) := by
  classical
  rw [mem_HallFam]
  have hchain : IsChain (D.1.image (embAdj : P → Adjoined P)) := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rcases D.2.1 a ha b hb with h | h
    · exact Or.inl ((embAdj_le_embAdj).mpr h)
    · exact Or.inr ((embAdj_le_embAdj).mpr h)
  refine ⟨?_, by simp [chainLift], by simp [chainLift], ?_⟩
  · intro x hx y hy
    simp only [chainLift, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx
    · exact Or.inl bot_le
    · rcases hy with rfl | rfl | hy
      · exact Or.inr le_top
      · exact Or.inl le_rfl
      · exact Or.inr le_top
    · rcases hy with rfl | rfl | hy
      · exact Or.inr bot_le
      · exact Or.inl le_top
      · exact hchain x hx y hy
  · intro x hx
    simp only [chainLift, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Finset.mem_Icc.mpr ⟨le_rfl, bot_le⟩
    · exact Finset.mem_Icc.mpr ⟨bot_le, le_rfl⟩
    · exact Finset.mem_Icc.mpr ⟨bot_le, le_top⟩

lemma chainLift_injective :
    Function.Injective (fun D : ChainType P => chainLift D) := by
  classical
  intro D₁ D₂ h
  change chainLift D₁ = chainLift D₂ at h
  have hmem : ∀ (D : ChainType P) (a : P), embAdj a ∈ chainLift D ↔ a ∈ D.1 := by
    intro D a
    simp only [chainLift, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | h | ⟨b, hb, hba⟩)
      · exact False.elim (embAdj_ne_bot a h)
      · exact False.elim (embAdj_ne_top a h)
      · exact embAdj_injective hba ▸ hb
    · intro ha
      exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  apply Subtype.ext
  ext a
  rw [← hmem D₁ a, ← hmem D₂ a, h]

lemma chainLift_card (D : ChainType P) : (chainLift D).card = D.1.card + 2 := by
  classical
  have hbot : (⊥ : Adjoined P) ∉ insert (⊤ : Adjoined P) (D.1.image embAdj) := by
    simp [embAdj_ne_bot, embAdj_ne_top]
  have htop : (⊤ : Adjoined P) ∉ D.1.image embAdj := by
    intro h
    rcases Finset.mem_image.mp h with ⟨a, -, ha⟩
    exact embAdj_ne_top a ha
  simp only [chainLift]
  rw [Finset.card_insert_of_notMem hbot, Finset.card_insert_of_notMem htop]
  have himg : (D.1.image embAdj).card = D.1.card :=
    Finset.card_image_of_injective D.1 embAdj_injective
  omega

/-- `μhat(P) = -1 + Z_P(0)`: the reduced Möbius value equals the alternating
chain sum minus one. -/
theorem muHat_eq_neg_one_add_zetaPolyZero :
    muHat (P := P) = -1 + zetaPolyZero (P := P) := by
  classical
  let Q := Adjoined P
  have hle : (⊥ : Q) ≤ (⊤ : Q) := bot_le
  have hhall := hall_formula (P := Q) hle
  -- the Hall family in Q splits into {⊥,⊤} and the lifted nonempty P-chains
  let F := HallFam (P := Q) (⊥ : Q) (⊤ : Q)
  let phi : ChainType P → Finset Q := chainLift
  have hbase : ({⊥, ⊤} : Finset Q) ∈ F := by
    rw [mem_HallFam]
    refine ⟨?_, by simp, by simp, ?_⟩
    · intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl bot_le
      · exact Or.inr le_top
      · exact Or.inl le_rfl
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_Icc.mpr ⟨le_rfl, bot_le⟩
      · exact Finset.mem_Icc.mpr ⟨hle, le_rfl⟩
  have hsplit : F = {({⊥, ⊤} : Finset Q)} ∪ Finset.univ.image phi := by
    ext s
    constructor
    · intro hs
      have hs' := mem_HallFam.mp hs
      rw [Finset.mem_union]
      by_cases hinter : ∃ x ∈ s, x ≠ (⊥ : Q) ∧ x ≠ (⊤ : Q)
      · right
        rcases hinter with ⟨x₀, hx₀, hx₀bot, hx₀top⟩
        let Dset : Finset P := Finset.univ.filter (fun a : P => embAdj a ∈ s)
        have hDne : Dset.Nonempty := by
          rcases exists_preimage_adj x₀ hx₀bot hx₀top with ⟨a₀, ha₀⟩
          refine ⟨a₀, ?_⟩
          simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ha₀]; exact hx₀
        have hDchain : IsChain Dset := by
          intro a ha b hb
          simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          rcases hs'.1 (embAdj a) ha (embAdj b) hb with h | h
          · exact Or.inl ((embAdj_le_embAdj).mp h)
          · exact Or.inr ((embAdj_le_embAdj).mp h)
        let D : ChainType P := ⟨Dset, hDchain, hDne⟩
        refine Finset.mem_image.mpr ⟨D, Finset.mem_univ _, ?_⟩
        -- show s = chainLift D
        symm
        apply Finset.Subset.antisymm
        · intro x hx
          by_cases hxb : x = ⊥
          · rw [hxb]
            change (⊥ : Q) ∈ chainLift D
            unfold chainLift
            exact Finset.mem_insert.mpr (Or.inl rfl)
          by_cases hxt : x = ⊤
          · rw [hxt]
            change (⊤ : Q) ∈ chainLift D
            unfold chainLift
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
          rcases exists_preimage_adj x hxb hxt with ⟨a, ha⟩
          have haD : a ∈ Dset := by
            simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ha]; exact hx
          have hxa : x = embAdj a := ha.symm
          rw [hxa]
          change embAdj a ∈ chainLift D
          unfold chainLift
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_image.mpr ⟨a, haD, rfl⟩))))
        · intro x hx
          change x ∈ chainLift D at hx
          unfold chainLift at hx
          simp only [Finset.mem_insert, Finset.mem_image] at hx
          rcases hx with rfl | rfl | ⟨a, ha, rfl⟩
          · exact hs'.2.1
          · exact hs'.2.2.1
          · have haD : embAdj a ∈ s := by
              have ha' : a ∈ Dset := ha
              simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
              exact ha'
            exact haD
      · left
        simp only [Finset.mem_singleton]
        have hsub : s ⊆ ({⊥, ⊤} : Finset Q) := by
          intro x hx
          by_cases hxb : x = ⊥
          · simp [hxb]
          by_cases hxt : x = ⊤
          · simp [hxt]
          exact False.elim (hinter ⟨x, hx, hxb, hxt⟩)
        apply Finset.Subset.antisymm hsub
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hs'.2.1
        · exact hs'.2.2.1
    · intro hs
      rcases Finset.mem_union.mp hs with hs0 | hsP
      · have hs0' : s = ({⊥, ⊤} : Finset Q) := by simpa only [Finset.mem_singleton] using hs0
        rw [hs0']
        exact hbase
      · rcases Finset.mem_image.mp hsP with ⟨D, -, rfl⟩
        exact chainLift_mem_HallFam D
  have hdisj : Disjoint ({({⊥, ⊤} : Finset Q)}) (Finset.univ.image phi) := by
    rw [Finset.disjoint_left]
    intro s hs0 hsP
    simp only [Finset.mem_singleton] at hs0
    rcases Finset.mem_image.mp hsP with ⟨D, -, rfl⟩
    rcases D.2.2 with ⟨a, ha⟩
    have hmem : embAdj a ∈ ({⊥, ⊤} : Finset (Adjoined P)) := by
      rw [← hs0]
      change embAdj a ∈ chainLift D
      unfold chainLift
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact embAdj_ne_bot a h
    · exact embAdj_ne_top a h
  have hsumF : ∑ s ∈ F, (-1 : ℤ) ^ (s.card - 1) =
      (-1 : ℤ) + ∑ s ∈ Finset.univ.image phi, (-1 : ℤ) ^ (s.card - 1) := by
    rw [hsplit, Finset.sum_union hdisj]
    simp
  unfold muHat zetaPolyZero
  rw [hhall]
  change ∑ s ∈ F, (-1 : ℤ) ^ (s.card - 1) =
    -1 + ∑ D : ChainType P, (-1 : ℤ) ^ (D.1.card - 1)
  rw [hsumF]
  have himgsum : ∑ s ∈ Finset.univ.image phi, (-1 : ℤ) ^ (s.card - 1) =
      ∑ D : ChainType P, (-1 : ℤ) ^ (D.1.card - 1) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro D _
      -- sign equality
      have hcard := chainLift_card D
      have hpos : 0 < D.1.card := Finset.card_pos.mpr D.2.2
      have hexp : (chainLift D).card - 1 = (D.1.card - 1) + 2 := by omega
      rw [show phi D = chainLift D from rfl, hexp, pow_add]
      norm_num
    · intro D₁ _ D₂ _ h
      exact chainLift_injective h
  rw [himgsum]

end

end Hall

end Paper16
end NumericalSemigroup
